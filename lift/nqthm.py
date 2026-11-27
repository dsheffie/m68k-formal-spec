"""Run Boyer & Yu's Nqthm MC68020 specification (mc20-1.events) in Python.

Two modes share one evaluator:
  concrete  - the definitions exactly as written (Nqthm naturals, binary-tree
              memory, protection maps). Used as the reference.
  symbolic  - the same definitions, but data values may be bit-vector terms
              (smt.py). Control that depends on symbolic data is merged with
              if-then-else rather than forked. A handful of functions whose
              recursion runs over data bits (logand, setn, the memory trees)
              are replaced by native bit-vector versions; everything else,
              including every instruction's semantics, is Yu's text.

Theory of operation
===================

This module is a small Lisp interpreter: enough of Nqthm's logic to run
the 573 defns in mc20-1.events unchanged. Nqthm is an easy Lisp to
implement:

  - first-order: no lambda and no functional values, so a call is "look
    up the defn, bind the parameters, evaluate the body"; no closures.
  - no mutation (no setq, no destructive list operations): a machine
    state goes in and a new one comes out, so there are no side effects.
  - no macros: the only special forms are if, let, quote, and, or.
  - total functions: (car 5) is 0, (difference 3 5) is 0, (quotient x 0)
    is 0, (remainder x 0) is x, so the interpreter has no error cases.

1. Reader (Cons, read_events)
   Data is cons pairs: (a b c) is Cons(a, Cons(b, Cons(c, "nil"))).
   read_events strips comments, tokenizes, builds nested Python lists
   from the parentheses and keeps each (defn name (params) body) as
   defs[name] = (params, body). The last definition is stepi, which
   executes one instruction.

2. Values
     natural number          int >= 0
     negative integer        int < 0  ((minus 0) folds into 0)
     t / f                   True / False
     symbols (nil included)  str
     pairs                   Cons
     symbolic number         smt.SNum (bit-vector term, width, signed flag)
     symbolic bool / symbol  smt.SBool / smt.SSym
     symbolic memory         smt.SMem (a byte array)
   An SNum's width is only how many bits that term needs: the Nqthm
   number it stands for is unbounded.

3. Evaluator (Interp.ev, Interp.call)
   ev handles the special forms; anything else is a call, which call()
   resolves in order:
     a. an override (Interp.over, symbolic mode only; see 5),
     b. a builtin (BUILTINS),
     c. c[ad]+r (cadr, cddr, caddr, ...), expanded letter by letter into
        car / cdr,
     d. the defn: bind the parameters and evaluate the body.
   The key to symbolic execution is if. A concrete True / False condition
   runs one branch. A symbolic SBool runs both, and merge(c, a, b)
   combines the results: cons trees field by field, memories as a memory
   ite, numbers / booleans / symbols as an ite term. The evaluator never
   forks paths, so one run of stepi gives one formula per output.

4. Primitives (car, cdr, fix, plus, lessp, equal, ...)
   These follow Nqthm's total semantics: car / cdr of a non-pair is 0,
   fix maps a non-natural to 0, difference stops at 0, equal is
   structural. Each has a fast path for Python ints and otherwise builds
   the matching smt.n_* term (n_add, n_lt, ...).

5. Symbolic overrides (install_symbolic_overrides)
   A few of Yu's definitions recurse over the value of the data, one bit
   or one tree level at a time; run on symbolic data they produce huge
   terms or never finish. In symbolic mode they are replaced:
     head, tail          low n bits, shift right
     logand, logor,      one bvand / bvor / bvxor, one bit insert
     logeor, setn
     itimes, iquotient,  Yu's sign-magnitude multiply / divide (multiply
     iremainder          or divide the magnitudes, fix the sign after)
                         as one two's-complement bvmul / bvsdiv / bvsrem.
                         Concrete arguments fall back to Yu's definition;
                         `lift.py check N SEED muldiv` checks the
                         overrides against the originals.
     byte-read/-write,   Yu's binary-tree memory with protection maps
     *-readp, *-writep   becomes an SMT byte array over a concrete
                         overlay holding the instruction's bytes. Every
                         address is readable and writable data; the
                         protection maps are not modelled.
   Everything else runs as Yu wrote it: decode, effective addresses, the
   flags, every instruction's semantics. It is Boyer and Yu's text that
   runs, not a hand translation of it.

How it is used
   lift.py builds a symbolic state (registers, CCR and memory as SMT
   variables; the opword and extension words in the overlay), calls
   stepi, and writes the resulting formulas as .smt2; pla/prove_pla
   compares them with a uisa flow. `lift.py check` runs both modes on the
   same random instructions and compares the results.
"""

import re
import sys

import smt
from smt import SNum, SBool, SSym, is_num, is_boolish

sys.setrecursionlimit(20000)


# ---------------------------------------------------------------- reader
class Cons:
    __slots__ = ("car", "cdr")

    def __init__(self, a, d):
        self.car, self.cdr = a, d

    def __repr__(self):
        items, x = [], self
        while isinstance(x, Cons):
            items.append(repr(x.car))
            x = x.cdr
        tail = "" if x == "nil" else " . " + repr(x)
        return "(" + " ".join(items) + tail + ")"


def plist(*xs, tail="nil"):
    r = tail
    for x in reversed(xs):
        r = Cons(x, r)
    return r


def to_py_list(x):
    out = []
    while isinstance(x, Cons):
        out.append(x.car)
        x = x.cdr
    return out


def read_events(path):
    s = open(path).read()
    s = re.sub(r"#\|.*?\|#", " ", s, flags=re.S)
    s = re.sub(r";[^\n]*", " ", s)
    toks = re.findall(r"\(|\)|'|[^\s()']+", s)
    pos = 0

    def rd():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == "(":
            lst = []
            while toks[pos] != ")":
                lst.append(rd())
            pos += 1
            return lst
        if t == "'":
            return ["quote", rd()]
        if re.fullmatch(r"-?\d+", t):
            return int(t)
        return t.lower()

    forms = []
    while pos < len(toks):
        forms.append(rd())
    defs = {}
    for f in forms:
        if isinstance(f, list) and f and f[0] == "defn":
            defs[f[1]] = (f[2], f[3])
    return defs


def quote_val(x):
    if isinstance(x, list):
        r = "nil"
        for y in reversed(x):
            r = Cons(quote_val(y), r)
        return r
    if x == "t":
        return True
    if x == "f":
        return False
    return x


# ---------------------------------------------------------------- Nqthm values
# naturals: python int >= 0; negative integers: python int < 0 (the
#   negative zero object (minus 0) is folded into 0);
# t / f: True / False; symbols: str ('nil' included); pairs: Cons;
# symbolic numbers / booleans / symbols: smt.SNum / smt.SBool / smt.SSym;
# symbolic memory: smt.SMem.

def truthy(x):
    """Nqthm: anything but f is true. Returns a python bool or an SBool."""
    if x is False:
        return False
    if isinstance(x, SBool):
        return x
    return True


def bool_val(c):
    return c if isinstance(c, SBool) else bool(c)


class Halt(Exception):
    pass


class Interp:
    def __init__(self, defs, symbolic):
        self.defs = defs
        self.symbolic = symbolic
        self.over = {}
        self.depth = 0
        self.calls = 0
        if symbolic:
            install_symbolic_overrides(self)

    # -- evaluation
    def ev(self, e, env):
        if isinstance(e, int):
            return e
        if isinstance(e, str):
            if e == "t":
                return True
            if e == "f":
                return False
            if e == "nil":
                return "nil"
            return env[e]
        op = e[0]
        if op == "quote":
            return quote_val(e[1])
        if op == "if":
            c = truthy(self.ev(e[1], env))
            if c is True:
                return self.ev(e[2], env)
            if c is False:
                return self.ev(e[3], env)
            a = self.ev(e[2], env)
            b = self.ev(e[3], env)
            return merge(c, a, b)
        if op == "let":
            env2 = dict(env)
            for name, val in e[1]:
                env2[name] = self.ev(val, env)
            return self.ev(e[2], env2)
        if op == "and":
            # Nqthm AND is a function: (and x y) = (if x (if y t f) f)
            r = True
            for a in e[1:]:
                v = truthy(self.ev(a, env))
                r = smt.b_and(r, v)
                if r is False:
                    return False
            return r
        if op == "or":
            r = False
            for a in e[1:]:
                v = truthy(self.ev(a, env))
                r = smt.b_or(r, v)
                if r is True:
                    return True
            return r
        args = [self.ev(a, env) for a in e[1:]]
        return self.call(op, args)

    def call(self, op, args):
        self.calls += 1
        f = self.over.get(op)
        if f is not None:
            return f(*args)
        b = BUILTINS.get(op)
        if b is not None:
            return b(*args)
        m = re.fullmatch(r"c([ad]+)r", op)
        if m:
            x = args[0]
            for ch in reversed(m.group(1)):
                x = car(x) if ch == "a" else cdr(x)
            return x
        params, body = self.defs[op]
        self.depth += 1
        if self.depth > 4000:
            raise RecursionError("runaway recursion in " + op)
        try:
            return self.ev(body, dict(zip(params, args)))
        finally:
            self.depth -= 1


# ---------------------------------------------------------------- primitives
def car(x):
    if isinstance(x, Cons):
        return x.car
    if isinstance(x, smt.SMem):
        raise TypeError("car of symbolic memory")
    return 0


def cdr(x):
    if isinstance(x, Cons):
        return x.cdr
    if isinstance(x, smt.SMem):
        raise TypeError("cdr of symbolic memory")
    return 0


def fix(x):
    if isinstance(x, bool) or not is_num(x):
        return 0
    if isinstance(x, int):
        return x if x >= 0 else 0
    return smt.n_fix(x)


def numberp(x):
    if isinstance(x, bool) or not is_num(x):
        return False
    if isinstance(x, int):
        return x >= 0
    return smt.n_nonneg(x)


def negativep(x):
    if isinstance(x, bool) or not is_num(x):
        return False
    if isinstance(x, int):
        return x < 0
    return smt.n_neg(x)


def nequal(x, y):
    """Nqthm EQUAL (structural)."""
    if x is y:
        return True
    xn, yn = is_num(x) and not isinstance(x, bool), is_num(y) and not isinstance(y, bool)
    if xn or yn:
        if not (xn and yn):
            return False
        if isinstance(x, int) and isinstance(y, int):
            return x == y
        return smt.n_eq(x, y)
    if is_boolish(x) or is_boolish(y):
        if not (is_boolish(x) and is_boolish(y)):
            return False
        if isinstance(x, bool) and isinstance(y, bool):
            return x == y
        return smt.b_iff(x, y)
    if isinstance(x, (str, SSym)) or isinstance(y, (str, SSym)):
        if isinstance(x, str) and isinstance(y, str):
            return x == y
        if isinstance(x, (str, SSym)) and isinstance(y, (str, SSym)):
            return smt.s_eq(x, y)
        return False
    if isinstance(x, Cons) and isinstance(y, Cons):
        return smt.b_and(nequal(x.car, y.car), nequal(x.cdr, y.cdr))
    if isinstance(x, Cons) or isinstance(y, Cons):
        return False
    raise TypeError("equal on %r %r" % (x, y))


def lessp(x, y):
    x, y = fix(x), fix(y)
    if isinstance(x, int) and isinstance(y, int):
        return x < y
    return smt.n_lt(x, y)


def plus(x, y):
    x, y = fix(x), fix(y)
    if isinstance(x, int) and isinstance(y, int):
        return x + y
    return smt.n_add(x, y)


def difference(x, y):
    x, y = fix(x), fix(y)
    if isinstance(x, int) and isinstance(y, int):
        return x - y if x >= y else 0
    return smt.n_monus(x, y)


def times(x, y):
    x, y = fix(x), fix(y)
    if isinstance(x, int) and isinstance(y, int):
        return x * y
    return smt.n_mul(x, y)


def quotient(x, y):
    x, y = fix(x), fix(y)
    if isinstance(x, int) and isinstance(y, int):
        return x // y if y else 0
    return smt.n_quot(x, y)


def remainder(x, y):
    x, y = fix(x), fix(y)
    if isinstance(x, int) and isinstance(y, int):
        return x % y if y else x
    return smt.n_rem(x, y)


def nexp(b, e):
    b, e = fix(b), fix(e)
    if isinstance(b, int) and isinstance(e, int):
        return b ** e
    if b == 2:
        return smt.n_pow2(e)
    raise TypeError("exp with symbolic base")


def minus(x):
    x = fix(x)
    if isinstance(x, int):
        return -x
    return smt.n_neg_of(x)


def negative_guts(x):
    if isinstance(x, bool) or not is_num(x):
        return 0
    if isinstance(x, int):
        return -x if x < 0 else 0
    return smt.n_guts(x)


def member(x, lst):
    r = False
    while isinstance(lst, Cons):
        r = smt.b_or(r, nequal(x, lst.car))
        if r is True:
            return True
        lst = lst.cdr
    return r


def nnot(x):
    c = truthy(x)
    return smt.b_not(c)


def merge(c, a, b):
    if a is b:
        return a
    if isinstance(a, Cons) and isinstance(b, Cons):
        return Cons(merge(c, a.car, b.car), merge(c, a.cdr, b.cdr))
    if isinstance(a, smt.SMem) and isinstance(b, smt.SMem):
        return smt.mem_ite(c, a, b)
    an, bn = is_num(a) and not isinstance(a, bool), is_num(b) and not isinstance(b, bool)
    if an and bn:
        if isinstance(a, int) and isinstance(b, int) and a == b:
            return a
        return smt.n_ite(c, a, b)
    if is_boolish(a) and is_boolish(b):
        if isinstance(a, bool) and isinstance(b, bool) and a == b:
            return a
        return smt.b_ite(c, a, b)
    if isinstance(a, (str, SSym)) and isinstance(b, (str, SSym)):
        if isinstance(a, str) and isinstance(b, str) and a == b:
            return a
        return smt.s_ite(c, a, b)
    # Nqthm's (if c 0 nil)-style mixtures: keep the shape that is a number
    # when the other side is the symbol nil only if they are never observed;
    # we refuse instead, loudly.
    raise TypeError("cannot merge %r with %r" % (a, b))


def _nary(f, xs):
    r = xs[-1]
    for x in reversed(xs[:-1]):
        r = f(x, r)
    return r


BUILTINS = {
    "car": car, "cdr": cdr, "cons": Cons, "list": lambda *xs: plist(*xs),
    "equal": nequal, "not": nnot,
    "listp": lambda x: isinstance(x, Cons), "nlistp": lambda x: not isinstance(x, Cons),
    "numberp": numberp, "negativep": negativep, "fix": fix,
    "zerop": lambda x: smt.b_or(smt.b_not(numberp(x)), nequal(fix(x), 0)),
    "add1": lambda x: plus(x, 1), "sub1": lambda x: difference(x, 1),
    # Nqthm abbreviates (plus a b c) as (plus a (plus b c)); likewise times
    "plus": lambda *xs: _nary(plus, xs), "difference": difference,
    "times": lambda *xs: _nary(times, xs),
    "quotient": quotient, "remainder": remainder, "exp": nexp,
    "lessp": lessp, "leq": lambda x, y: nnot(lessp(y, x)), "geq": lambda x, y: nnot(lessp(x, y)),
    "greaterp": lambda x, y: lessp(y, x),
    "minus": minus, "negative-guts": negative_guts, "member": member,
}


# ---------------------------------------------------------------- symbolic overrides
def install_symbolic_overrides(I):
    o = I.over

    def head(x, n):
        x, n = fix(x), fix(n)
        if isinstance(x, int) and isinstance(n, int):
            return x % (1 << n)
        return smt.n_head(x, n)

    def tail(x, n):
        x, n = fix(x), fix(n)
        if isinstance(x, int) and isinstance(n, int):
            return x >> n
        return smt.n_tail(x, n)

    def logop(f, pyf):
        def g(x, y):
            x, y = fix(x), fix(y)
            if isinstance(x, int) and isinstance(y, int):
                return pyf(x, y)
            return smt.n_bitop(f, x, y)
        return g

    def setn(x, n, c):
        x, n = fix(x), fix(n)
        cb = I.call("fix-bit", [c])
        if isinstance(x, int) and isinstance(n, int) and isinstance(cb, int):
            return (x & ~(1 << n)) | (cb << n)
        return smt.n_setbit(x, n, cb)

    o["head"] = head
    o["tail"] = tail
    o["logand"] = logop("bvand", lambda a, b: a & b)
    o["logor"] = logop("bvor", lambda a, b: a | b)
    o["logeor"] = logop("bvxor", lambda a, b: a ^ b)
    o["setn"] = setn

    # itimes: Yu's sign-magnitude product (four magnitude products picked by
    # the operands' signs) replaced by one two's-complement multiply. Exact:
    # a wx-bit by wy-bit signed product fits in wx+wy bits. Validated against
    # the unmodified definition by `lift.py check N SEED muldiv`.
    def itimes(x, y):
        if not (is_num(x) and is_num(y)) or isinstance(x, bool) or isinstance(y, bool):
            params, body = I.defs["itimes"]
            return I.ev(body, dict(zip(params, [x, y])))
        if isinstance(x, int) and isinstance(y, int):
            return x * y
        w = smt._need(x, True) + smt._need(y, True)
        if w > smt.WMAX:
            raise OverflowError("itimes width %d" % w)
        return smt._num(smt.binop("bvmul", smt.term(x, w, True), smt.term(y, w, True)), w, True)

    o["itimes"] = itimes

    # iquotient / iremainder: Yu's sign-magnitude division (truncating, the
    # remainder takes the dividend's sign) as one bvsdiv / bvsrem, which round
    # the same way. A zero divisor gives Nqthm's 0 quotient and x remainder.
    # One extra bit holds the -2^(w-1) / -1 quotient. Validated by
    # `lift.py check N SEED muldiv`.
    def idivop(name, op):
        def f(x, y):
            if not (is_num(x) and is_num(y)) or isinstance(x, bool) or isinstance(y, bool) \
                    or (isinstance(x, int) and isinstance(y, int)):
                params, body = I.defs[name]
                return I.ev(body, dict(zip(params, [x, y])))
            w = max(smt._need(x, True), smt._need(y, True)) + 1
            if w > smt.WMAX:
                raise OverflowError("%s width %d" % (name, w))
            a, b = smt.term(x, w, True), smt.term(y, w, True)
            z = smt.const(0, w)
            dz = z if op == "bvsdiv" else a
            return smt._num(smt.ite(smt.cmp("=", b, z), dz, smt.binop(op, a, b)), w, True)
        return f

    o["iquotient"] = idivop("iquotient", "bvsdiv")
    o["iremainder"] = idivop("iremainder", "bvsrem")

    # memory: a byte array (smt.SMem) over a concrete code overlay; all
    # addresses are readable and writable data, code is fetched from the
    # overlay. The protection maps of the original are not modelled.
    o["byte-readp"] = lambda x, mem: True
    o["pc-byte-readp"] = lambda x, mem: True
    o["byte-writep"] = lambda x, mem: True
    o["byte-read"] = lambda x, mem: smt.mem_read(mem, fix(x))
    o["pc-byte-read"] = lambda x, mem: smt.mem_read(mem, fix(x))
    o["byte-write"] = lambda v, x, mem: smt.mem_write(mem, fix(x), head(v, 8))
