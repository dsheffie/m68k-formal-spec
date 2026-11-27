"""A small hash-consed SMT-LIB term DAG with a Python evaluator.

Terms are tuples (op, sort, args...) interned in a table. Sorts: ('bv', w),
('bool',), ('arr',) (Array (_ BitVec 32) (_ BitVec 8)). Constant folding
happens at construction, so concrete sub-computations never reach z3.

On top of the terms sit the value types the Nqthm interpreter uses:
  SNum(t, w, signed)  an integer: t is a w-bit term read as unsigned, or as
                      two's complement when signed
  SBool(t)            a truth value
  SSym(t)             a symbol, as a 16-bit id
  SMem(code, arr)     memory: a concrete code overlay {addr: byte} over an
                      SMT array of bytes
"""

import itertools

_table = {}
_ids = itertools.count()
_order = {}


def mk(op, sort, *args):
    key = (op, sort) + args
    t = _table.get(key)
    if t is None:
        t = key
        _table[key] = t
        _order[t] = next(_ids)
    return t


def sort_w(t):
    return t[1][1]


BOOL = ("bool",)
ARR = ("arr",)


def bv(w):
    return ("bv", w)


def const(v, w):
    return mk("const", bv(w), v % (1 << w))


def is_const(t):
    return t[0] == "const"


def cval(t):
    return t[2]


def var(name, w):
    return mk("var", bv(w), name)


def bconst(b):
    return mk("bconst", BOOL, bool(b))


def arrvar(name):
    return mk("arrvar", ARR, name)


def _mask(w):
    return (1 << w) - 1


def _signed(v, w):
    return v - (1 << w) if v >> (w - 1) & 1 else v


# ---- bit-vector constructors with folding
def zext(t, w):
    tw = sort_w(t)
    if w == tw:
        return t
    assert w > tw, (w, tw)
    if is_const(t):
        return const(cval(t), w)
    return mk("zext", bv(w), w - tw, t)


def sext(t, w):
    tw = sort_w(t)
    if w == tw:
        return t
    assert w > tw
    if is_const(t):
        return const(_signed(cval(t), tw), w)
    return mk("sext", bv(w), w - tw, t)


def extract(t, hi, lo):
    if lo == 0 and hi == sort_w(t) - 1:
        return t
    if is_const(t):
        return const(cval(t) >> lo, hi - lo + 1)
    if t[0] == "zext":
        inner = t[3]
        iw = sort_w(inner)
        if hi < iw:
            return extract(inner, hi, lo)
        if lo >= iw:
            return const(0, hi - lo + 1)
    return mk("extract", bv(hi - lo + 1), hi, lo, t)


_BIN = {
    "bvadd": lambda a, b, w: a + b, "bvsub": lambda a, b, w: a - b,
    "bvmul": lambda a, b, w: a * b,
    "bvudiv": lambda a, b, w: a // b if b else _mask(w),
    "bvurem": lambda a, b, w: a % b if b else a,
    "bvand": lambda a, b, w: a & b, "bvor": lambda a, b, w: a | b,
    "bvxor": lambda a, b, w: a ^ b,
    "bvshl": lambda a, b, w: a << b if b < w else 0,
    "bvlshr": lambda a, b, w: a >> b if b < w else 0,
    "bvsdiv": lambda a, b, w: _sdiv(_signed(a, w), _signed(b, w)),
    "bvsrem": lambda a, b, w: _srem(_signed(a, w), _signed(b, w)),
}


def _sdiv(a, b):
    """SMT-LIB bvsdiv on integers: truncating; a zero divisor gives -1 or 1."""
    if b == 0:
        return -1 if a >= 0 else 1
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


def _srem(a, b):
    """SMT-LIB bvsrem: the dividend's sign; a zero divisor gives a."""
    if b == 0:
        return a
    r = abs(a) % abs(b)
    return -r if a < 0 else r


def binop(op, a, b):
    w = sort_w(a)
    assert sort_w(b) == w, (op, sort_w(a), sort_w(b))
    if is_const(a) and is_const(b):
        return const(_BIN[op](cval(a), cval(b), w), w)
    if op in ("bvadd", "bvor", "bvxor"):
        if is_const(b) and cval(b) == 0:
            return a
        if is_const(a) and cval(a) == 0:
            return b
    if op == "bvand":
        if is_const(b) and cval(b) == _mask(w):
            return a
        if (is_const(a) and cval(a) == 0) or (is_const(b) and cval(b) == 0):
            return const(0, w)
    return mk(op, bv(w), a, b)


def bvnot(a):
    if is_const(a):
        return const(~cval(a), sort_w(a))
    return mk("bvnot", bv(sort_w(a)), a)


def bvneg(a):
    if is_const(a):
        return const(-cval(a), sort_w(a))
    return mk("bvneg", bv(sort_w(a)), a)


def cmp(op, a, b):
    w = sort_w(a)
    assert sort_w(b) == w
    if is_const(a) and is_const(b):
        x, y = cval(a), cval(b)
        if op == "bvult":
            return bconst(x < y)
        if op == "bvslt":
            return bconst(_signed(x, w) < _signed(y, w))
        if op == "=":
            return bconst(x == y)
    if op == "=" and a is b:
        return bconst(True)
    return mk(op, BOOL, a, b)


def ite(c, a, b):
    if c[0] == "bconst":
        return a if c[2] else b
    if a is b:
        return a
    return mk("ite", a[1], c, a, b)


def band(a, b):
    if a[0] == "bconst":
        return b if a[2] else a
    if b[0] == "bconst":
        return a if b[2] else b
    return mk("and", BOOL, a, b)


def bor(a, b):
    if a[0] == "bconst":
        return a if a[2] else b
    if b[0] == "bconst":
        return b if b[2] else a
    return mk("or", BOOL, a, b)


def bnot(a):
    if a[0] == "bconst":
        return bconst(not a[2])
    if a[0] == "not":
        return a[2]
    return mk("not", BOOL, a)


def select(arr, addr):
    if arr[0] == "store" and is_const(addr) and is_const(arr[3]):
        if cval(arr[3]) == cval(addr):
            return arr[4]
        return select(arr[2], addr)
    return mk("select", bv(8), arr, addr)


def store(arr, addr, val):
    return mk("store", ARR, arr, addr, val)


# ---------------------------------------------------------------- value types
class SNum:
    __slots__ = ("t", "w", "s")

    def __init__(self, t, w, s=False):
        assert sort_w(t) == w
        self.t, self.w, self.s = t, w, s

    def __repr__(self):
        return "SNum(w=%d%s)" % (self.w, ",signed" if self.s else "")


class SBool:
    __slots__ = ("t",)

    def __init__(self, t):
        self.t = t


class SSym:
    __slots__ = ("t",)

    def __init__(self, t):
        self.t = t


class SMem:
    __slots__ = ("code", "arr")

    def __init__(self, code, arr):
        self.code, self.arr = code, arr


def is_num(x):
    return isinstance(x, (int, SNum))


def is_boolish(x):
    return isinstance(x, (bool, SBool))


WMAX = 512


def _need(x, signed):
    """Bits needed to hold x exactly, as signed or unsigned."""
    if isinstance(x, int):
        if signed:
            return (x if x >= 0 else -x - 1).bit_length() + 1
        assert x >= 0
        return max(1, x.bit_length())
    if signed:
        return x.w if x.s else x.w + 1
    assert not x.s
    return x.w


def term(x, w, signed=False):
    """x as a w-bit term (w must be enough)."""
    if isinstance(x, int):
        return const(x, w)
    if x.w == w:
        return x.t
    if x.w > w:
        return extract(x.t, w - 1, 0)
    return sext(x.t, w) if x.s else zext(x.t, w)


def _num(t, w, s=False):
    if is_const(t):
        v = cval(t)
        return _signed(v, w) if s else v
    return SNum(t, w, s)


def _sbool(t):
    if t[0] == "bconst":
        return t[2]
    return SBool(t)


def bterm(x):
    if isinstance(x, bool):
        return bconst(x)
    return x.t


# ---- numbers (the interpreter has already applied fix where Nqthm would)
def _ws(*xs):
    s = any((isinstance(x, SNum) and x.s) or (isinstance(x, int) and x < 0) for x in xs)
    w = max(_need(x, s) for x in xs)
    if w > WMAX:
        raise OverflowError("width %d" % w)
    return w, s


def n_fix(x):
    if not x.s:
        return x
    return _num(ite(cmp("bvslt", x.t, const(0, x.w)), const(0, x.w), x.t), x.w, False)


def n_nonneg(x):
    if not x.s:
        return True
    return _sbool(bnot(cmp("bvslt", x.t, const(0, x.w))))


def n_neg(x):
    if not x.s:
        return False
    return _sbool(cmp("bvslt", x.t, const(0, x.w)))


def n_eq(x, y):
    w, s = _ws(x, y)
    return _sbool(cmp("=", term(x, w, s), term(y, w, s)))


def n_lt(x, y):
    w, _ = _ws(x, y)
    return _sbool(cmp("bvult", term(x, w), term(y, w)))


def n_add(x, y):
    w, _ = _ws(x, y)
    return _num(binop("bvadd", term(x, w + 1), term(y, w + 1)), w + 1)


def n_monus(x, y):
    w, _ = _ws(x, y)
    a, b = term(x, w), term(y, w)
    return _num(ite(cmp("bvult", a, b), const(0, w), binop("bvsub", a, b)), w)


def n_mul(x, y):
    w = _need(x, False) + _need(y, False)
    if w > WMAX:
        raise OverflowError("mul width %d" % w)
    return _num(binop("bvmul", term(x, w), term(y, w)), w)


def _pow2_exp(y):
    return isinstance(y, int) and y > 0 and y & (y - 1) == 0


def n_quot(x, y):
    if _pow2_exp(y):
        return n_tail(x, y.bit_length() - 1)
    w, _ = _ws(x, y)
    a, b = term(x, w), term(y, w)
    return _num(ite(cmp("=", b, const(0, w)), const(0, w), binop("bvudiv", a, b)), w)


def n_rem(x, y):
    if _pow2_exp(y):
        return n_head(x, y.bit_length() - 1)
    w, _ = _ws(x, y)
    a, b = term(x, w), term(y, w)
    return _num(ite(cmp("=", b, const(0, w)), a, binop("bvurem", a, b)), w)


def n_pow2(e):
    k = _need(e, False)
    w = (1 << k) + 1
    if w > WMAX:
        raise OverflowError("2^e with a %d-bit exponent" % k)
    return _num(binop("bvshl", const(1, w), term(e, w)), w)


def n_neg_of(x):
    w = _need(x, False) + 1
    return _num(bvneg(term(x, w)), w, True)


def n_guts(x):
    if not x.s:
        return 0
    z = const(0, x.w)
    return _num(ite(cmp("bvslt", x.t, z), bvneg(x.t), z), x.w, False)


def n_head(x, n):
    if isinstance(n, int):
        if isinstance(x, int):
            return x % (1 << n)
        if n == 0:
            return 0
        if n >= x.w:
            return x
        return _num(extract(x.t, n - 1, 0), n)
    w = max(_need(x, False), _need(n, False)) + 1
    mask = binop("bvsub", binop("bvshl", const(1, w), term(n, w)), const(1, w))
    return _num(binop("bvand", term(x, w), mask), w)


def n_tail(x, n):
    if isinstance(n, int):
        if isinstance(x, int):
            return x >> n
        if n >= x.w:
            return 0
        return _num(extract(x.t, x.w - 1, n), x.w - n)
    w = max(_need(x, False), _need(n, False))
    return _num(binop("bvlshr", term(x, w), term(n, w)), w)


def n_bitop(op, x, y):
    w, _ = _ws(x, y)
    return _num(binop(op, term(x, w), term(y, w)), w)


def n_setbit(x, n, c):
    if isinstance(n, int):
        w = max(_need(x, False), n + 1)
        bit = const(1 << n, w)
        cb = binop("bvshl", term(c, w), const(n, w))
    else:
        k = _need(n, False)
        w = max(_need(x, False), (1 << k) + 1)
        if w > WMAX:
            raise OverflowError("setn width")
        bit = binop("bvshl", const(1, w), term(n, w))
        cb = binop("bvshl", term(c, w), term(n, w))
    return _num(binop("bvor", binop("bvand", term(x, w), bvnot(bit)), cb), w)


def n_ite(c, a, b):
    w, s = _ws(a, b)
    return _num(ite(bterm(c), term(a, w, s), term(b, w, s)), w, s)


# ---- truth values
def b_and(a, b):
    if a is False or b is False:
        return False
    if a is True:
        return b
    if b is True:
        return a
    return _sbool(band(a.t, b.t))


def b_or(a, b):
    if a is True or b is True:
        return True
    if a is False:
        return b
    if b is False:
        return a
    return _sbool(bor(a.t, b.t))


def b_not(a):
    if isinstance(a, bool):
        return not a
    return _sbool(bnot(a.t))


def b_iff(a, b):
    return _sbool(cmp("=", _b2bv(a), _b2bv(b)))


def _b2bv(a):
    return ite(bterm(a), const(1, 1), const(0, 1))


def b_ite(c, a, b):
    return _sbool(ite(bterm(c), bterm(a), bterm(b)))


# ---- symbols
SYMS = {}
SYMNAMES = {}


def sym_id(s):
    if s not in SYMS:
        SYMS[s] = len(SYMS)
        SYMNAMES[SYMS[s]] = s
    return SYMS[s]


def sterm(x):
    return const(sym_id(x), 16) if isinstance(x, str) else x.t


def s_eq(a, b):
    return _sbool(cmp("=", sterm(a), sterm(b)))


def s_ite(c, a, b):
    t = ite(bterm(c), sterm(a), sterm(b))
    if is_const(t):
        return SYMNAMES[cval(t)]
    return SSym(t)


# ---- memory
def mem_read(mem, x):
    if isinstance(x, int):
        if x in mem.code:
            return mem.code[x]
        return _num(select(mem.arr, const(x, 32)), 8)
    # a symbolic address may land on the code overlay (a PC-relative operand
    # that reads the instruction's own words): check those bytes first
    a = term(x, 32)
    t = select(mem.arr, a)
    for ca, cb in mem.code.items():
        t = ite(cmp("=", a, const(ca, 32)), const(cb, 8), t)
    return _num(t, 8)


def mem_write(mem, x, v):
    if isinstance(x, int) and x in mem.code:
        raise ValueError("store into the code overlay at %#x" % x)
    a = const(x, 32) if isinstance(x, int) else term(x, 32)
    return SMem(mem.code, store(mem.arr, a, term(v, 8)))


def mem_ite(c, a, b):
    if a.code is not b.code and a.code != b.code:
        raise ValueError("code overlays differ")
    return SMem(a.code, ite(bterm(c), a.arr, b.arr))


# ---------------------------------------------------------------- evaluation in Python
def evaluate(t, env, memo=None):
    """env: var name -> int; array var name -> dict (missing bytes read 0)."""
    if memo is None:
        memo = {}
    stack = [t]
    while stack:
        n = stack[-1]
        if n in memo:
            stack.pop()
            continue
        op = n[0]
        kids = [a for a in n[2:] if isinstance(a, tuple)]
        pend = [k for k in kids if k not in memo]
        if pend:
            stack.extend(pend)
            continue
        stack.pop()
        memo[n] = _ev1(n, env, memo)
    return memo[t]


def _ev1(n, env, m):
    op, srt = n[0], n[1]
    w = srt[1] if srt[0] == "bv" else None
    a = n[2:]
    if op == "const":
        return a[0]
    if op == "var":
        return env[a[0]] & _mask(w)
    if op == "bconst":
        return a[0]
    if op == "arrvar":
        return ("base", a[0])
    if op == "store":
        return ("store", m[a[0]], m[a[1]], m[a[2]])
    if op == "select":
        arr, addr = m[a[0]], m[a[1]]
        while arr[0] == "store":
            if arr[2] == addr:
                return arr[3]
            arr = arr[1]
        return env[arr[1]].get(addr, 0)
    if op == "zext":
        return m[a[1]]
    if op == "sext":
        x = a[1]
        return _signed(m[x], sort_w(x)) & _mask(w)
    if op == "extract":
        return (m[a[2]] >> a[1]) & _mask(a[0] - a[1] + 1)
    if op in _BIN:
        return _BIN[op](m[a[0]], m[a[1]], w) & _mask(w)
    if op == "bvnot":
        return ~m[a[0]] & _mask(w)
    if op == "bvneg":
        return -m[a[0]] & _mask(w)
    if op in ("bvult", "bvslt", "="):
        x, y = m[a[0]], m[a[1]]
        if op == "=":
            return x == y
        if op == "bvult":
            return x < y
        ww = sort_w(a[0])
        return _signed(x, ww) < _signed(y, ww)
    if op == "ite":
        return m[a[1]] if m[a[0]] else m[a[2]]
    if op == "and":
        return m[a[0]] and m[a[1]]
    if op == "or":
        return m[a[0]] or m[a[1]]
    if op == "not":
        return not m[a[0]]
    raise ValueError(op)


# ---------------------------------------------------------------- SMT-LIB printing
def _sort_s(srt):
    if srt[0] == "bv":
        return "(_ BitVec %d)" % srt[1]
    if srt[0] == "bool":
        return "Bool"
    return "(Array (_ BitVec 32) (_ BitVec 8))"


class Printer:
    """Emits shared sub-terms once, as define-funs, in dependency order."""

    def __init__(self):
        self.names = {}
        self.lines = []
        self.decls = {}

    def name(self, t):
        if t in self.names:
            return self.names[t]
        stack = [t]
        while stack:
            n = stack[-1]
            if n in self.names:
                stack.pop()
                continue
            kids = [k for k in n[2:] if isinstance(k, tuple) and k not in self.names]
            if kids:
                stack.extend(kids)
                continue
            stack.pop()
            self.names[n] = self._emit(n)
        return self.names[t]

    def _emit(self, n):
        op, srt = n[0], n[1]
        a = n[2:]
        if op == "const":
            return "(_ bv%d %d)" % (a[0], srt[1])
        if op == "bconst":
            return "true" if a[0] else "false"
        if op in ("var", "arrvar"):
            nm = "|%s|" % a[0]
            self.decls[nm] = "(declare-const %s %s)" % (nm, _sort_s(srt))
            return nm
        if op in ("zext", "sext"):
            body = "((_ %s %d) %s)" % ("zero_extend" if op == "zext" else "sign_extend", a[0],
                                       self.names[a[1]])
        elif op == "extract":
            body = "((_ extract %d %d) %s)" % (a[0], a[1], self.names[a[2]])
        else:
            body = "(%s %s)" % (op, " ".join(self.names[k] for k in a))
        nm = "t%d" % _order[n]
        self.lines.append("(define-fun %s () %s %s)" % (nm, _sort_s(srt), body))
        return nm

    def text(self):
        return "\n".join(list(self.decls.values()) + self.lines)
