# Enough Lisp to read the 1992 MC68020 specification

Boyer and Yu's specification, `nqthm/mc20-1.events`, is 573 definitions in
Nqthm's logic. Nqthm's logic is a small, pure Lisp, and the specification
uses only a little of it: about fifteen constructs, no macros, no
assignment, no loops. This page covers exactly those, for a reader who
knows C, Verilog or Python and has never read Lisp. It does not teach Common
Lisp or ACL2.

Every example below is copied from `mc20-1.events`.

## Reading the file

- `#| ... |#` is a block comment. The file opens with one holding the
  public-domain notice.
- `;` starts a line comment. Lines starting `;\` are the prose of the
  technical report. In them, `!q` and `!t` mark function and variable names,
  so `!qstepi` is the function `stepi`.
- Everything else is a sequence of *events*: 573 `defn`s, a few
  housekeeping events that load and save Nqthm's library, and one
  `prove-lemma` at the end.

## Syntax: everything is a call

A form is a parenthesised list whose first element is the function:

| Lisp | Means |
|---|---|
| `(plus x y)` | `x + y` |
| `(exp 2 n)` | `2 ** n` |
| `(remainder x (exp 2 n))` | `x % 2**n` |
| `(equal opcode 13)` | `opcode == 13` |
| `(lessp opmode 4)` | `opmode < 4` |
| `(head ins (b))` | `head(ins, b())` |

There are no infix operators and no precedence rules. Nesting is the only
structure, so the parentheses are the whole grammar. Read a form from the
outside in: the first word after each `(` is what's being done.

## `defn`: a function definition

```lisp
(defn head (x n)
  (remainder x (exp 2 n)))
```

This defines `head(x, n) = x % 2**n`: the low `n` bits of `x`. The parts
are the name, the parameter list, and one expression that is the body.
There is no `return`: a function's value is its body's value.

A definition with no parameters is a constant, and you call it to use it:

```lisp
(defn b () 8)
(defn w () 16)
(defn l () 32)
```

So `(l)` is 32, the length of a long word. You'll see `(b)`, `(w)` and `(l)`
everywhere as operand sizes in bits.

Some definitions end with an extra list after the body:

```lisp
(defn stepn (s n)
  (if (or (mc-haltp s) (zerop n))
      s
    (stepn (stepi s) (sub1 n)))
  ((lessp (count n))))
```

`((lessp (count n)))` is a hint for Nqthm, not part of the function. Nqthm
only accepts a recursive definition once it has proved the recursion
terminates, and this hint says why: `n` gets smaller on every call. Skip
these when reading for meaning.

## Values

### Numbers are natural numbers

The basic numbers are 0, 1, 2 and so on, unbounded. There are no fixed-width
machine words, which is why the specification spells out every truncation:

```lisp
(defn add (n x y)
  (head (plus x y) n))
```

`add` is an n-bit adder: add exactly, then keep the low `n` bits. A 32-bit
register value is just a natural number below 2³².

Arithmetic is total: every function returns a number for every input.

- `(difference 3 5)` is 0, not −2: subtraction stops at zero.
- `(sub1 0)` is 0.
- `(quotient x 0)` and `(remainder x 0)` don't fail.
- A non-number used as a number counts as 0. `fix` makes this explicit, and
  `(zerop x)` is true for 0 and for anything that isn't a number.

Negative integers exist but are a separate kind of value, built with
`minus`. `(negative-guts x)` gets the magnitude back. `(minus 0)` is a
distinct object, which is why `negp` excludes it:

```lisp
(defn negp (i)
  (and (negativep i)
       (not (equal i (minus 0)))))
```

The instruction semantics rarely use them. Two's complement is handled on
naturals: `nat-to-int` and `int-to-nat` convert at the edges, and `ext`
sign-extends.

### Bits are 0 and 1

A bit is the number 0 or 1, written `(b0)` and `(b1)`. Bit functions take
and return those numbers:

```lisp
(defn b-and (x y)
  (if (b0p x)
      (b0)
    (if (b0p y) (b0) (b1))))

(defn bitn (x n)
  (bcar (tail x n)))     ; bit n of x

(defn mbit (x n)
  (bitn x (sub1 n)))     ; the top bit of an n-bit value
```

`tail` is the matching shift: `(tail x n)` is `x // 2**n`. `(bits x i j)` is
bits `i` to `j` of `x`, like Verilog's `x[j:i]`.

### Truth values are `t` and `f`, not bits

Predicates such as `equal`, `lessp`, `zerop` and `b0p` return the truth
values `t` and `f`. `if` tests whether its first argument is `f`. Keep the two
kinds apart: `(b0)` is the number 0, not false. The specification converts
on purpose. `b0p` turns a bit into a truth value, and `add-z` below turns a
truth value into a bit.

### Symbols are names used as data

A quoted word is a symbol, a value that's only a name:

```lisp
(defn mc-haltp (s)
  (not (equal (mc-status s) 'running)))

(defn pc-odd-signal () 'pc_at_odd_address)
```

The machine's status is a symbol: `'running`, or the reason it stopped.
Symbols also tag where an operand lives: `'d` for a data register, `'a` for
an address register, `'m` for memory.

## Lists and pairs

`(cons a b)` makes a pair. `(car p)` is its first half and `(cdr p)` its
second. A list is a chain of pairs ending in `nil`, so `(list a b c)` is
`(cons a (cons b (cons c nil)))`.

The machine state is a list of five things:

```lisp
(defn mc-state (status regs pc ccr mem)
  (list status regs pc ccr mem))

(defn mc-status (s) (car s))
(defn mc-rfile (s) (cadr s))
(defn mc-pc (s) (head (caddr s) (l)))
```

`cadr`, `caddr` and so on combine `car` and `cdr`. Read the letters between
`c` and `r` right to left: `(cadr s)` is `(car (cdr s))`, the second
element, and `(caddr s)` is the third. So `mc-status`, `mc-rfile` and
`mc-pc` are the first, second and third elements of the state.

The register file is a list of 16 values, D0–D7 then A0–A7, read and
written by position:

```lisp
(defn get-nth (n lst)
  (if (zerop n)
      (car lst)
    (get-nth (sub1 n) (cdr lst))))
```

`get-nth` is ordinary recursion: element `n` of a list is element `n − 1`
of its tail. `put-nth` builds a new list with one element replaced.

## Control

- `(if test then else)` is the only conditional. A chain of decisions is a
  chain of nested `if`s.
- `and`, `or` and `not` work on truth values.
- `(let ((x e1) (y e2)) body)` names values for use in `body`. All the names
  are bound at once, and they're constants, not variables.

The instruction decoder is just nested `if`s on the top four bits of the
opword, with the encoding in comments:

```lisp
(defn execute-ins (ins s)
  (let ((opcode (opcode-field ins)))
    (if (lessp opcode 8)
        ...
        (if (lessp opcode 14)
            (if (equal opcode 12)
                (and-group (op-len ins) ins s)                ; 1100
              (add-group (opmode-field ins) ins s))           ; 1101
          ...))))
```

## No assignment: a new state each time

Nothing is ever modified. A function that "writes a register" returns a whole
new state, made by copying four fields of the old one and replacing the
fifth:

```lisp
(defn update-pc (new-pc s)
  (mc-state (mc-status s)
            (mc-rfile s)
            new-pc
            (mc-ccr s)
            (mc-mem s)))
```

Stopping the machine works the same way: `halt` returns the state with its
status replaced by the reason.

```lisp
(defn halt (signal s)
  (mc-state signal
            (mc-rfile s)
            (mc-pc s)
            (mc-ccr s)
            (mc-mem s)))
```

### Returning two things: pairs

A Lisp function returns one value. When the specification needs two, it
returns a pair, and the names say what's inside: `s&addr` is a state and an
operand's address, and `v&cvznx` is a result and its flags.

The effective-address calculation returns `s&addr`. The state comes back
because some addressing modes change registers (postincrement, predecrement)
or read extension words. For data-register direct, the address is the tag
`'d` and the register number:

```lisp
(defn dn-direct (rn s)
  (cons s (cons 'd rn)))
```

So `(car s&addr)` is the state, `(cadr s&addr)` the tag and `(cddr s&addr)`
the register number. `operand` reads an operand by tag:

```lisp
(defn operand (oplen addr s)
  (if (equal (car addr) 'd)
      (read-dn oplen (cdr addr) s)
    (if (equal (car addr) 'a)
        (read-an oplen (cdr addr) s)
      (if (equal (car addr) 'm)
          (read-mem (cdr addr) (mc-mem s) (op-sz oplen))
        (cdr addr)))))
```

The last case, with no tag, is an immediate operand: the "address" is the
value itself.

## Putting it together: `ADD.L D1,D0`

The opword is `0xD081` (`1101 000 0 10 000 001`). Here's the path through the
specification.

**1. One step.** `stepi` checks the pc is even and readable, reads the
opword, advances the pc by one word, and executes:

```lisp
(defn stepi (s)
  (if (evenp (mc-pc s))
      (if (pc-word-readp (mc-pc s) (mc-mem s))
          (execute-ins (current-ins (mc-pc s) s)
                       (update-pc (add (l) (mc-pc s) (wsz)) s))
        (halt (pc-signal) s))
    (halt (pc-odd-signal) s)))
```

**2. Decode.** The top four bits are 13 (`1101`), so `execute-ins` calls
`add-group` with the opmode field, bits 6–8, which is 2. In `add-group`,
2 is below 4 and isn't 3 (ADDA.W), so this is ADD with a data register as the
destination: `add-ins1`, with size `(op-len ins)`. Bits 6–7 are `10`, so
`op-len` is 8 × 2² = 32.

```lisp
(defn add-group (opmode ins s)
  (if (lessp opmode 4)
      (if (equal opmode 3)
          (adda-ins (w) ins s)
        (add-ins1 (op-len ins) ins s))
    ...))
```

**3. Execute.**

```lisp
(defn add-ins1 (oplen ins s)
  (if (add-addr-modep1 oplen ins)
      (let ((s&addr (mc-instate oplen ins s)))
        (if (mc-haltp (car s&addr))
            (car s&addr)
          (d-mapping oplen
                     (add-effect oplen
                                 (operand oplen (cdr s&addr) s)
                                 (read-dn oplen (d_rn ins) s))
                     (d_rn ins)
                     (car s&addr))))
    (halt (mode-signal) s)))
```

Read it as:
- If the source addressing mode isn't legal for ADD, halt with the reason.
- Compute the source's effective address. Mode 0 with register 1 gives
  the state paired with `(d . 1)`: data register 1, D1.
- If that halted the machine (an unreadable memory operand, say), return the
  halted state.
- Otherwise compute the effect from the source operand (D1) and the
  destination register (`d_rn`, bits 9–11: D0). Write it with `d-mapping`.

**4. The effect: a value and flags.**

```lisp
(defn add-effect (oplen sopd dopd)
  (cons (add oplen dopd sopd)
        (add-cvznx oplen sopd dopd)))
```

That's the 32-bit sum, paired with the five flags packed as a number:

```lisp
(defn cvznx (c v z n x)
  (plus (fix-bit c)
        (plus (times 2 (fix-bit v))
              (plus (times 4 (fix-bit z))
                    (plus (times 8 (fix-bit n))
                          (times 16 (fix-bit x)))))))
```

Each flag is its own function. Carry is the formula from Motorola's manual,
written with bit operations on the top bits of the source, the destination
and the result:

```lisp
(defn add-c (n sopd dopd)
  (let ((result (add n sopd dopd)))
    (b-or (b-or (b-and (mbit sopd n) (mbit dopd n))
                (b-and (b-not (mbit result n)) (mbit dopd n)))
          (b-and (mbit sopd n) (b-not (mbit result n))))))
```

That's C = Sm·Dm + ¬Rm·Dm + Sm·¬Rm. Zero turns a truth value back into a
bit:

```lisp
(defn add-z (oplen sopd dopd)
  (if (equal (add oplen dopd sopd) 0)
      (b1) (b0)))
```

**5. Write back.** `d-mapping` returns the new state: the value written to
D0 and the five flags written to the CCR's low five bits. Status, pc and
memory are copied.

```lisp
(defn d-mapping (oplen v&cvznx addr s)
  (mc-state (mc-status s)
            (write-rn oplen (car v&cvznx) addr (mc-rfile s))
            (mc-pc s)
            (set-cvznx (cdr v&cvznx) (mc-ccr s))
            (mc-mem s)))
```

ADD.B and ADD.W are the same path with `oplen` 8 or 16. `write-rn` replaces
only the low `oplen` bits of the register, which is how a byte or word write
leaves the rest of D0 alone.

## Cheat sheet

| Form | Meaning |
|---|---|
| `(defn f (a b) body)` | define `f(a, b) = body` |
| `(f x y)` | call `f(x, y)` |
| `(if c a b)` | `c ? a : b`, where `c` is false only when it's `f` |
| `(let ((x e)) body)` | `body` with `x = e` |
| `(and p q)`, `(or p q)`, `(not p)` | logic on truth values |
| `(equal x y)`, `(lessp x y)`, `(leq x y)`, `(zerop x)` | `==`, `<`, `<=`, `x == 0` |
| `(plus x y)`, `(difference x y)`, `(times x y)` | `+`, `max(x − y, 0)`, `*` |
| `(quotient x y)`, `(remainder x y)`, `(exp x y)` | `//`, `%`, `**` |
| `(add1 x)`, `(sub1 x)` | `x + 1`, `max(x − 1, 0)` |
| `(head x n)`, `(tail x n)` | `x % 2**n`, `x // 2**n` |
| `(bits x i j)`, `(bitn x n)`, `(mbit x n)` | `x[j:i]`, `x[n]`, `x[n-1]` |
| `(b0)`, `(b1)`, `b-and`, `b-or`, `b-not`, `b0p` | bits as 0 and 1, and bit-to-truth |
| `'running`, `'d` | a symbol: a name used as a value |
| `(cons a b)`, `(car p)`, `(cdr p)` | make a pair, first half, second half |
| `(cadr x)`, `(caddr x)`, `(cddr x)` | second element, third element, rest after two |
| `(list a b c)` | a three-element list |
| `#| ... |#`, `;`, `;\` | block comment, line comment, report prose |
| `((lessp (count n)))` after a body | termination hint for Nqthm, skip it |

## Where this goes next

The SMT lift in [`lift/`](lift/) runs these definitions without
translating them. [`lift/nqthm.py`](lift/nqthm.py) is a small interpreter
for exactly the constructs above. In symbolic mode it replaces only the
bit-recursion helpers (`head`, `tail`, `logand`, `logor`, `logeor`, `setn`)
and byte-level memory with bit-vector versions. [BACKGROUND.md](BACKGROUND.md)
explains the 1992 model and why the lift works this way.
