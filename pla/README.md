# The 68k PLA flows against the lifted MC68020 spec

The 68k front end (`m68k`, `gen_pla68k.py`) expands most opwords into a PLA
flow: a few uisa uops. This directory proves, one instruction at a time,
that the flow does what Yu's MC68020 spec (`../lift`) does. The proof
covers every value of d0-d7, a0-a7, the CCR and memory, for the given
extension words.

## What is compared

- **The flow side** (`prove_pla.cc`): the uisa flow table
  (`build/uisa_flows.inc`, from `spec/flows.yaml`). The PLA ROM is generated
  from this table, and `gen_pla68k.py` checks every PLA opword's template
  expansion against it. The flow runs symbolically with uisa's own op
  semantics, `build/uisa_smt.inc` (`tools/gen_smt.py`, from the `sem`
  strings in `spec/uisa.yaml`: the C-subset semantics the ISS also runs).
  The model (`model/uisa_machine.cc`) supplies three things: the flow
  selection (`select_flow`, second-level decode included), the immediates,
  and the full-format layout, all from the concrete extension words. The
  full-format address computation itself runs symbolically. The code is
  `prove_pnr`'s symbolic executor, cut down to flows.
- **The spec side** (`liftsmt.py`): `../lift/lift.py`'s lift, with every
  output defined, constants and the status symbol included.
- **The query:** the low 32 bits of each register and of the pc, the CCR's
  X N Z V C, and memory. Memory is compared by one free address outside the
  code overlay. Both sides read the instruction's own bytes from the overlay
  first, as the lift does. The input CCR's bits 7:5 are 0.
- **The solvers:** z3's API builds every term (the lift is read with z3's
  SMT-LIB parser, the flow is executed into z3 terms, the abstraction lemmas
  below are z3 checks). Each query is then decided by Bitwuzla, in-process
  through its C++ parser on the query's SMT-LIB text. On these queries
  Bitwuzla is much faster than z3 (DIVS.W `#imm` 4-7 s against 33-220 s;
  MULS.W with no abstraction 70 s, where z3 gives up after 10 minutes).
  Bitwuzla answers sat or unsat only, so a counterexample's model comes from
  z3. `PROVE_SOLVER=z3` decides with z3 instead; `PROVE_DUMP=DIR` writes each
  query to `DIR/<output>.smt2` for running other solvers.
- **Halts:** a uisa guest op's trap (a zero divide) must happen exactly
  where the spec halts with `trap-exception`. Inputs where the spec halts
  for any other reason (`divu-overflow`, `divs-overflow`: the spec leaves
  the 68020's overflow result undefined) are excluded, and the result says
  so.

## Multiply and divide

Proving two different multiplier (or divider) circuits equal is hard for
any bit-blasting solver: z3 ran out an hour on each of the six MULU/MULS.W
fast-path instructions, and Bitwuzla takes about a minute on one. The
multiplier is not where a flow goes wrong, so the proofs abstract it:

- **The lift** (`../lift/nqthm.py`, symbolic overrides): Yu's `itimes`,
  `iquotient` and `iremainder` build a sign-magnitude result (several
  magnitude products or quotients chosen by the operands' signs). They are
  replaced by one two's-complement `bvmul` / `bvsdiv` / `bvsrem`, as `logand`
  and `setn` are. `lift.py check N SEED muldiv` validates the overrides against
  the unmodified definitions run concretely (MULU/MULS/DIVU/DIVS.W only).
- **Both sides** (`prove_pla.cc`, `abs_op`): a multiply of two k-bit
  sign- (or zero-) extended operands (k = 16, 32) becomes an uninterpreted
  `mulk{s,u}`, commutative by argument order, its low half one function for both
  signs (`PROVE_ABSCONST=1` takes a constant operand too: MULx.L #imm); a 32-bit dividend by a 16- or
  32-bit divisor becomes `div32_k{s,u}` / `rem32_k{s,u}`, with SMT-LIB's zero
  divisor result written out. Each operand's extension is first proved as a
  lemma, so the replacement is exact; multiplies and divides by a constant are
  left bit-level. The solver then proves everything around the multiplier: operand
  selection, extension, which half lands where, the flags, writeback.
- A counterexample under the abstraction is reported only if the original
  terms agree with its model. Otherwise that output is decided again
  bit-level, without the abstraction (with `PROVE_SOLVER=z3` it is a
  `TIMEOUT` instead).
- A result that used the abstraction says `abstracted: <functions>`: that
  instruction's product or quotient was not checked bit-level.
  `PROVE_NO_ABSTRACT=1` turns the pass off.

The user state is SR = 0 (user, interrupt level 0), the pc is the lift's
`CODE` (0x00F01000), and each query has a 60 s limit (`PROVE_TIMEOUT_MS`;
`run_pla.py` passes 30 s).

## Lowered flows and millicode

By default the PLA rows are proved as the table holds them. `-L` proves the
flows the front end actually issues (`fe68k_scope.hh` in the m68k checkout:
`lower`, the MOVEM sequencer, `chunk_flow`); `-Lfold` adds `fold_bwb`
(base-update folding), `-Lmis` adds `split_mis` (misaligned accesses in byte
pieces). Pass `--flags=-L` (with the `=`) to `run_pla.py`.

Millicode opwords (and, with `-L`, MOVEM) are proved by running the routine
symbolically from its entry: x1 holds the opword, x2 / x3 the 8 bytes after it
(the given words, then the memory the spec reads), x4 the brief-format
fall-through, gpc the instruction's pc. Branches fork, paths merge at the same
micro-pc. Every exit is compared with the spec, and so is the exception path
(zero divide: vector 5, TRAPV: vector 7). `brk` paths, where the core stops,
are excluded and noted. An opword with no routine is `UNHANDLED no millicode
routine`.

DIVx.L with a 64-bit dividend (the bit-serial `divl` routine) times out:
equating a shift-and-subtract loop with one division is a divider-equivalence
proof that needs a loop invariant this tool does not have.

## Results

`prove_pla LIFT.smt2 HEX...` prints one of:

- `PROVED` (or `PROVED excluding spec halts: ...`)
- `CEX <outputs>`: a counterexample. `-v` prints the inputs and both sides'
  values; `-p NAME=VALUE` pins an input (a register, `ccr`, or `m32@ADDR`, the
  long at ADDR) to get a counterexample with chosen values.
- `NOTCMP <why>`: not comparable. Either the spec halts on every input (an
  instruction outside its coverage), or the flow is a decode-time exception
  (an illegal encoding).
- `UNHANDLED <why>`: an op this executor does not model (probes, cas, FP,
  CSRs, the return stack).
- `TIMEOUT <outputs>`

Sets of instructions:

- `extract.py OUT.json ELF...`: the instructions in the executable sections
  of `-mfast-path` ELFs (a linear sweep with uisa's `tools/m68kdec.py`
  lengths, kept when the map calls them PLA).
- `gen_all.py OUT.json [N]`: every PLA opword with N extension-word samples
  (edge values, then random), index words kept brief format.
- `gen_a7.py OUT.json [N]`: every PLA opword where A7 can be both an operand
  and moved by the instruction (A7 in an EA, A7 as an index, LINK / UNLK / PEA
  / JSR / BSR / RTS).
- `gen_mc.py OUT.json [N]`: every millicode opword, MULx.L / DIVx.L and the
  CCR immediates with extension words built from valid fields.
- `run_pla.py IN.json OUT.jsonl [-j N] [--flags=-L]`: proves a set in
  parallel, resumably.

The generators find the uisa checkout and the front end's opword map through
`UISA_DIR` and `PLA_FMAP` (`paths.py`; the defaults are the sibling checkouts
`../../uisa` and `../../m68k`). The Makefile takes `UISA` and `M68K` (its `uisa.h` must match uisa's). It builds
z3 and Bitwuzla itself, at the versions pinned in `../solvers/CMakeLists.txt`
(needs CMake, meson, ninja, a C++20 compiler, GMP and MPFR); installed ones are
not used.

See [../EXAMPLES.md](../EXAMPLES.md) for worked examples.
