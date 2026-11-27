#!/usr/bin/env python3
"""Lift one MC68020 instruction from Boyer & Yu's Nqthm spec to SMT, and
check the lift against the spec run concretely.

  lift.py check [N] [SEED]    random instructions: symbolic lift evaluated at
                              random inputs == the unmodified spec run on them
  lift.py smt HEX [HEX ...]   print the SMT-LIB terms for one instruction
                              (opword and extension words, hex)
"""

import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import nqthm  # noqa: E402
import smt  # noqa: E402
from nqthm import Cons, plist, to_py_list  # noqa: E402

EVENTS = os.environ.get("MC20_EVENTS", os.path.join(HERE, "..", "nqthm", "mc20-1.events"))
DEFS = nqthm.read_events(EVENTS)
CODE = 0x00F01000
REGS = ["d%d" % i for i in range(8)] + ["a%d" % i for i in range(8)]


# ---------------------------------------------------------------- states
def concrete_state(I, words, regs, ccr, data):
    code = words_to_bytes(words)
    tree = "nil"
    for a, b in sorted(list(data.items()) + list(code.items())):
        tree = I.call("write", [b, a, 32, tree])
    rom = I.call("write", [plist("rom"), CODE >> 12, 20, "nil"])
    mem = Cons(rom, tree)
    return plist("running", plist(*regs), CODE, ccr, mem)


def symbolic_state(words):
    regs = [smt.SNum(smt.var(r, 32), 32) for r in REGS]
    ccr = smt.SNum(smt.var("ccr", 8), 8)
    mem = smt.SMem(words_to_bytes(words), smt.arrvar("mem"))
    return plist("running", plist(*regs), CODE, ccr, mem)


def words_to_bytes(words):
    out = {}
    for i, w in enumerate(words):
        out[CODE + 2 * i] = (w >> 8) & 0xFF
        out[CODE + 2 * i + 1] = w & 0xFF
    return out


def tree_bytes(bt, depth=32, prefix=0, out=None):
    """The (address, byte) pairs stored in a fully written Nqthm data tree."""
    if out is None:
        out = {}
    if not isinstance(bt, Cons):
        return out
    if depth == 0:
        v = bt.car
        if v != 0:
            out[prefix] = v
        return out
    br0, br1 = bt.cdr.car if isinstance(bt.cdr, Cons) else "nil", bt.cdr.cdr if isinstance(bt.cdr, Cons) else "nil"
    tree_bytes(br0, depth - 1, prefix << 1, out)
    tree_bytes(br1, depth - 1, (prefix << 1) | 1, out)
    return out


def lift(words):
    I = nqthm.Interp(DEFS, symbolic=True)
    s1 = I.call("stepi", [symbolic_state(words)])
    status, regs, pc, ccr, mem = to_py_list(s1)
    return dict(status=status, regs=to_py_list(regs), pc=pc, ccr=ccr, mem=mem)


# ---------------------------------------------------------------- evaluation of a lift
def ev_num(x, env, memo):
    if isinstance(x, int):
        return x
    v = smt.evaluate(x.t, env, memo)
    return smt._signed(v, x.w) if x.s else v


def ev_sym(x, env, memo):
    if isinstance(x, str):
        return x
    return smt.SYMNAMES[smt.evaluate(x.t, env, memo)]


def ev_mem(m, env, memo):
    arr = smt.evaluate(m.arr, env, memo)
    out = dict(env["mem"])
    writes = []
    while arr[0] == "store":
        writes.append((arr[2], arr[3]))
        arr = arr[1]
    for a, b in reversed(writes):
        out[a] = b
    out.update(m.code)
    return {a: b for a, b in out.items() if b != 0}


# ---------------------------------------------------------------- random instructions
EA_MODES = [(0, None), (1, None), (2, None), (3, None), (4, None), (5, "d16"), (6, "brief"),
            (7, 0), (7, 1), (7, 2), (7, 3), (7, 4)]


def rand_ea(rnd, size_words):
    mode, kind = rnd.choice(EA_MODES)
    reg = rnd.randrange(8)
    ext = []
    if mode == 5:
        ext = [rnd.randrange(1 << 16)]
    elif mode == 6:
        # brief index word: D/A, reg, W/L, scale (020), 0, d8
        if rnd.random() < 0.8:
            ext = [(rnd.randrange(16) << 12) | (rnd.randrange(2) << 11) | (rnd.randrange(4) << 9)
                   | rnd.randrange(256)]
        else:
            # full format: random but sane-ish (bd/od sizes 1..3 encoded)
            bs, is_, bd, iis = rnd.randrange(2), rnd.randrange(2), rnd.choice([1, 2, 3]), rnd.choice([0, 1, 2, 3, 5, 6, 7])
            w = (rnd.randrange(16) << 12) | (rnd.randrange(2) << 11) | (rnd.randrange(4) << 9) | 0x100 \
                | (bs << 7) | (is_ << 6) | (bd << 4) | iis
            ext = [w] + [rnd.randrange(1 << 16) for _ in range({1: 0, 2: 1, 3: 2}[bd])] \
                + [rnd.randrange(1 << 16) for _ in range({0: 0, 1: 0, 2: 1, 3: 2, 5: 0, 6: 1, 7: 2}[iis])]
    elif mode == 7:
        reg = kind
        if kind == 0:
            ext = [rnd.randrange(1 << 16)]
        elif kind == 1:
            ext = [rnd.randrange(1 << 16), rnd.randrange(1 << 16)]
        elif kind == 2:
            ext = [rnd.randrange(1 << 16)]
        elif kind == 3:
            ext = [(rnd.randrange(16) << 12) | (rnd.randrange(2) << 11) | (rnd.randrange(4) << 9)
                   | rnd.randrange(256)]
        elif kind == 4:
            ext = [rnd.randrange(1 << 16) for _ in range(size_words)]
    return (mode << 3) | reg, ext


def rand_insn(rnd, kinds=None):
    """An opword drawn mostly from the integer user-mode groups the spec covers."""
    sz = rnd.randrange(3)                     # 00 b, 01 w, 10 l
    szw = 2 if sz == 2 else 1
    ea, ext = rand_ea(rnd, szw)
    dn = rnd.randrange(8)
    kind = rnd.choice(kinds) if kinds else rnd.randrange(14)
    if kind == 0:                            # ADD/SUB/AND/OR <ea>,Dn  and Dn,<ea>
        base = rnd.choice([0xD000, 0x9000, 0xC000, 0x8000, 0xB000])
        dirbit = rnd.randrange(2) << 8
        return [base | (dn << 9) | dirbit | (sz << 6) | ea] + ext
    if kind == 1:                            # MOVE
        msz = rnd.choice([1, 3, 2])
        dst, dext = rand_ea(rnd, 1)
        dreg, dmode = dst & 7, dst >> 3
        return [(msz << 12) | (dreg << 9) | (dmode << 6) | ea] + ext + dext
    if kind == 2:                            # ADDQ/SUBQ
        return [0x5000 | (rnd.randrange(8) << 9) | (rnd.randrange(2) << 8) | (sz << 6) | ea] + ext
    if kind == 3:                            # MOVEQ
        return [0x7000 | (dn << 9) | rnd.randrange(256)]
    if kind == 4:                            # shifts / rotates on Dn
        return [0xE000 | (rnd.randrange(8) << 9) | (rnd.randrange(2) << 8) | (sz << 6)
                | (rnd.randrange(2) << 5) | (rnd.randrange(4) << 3) | dn]
    if kind == 5:                            # NEG/NEGX/NOT/CLR/TST
        base = rnd.choice([0x4400, 0x4000, 0x4600, 0x4200, 0x4A00])
        return [base | (sz << 6) | ea] + ext
    if kind == 6:                            # ADDA/SUBA/CMPA
        base = rnd.choice([0xD0C0, 0x90C0, 0xB0C0])
        return [base | (dn << 9) | (rnd.randrange(2) << 8) | ea] + ext
    if kind == 7:                            # immediate ops: ORI ANDI SUBI ADDI EORI CMPI
        base = rnd.choice([0x0000, 0x0200, 0x0400, 0x0600, 0x0A00, 0x0C00])
        imm = [rnd.randrange(1 << 16) for _ in range(szw)]
        return [base | (sz << 6) | ea] + imm + ext
    if kind == 8:                            # MULU/MULS/DIVU/DIVS .W
        base = rnd.choice([0xC0C0, 0xC1C0, 0x80C0, 0x81C0])
        return [base | (dn << 9) | ea] + ext
    if kind == 9:                            # bit ops, dynamic and static
        if rnd.randrange(2):
            return [0x0100 | (dn << 9) | (rnd.randrange(4) << 6) | ea] + ext
        return [0x0800 | (rnd.randrange(4) << 6) | ea, rnd.randrange(256)] + ext
    if kind == 10:                           # Bcc / BRA / BSR with 8- or 16-bit displacement
        d8 = rnd.randrange(256)
        w = [0x6000 | (rnd.randrange(16) << 8) | d8]
        return w + ([rnd.randrange(1 << 16)] if d8 == 0 else [])
    if kind == 11:                           # Scc, DBcc
        if rnd.randrange(2):
            return [0x50C0 | (rnd.randrange(16) << 8) | ea] + ext
        return [0x50C8 | (rnd.randrange(16) << 8) | dn, rnd.randrange(1 << 16)]
    if kind == 12:                           # EXT/EXTB/SWAP/EXG/LEA/PEA
        c = rnd.randrange(5)
        if c == 0:
            return [rnd.choice([0x4880, 0x48C0, 0x49C0]) | dn]
        if c == 1:
            return [0x4840 | dn]
        if c == 2:
            return [0xC100 | (dn << 9) | (rnd.choice([0x08, 0x09, 0x11]) << 3) | rnd.randrange(8)]
        if c == 3:
            return [0x41C0 | (dn << 9) | ea] + ext
        return [0x4840 | ea] + ext
    # ADDX/SUBX/CMPM register forms and memory forms
    base = rnd.choice([0xD100, 0x9100, 0xB108])
    return [base | (dn << 9) | (sz << 6) | (rnd.randrange(2) << 3) | rnd.randrange(8)]


def check(n, seed, kinds=None):
    rnd = random.Random(seed)
    stats = {"ok": 0, "lift_error": 0, "same_halt": 0}
    bad = 0
    for i in range(n):
        words = rand_insn(rnd, kinds)
        regs = [rnd.choice([rnd.randrange(1 << 32), rnd.randrange(16), (1 << 32) - 1 - rnd.randrange(16),
                            0x7FFFFFFF, 0x80000000, 0x10000 + rnd.randrange(1 << 12)]) for _ in range(16)]
        ccr = rnd.randrange(32)
        data = {}
        for r in regs[8:] + [w for w in words[1:]]:
            for off in range(-24, 24):
                a = (r + off) % (1 << 32)
                if rnd.random() < 0.7 and not (CODE <= a < CODE + 64):
                    data[a] = rnd.randrange(256)
        # concrete reference: the unmodified definitions
        C = nqthm.Interp(DEFS, symbolic=False)
        s0 = concrete_state(C, words, regs, ccr, data)
        s1 = C.call("stepi", [s0])
        cstatus, cregs, cpc, cccr, cmem = to_py_list(s1)
        cregs = to_py_list(cregs)
        cbytes = tree_bytes(cmem.cdr)
        try:
            L = lift(words)
        except Exception as e:  # noqa: BLE001
            stats["lift_error"] += 1
            print("LIFT ERROR %s: %s: %s" % (" ".join("%04x" % w for w in words), type(e).__name__, e))
            continue
        env = dict(zip(REGS, regs))
        env["ccr"] = ccr
        env["mem"] = data
        memo = {}
        got = dict(status=ev_sym(L["status"], env, memo),
                   regs=[ev_num(r, env, memo) for r in L["regs"]],
                   pc=ev_num(L["pc"], env, memo), ccr=ev_num(L["ccr"], env, memo),
                   mem=ev_mem(L["mem"], env, memo))
        want = dict(status=cstatus, regs=cregs, pc=cpc, ccr=cccr, mem=cbytes)
        if got["status"] != "running" and want["status"] == got["status"]:
            stats["same_halt"] += 1
            continue
        if got != want:
            bad += 1
            print("MISMATCH %s" % " ".join("%04x" % w for w in words))
            for k in want:
                if got[k] != want[k]:
                    if k == "mem":
                        ks = sorted(set(got[k]) ^ set(want[k]) | {a for a in got[k] if want[k].get(a) != got[k][a]})
                        print("  mem differs at", [hex(a) for a in ks[:8]])
                    else:
                        print("  %s: lift %r spec %r" % (k, got[k], want[k]))
            continue
        stats["ok"] += 1
    print("checked %d: %s, mismatches %d" % (n, stats, bad))
    return bad


def smt_text(words):
    L = lift(words)
    P = smt.Printer()
    outs = []
    for name, v in [("status", L["status"]), ("pc", L["pc"]), ("ccr", L["ccr"])] + list(zip(REGS, L["regs"])):
        if isinstance(v, str):
            outs.append("; %s = '%s" % (name, v))
        elif isinstance(v, int):
            outs.append("; %s = %#x" % (name, v))
        else:
            outs.append("(define-fun out_%s () %s %s)" % (name, smt._sort_s(v.t[1]), P.name(v.t)))
    outs.append("(define-fun out_mem () %s %s)" % (smt._sort_s(smt.ARR), P.name(L["mem"].arr)))
    return P.text() + "\n" + "\n".join(outs)


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "smt":
        print(smt_text([int(x, 16) for x in sys.argv[2:]]))
    else:
        n = int(sys.argv[2]) if len(sys.argv) > 2 else 200
        seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
        # "muldiv": only MULU/MULS/DIVU/DIVS .W (validates the itimes override)
        kinds = [8] if len(sys.argv) > 4 and sys.argv[4] == "muldiv" else None
        sys.exit(1 if check(n, seed, kinds) else 0)
