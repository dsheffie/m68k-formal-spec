#!/usr/bin/env python3
"""The PLA opwords where A7 can be both an operand and implicitly moved:
every opword with A7 in an EA field (modes (A7), (A7)+, -(A7), d16(A7),
d8(A7,Xn)), every opword with an index word (with A7 as the index, word and
long), and the stack instructions (LINK, UNLK, PEA, JSR, BSR, RTS).

  gen_a7.py OUT.json [SAMPLES]
"""
import json, os, random, sys
import paths  # noqa: E402

FMAP = paths.fmap()
EDGE = [0x0000, 0xFFFF, 0x8000, 0x7FFF, 0x0001, 0xFFFE]
out, ns = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 3
rnd = random.Random(7)


def a7_ea(mode, reg):
    return reg == 7 and 2 <= mode <= 6


def stackop(op):
    return (0x4e50 <= op <= 0x4e5f or (op & 0xffc0) == 0x4840 or (op & 0xff80) == 0x4e80
            or (op & 0xff00) == 0x6100 or op == 0x4e75)


insns = []
for op in range(65536):
    v = FMAP[op]
    if v >> 23 != 1:
        continue
    n = ((v >> 12) & 15) // 2 - 1
    idx = [o // 2 - 1 for o in paths.index_word_offsets(op)]
    idx = [k for k in idx if 0 <= k < n]
    src = a7_ea((op >> 3) & 7, op & 7)
    dst = (op >> 12) in (1, 2, 3) and a7_ea((op >> 6) & 7, (op >> 9) & 7)
    if not (src or dst or idx or stackop(op)):
        continue
    for s in range(ns):
        ext = [(EDGE[(op + k) % len(EDGE)] if s == 0 else rnd.randrange(1 << 16)) for k in range(n)]
        for k in idx:
            ext[k] &= ~0x0100
            # sample 1: A7.L as the index, sample 2: A7.W, sample 0: as drawn
            if s == 1:
                ext[k] = (ext[k] & 0x07ff) | 0xf800
            elif s == 2:
                ext[k] = (ext[k] & 0x07ff) | 0xf000
        insns.append([op] + ext)
json.dump({"insns": insns}, open(out, "w"))
print("%d instructions" % len(insns))
