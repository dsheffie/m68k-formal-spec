#!/usr/bin/env python3
"""Every PLA opword (pla68k_fmap.hex kind 1) with generated extension words:
sample 0 edge values (0x0000 / 0xffff / 0x8000 / 0x7fff by position), sample 1
random; an index word (paths.index_word_offsets) is kept brief
format (bit 8 clear).

  gen_all.py OUT.json [SAMPLES]
"""
import json, os, random, sys
import paths  # noqa: E402

FMAP = paths.fmap()
EDGE = [0x0000, 0xFFFF, 0x8000, 0x7FFF, 0x0001, 0xFFFE]
out, ns = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 2
rnd = random.Random(1)
insns = []
for op in range(65536):
    v = FMAP[op]
    if v >> 23 != 1:
        continue
    n = ((v >> 12) & 15) // 2 - 1
    idx = {o // 2 - 1 for o in paths.index_word_offsets(op)}
    for s in range(ns):
        ext = [(EDGE[(op + k) % len(EDGE)] if s == 0 else rnd.randrange(1 << 16)) for k in range(n)]
        for k in idx:
            if 0 <= k < n:
                ext[k] &= ~0x0100
        insns.append([op] + ext)
json.dump({"insns": insns}, open(out, "w"))
print("%d instructions (%d opwords)" % (len(insns), len(insns) // ns))
