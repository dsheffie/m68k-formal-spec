#!/usr/bin/env python3
"""Every PLA opword (pla68k_fmap.hex kind 1) with generated extension words:
sample 0 edge values (0x0000 / 0xffff / 0x8000 / 0x7fff by position), the
rest random; an index word (paths.index_word_offsets) is kept brief
format (bit 8 clear). KINDS (comma-separated, default 1) picks the map kinds:
2 is MOVEM (the sequencer, proved with prove_pla -L), whose register mask
gets MOVEM_SAMPLES samples (default 24: edge masks, single registers, random).

  gen_all.py OUT.json [SAMPLES] [KINDS]
"""
import json, os, random, sys
import paths  # noqa: E402

FMAP = paths.fmap()
EDGE = [0x0000, 0xFFFF, 0x8000, 0x7FFF, 0x0001, 0xFFFE]
out, ns = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 2
kinds = [int(k) for k in sys.argv[3].split(",")] if len(sys.argv) > 3 else [1]
nm = int(os.environ.get("MOVEM_SAMPLES", "24"))
MASKS = [0x0000, 0xFFFF, 0x0001, 0x8000, 0x00FF, 0xFF00, 0x7FFF, 0xFFFE]
rnd = random.Random(1)
insns = []
for op in range(65536):
    v = FMAP[op]
    if v >> 23 not in kinds:
        continue
    n = ((v >> 12) & 15) // 2 - 1
    idx = {o // 2 - 1 for o in paths.index_word_offsets(op)}
    movem = v >> 23 == 2
    for s in range(nm if movem else ns):
        ext = [(EDGE[(op + k) % len(EDGE)] if s == 0 else rnd.randrange(1 << 16)) for k in range(n)]
        if movem and n:   # the mask: edge masks, then single registers, then random
            ext[0] = MASKS[s] if s < len(MASKS) else (1 << rnd.randrange(16)) if s < 12 else rnd.randrange(1 << 16)
        for k in idx:
            if 0 <= k < n:
                ext[k] &= ~0x0100
        insns.append([op] + ext)
json.dump({"insns": insns}, open(out, "w"))
print("%d instructions" % len(insns))
