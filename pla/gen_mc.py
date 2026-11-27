#!/usr/bin/env python3
"""Every millicode opword (pla68k_fmap.hex kind 3) with generated extension
words, for prove_pla (which runs the routine, or the second-level PLA flow
select_flow picks: MULx.L, DIVx.L with a 32-bit dividend).

Extension words the spec reads as fields are built from valid fields, so that
the spec's reserved-bit halts do not hide the instruction:
  MULx.L / DIVx.L  register numbers, signed (bit 11) and size (bit 10)
                   random, the other bits 0
  ORI / ANDI / EORI to CCR   the immediate's upper byte 0
Everything else: sample 0 edge values, the rest random (as gen_all.py).

  gen_mc.py OUT.json [SAMPLES]   (MULx.L / DIVx.L: 4 x SAMPLES)
"""
import json, random, sys
import paths  # noqa: E402

FMAP = paths.fmap()
EDGE = [0x0000, 0xFFFF, 0x8000, 0x7FFF, 0x0001, 0xFFFE]
out, ns = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 2
rnd = random.Random(2)
insns = []
for op in range(65536):
    v = FMAP[op]
    if v >> 23 != 3:
        continue
    n = max(((v >> 12) & 15) // 2 - 1, 0)
    idx = {o // 2 - 1 for o in paths.index_word_offsets(op)}
    muldiv = (op & 0xff80) == 0x4c00
    ccr = op in (0x003C, 0x023C, 0x0A3C)
    for s in range(4 * ns if muldiv else ns):
        ext = [(EDGE[(op + k) % len(EDGE)] if s == 0 else rnd.randrange(1 << 16)) for k in range(n)]
        if muldiv and n:
            ext[0] = (rnd.randrange(8) << 12) | (rnd.randrange(4) << 10) | rnd.randrange(8)
            if s < 8:   # every signed / size combination, Dh / Dr = Dl / Dq and not
                ext[0] = (ext[0] & ~0x0C07) | ((s & 3) << 10) | (((ext[0] >> 12) & 7) if s < 4 else ((ext[0] >> 12) + 1) & 7)
        if ccr and n:
            ext[0] &= 0x00FF
        for k in idx:
            if 0 <= k < n:
                ext[k] &= ~0x0100
        insns.append([op] + ext)
json.dump({"insns": insns}, open(out, "w"))
print("%d instructions" % len(insns))
