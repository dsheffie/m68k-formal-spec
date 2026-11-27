"""Where the other checkouts are, for the instruction-set generators:
UISA_DIR (the uisa repository: tools/m68kdec.py, build/), and PLA_FMAP (the
68k front end's pla68k_fmap.hex: which opwords are PLA flows). Defaults: the
sibling checkouts ../../uisa and ../../m68k."""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
UISA_DIR = os.environ.get("UISA_DIR", os.path.join(HERE, "..", "..", "uisa"))
PLA_FMAP = os.environ.get("PLA_FMAP", os.path.join(HERE, "..", "..", "m68k", "pla68k_fmap.hex"))


def fmap():
    return [int(l, 16) for l in open(PLA_FMAP) if l.strip()]


def ea_ext_words(mode, reg, size_words):
    """extension words an EA takes, assuming a brief index word"""
    if mode in (5, 6):
        return 1
    if mode == 7:
        return {0: 1, 1: 2, 2: 1, 3: 1, 4: size_words}.get(reg, 0)
    return 0


def index_word_offsets(op):
    """byte offsets (from the opword) of the index extension words of the
    instruction's indexed EAs (An,Xn) / (PC,Xn)"""
    offs = []
    g = op >> 12
    if g in (1, 2, 3):                                  # MOVE / MOVEA
        sw = 2 if g == 2 else 1
        sm, sr = (op >> 3) & 7, op & 7
        dm, dr = (op >> 6) & 7, (op >> 9) & 7
        if sm == 6 or (sm == 7 and sr == 3):
            offs.append(2)
        if dm == 6 or (dm == 7 and dr == 3):
            offs.append(2 + 2 * ea_ext_words(sm, sr, sw))
        return offs
    pre = 0
    if g == 0:
        if (op & 0x0100) == 0 and ((op >> 9) & 7) in (0, 1, 2, 3, 5, 6):
            pre = 2 if ((op >> 6) & 3) == 2 else 1      # ORI..CMPI #imm
        elif ((op >> 8) & 0xf) == 8:
            pre = 1                                     # static BTST/BCHG/BCLR/BSET
        elif (op & 0x0100) == 0 and ((op >> 9) & 7) == 7:
            pre = 1                                     # MOVES, CAS.L: the extension word first
    elif (op & 0xfb80) == 0x4880:
        pre = 1                                         # MOVEM: the register mask first
    elif (op & 0xff80) == 0x4c00:
        pre = 1                                         # MULx.L / DIVx.L: the extension word first
    elif (op & 0xf8c0) == 0xe8c0:
        pre = 1                                         # bit field: the extension word first
    m, r = (op >> 3) & 7, op & 7
    if m == 6 or (m == 7 and r == 3):
        offs.append(2 + 2 * pre)
    return offs
