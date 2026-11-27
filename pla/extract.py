#!/usr/bin/env python3
"""The PLA instructions -mfast-path code contains: a linear sweep of each
ELF's executable segments with uisa's decoder (tools/m68kdec.py lengths; the
fast-path checker shows the code has no jump tables or full-format words),
keeping the instructions the map (pla68k_fmap.hex) calls PLA.

  extract.py OUT.json ELF...    -> {"insns": [[opword, ext...], ...], "counts": {...}}
"""
import collections, json, os, struct, sys
import paths  # noqa: E402
sys.path.insert(0, os.path.join(paths.UISA_DIR, "tools"))
import m68kdec  # noqa: E402

FMAP = paths.fmap()


def segments(path):
    """the executable sections (SHF_EXECINSTR): .text, not the read-only data
    an executable segment also holds"""
    b = open(path, "rb").read()
    shoff, = struct.unpack_from(">I", b, 0x20)
    shentsize, shnum = struct.unpack_from(">HH", b, 0x2e)
    for i in range(shnum):
        name, typ, flags, addr, off, size = struct.unpack_from(">IIIIII", b, shoff + i * shentsize)
        if typ == 1 and flags & 4:
            yield addr, b[off:off + size]


def main():
    out, elfs = sys.argv[1], sys.argv[2:]
    seen = collections.OrderedDict()
    counts = collections.Counter()
    for e in elfs:
        for va, data in segments(e):
            k = 0
            while k + 2 <= len(data):
                op = (data[k] << 8) | data[k + 1]
                n, _ = m68kdec.length(op)
                n = max(2, n)
                words = [(data[k + j] << 8) | data[k + j + 1] for j in range(0, min(n, len(data) - k) - 1, 2)]
                kind = FMAP[op] >> 23
                full = any((o // 2) < len(words) and (words[o // 2] & 0x100) for o in paths.index_word_offsets(op))
                if len(words) * 2 < n:
                    kind = "truncated"
                elif full:
                    kind = "full-format"
                counts[kind] += 1
                if kind == 1:
                    seen[tuple(words)] = seen.get(tuple(words), 0) + 1
                k += n
    json.dump({"insns": [list(w) for w in seen], "uses": list(seen.values()), "counts": dict(counts)}, open(out, "w"))
    ops = {w[0] for w in seen}
    print("%d instructions swept (by map kind %s); %d distinct PLA instructions, %d opwords, %d classes"
          % (sum(counts.values()), dict(counts), len(seen), len(ops), len({o & 0xF1F8 for o in ops})))


main()
