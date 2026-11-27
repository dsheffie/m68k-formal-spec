#!/usr/bin/env python3
"""The lift of one instruction as SMT-LIB with every output defined (lift.py's
smt_text prints constant outputs as comments):

  out_status  (_ BitVec 16), the status symbol's code; ; running = <code>
  out_pc out_ccr out_d0..out_a7  bit-vectors (constants as 64-bit numerals)
  out_mem     the data array (the code overlay is the instruction's bytes, at
              lift.CODE: a load there reads them first)

  liftsmt.py HEX [HEX ...]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "lift"))
import lift  # noqa: E402
import smt  # noqa: E402


def text(words):
    L = lift.lift(words)
    P = smt.Printer()
    outs = ["; code %#x" % lift.CODE, "; running = %d" % smt.sym_id("running")]
    st = L["status"]
    if isinstance(st, str):
        outs.append("(define-fun out_status () (_ BitVec 16) (_ bv%d 16))" % smt.sym_id(st))
        outs.append("; status = '%s" % st)
    else:
        outs.append("(define-fun out_status () (_ BitVec 16) %s)" % P.name(st.t))
    for name, v in [("pc", L["pc"]), ("ccr", L["ccr"])] + list(zip(lift.REGS, L["regs"])):
        if isinstance(v, int):
            outs.append("(define-fun out_%s () (_ BitVec 64) (_ bv%d 64))" % (name, v % (1 << 64)))
        else:
            outs.append("(define-fun out_%s () %s %s)" % (name, smt._sort_s(v.t[1]), P.name(v.t)))
    outs.append("(define-fun out_mem () %s %s)" % (smt._sort_s(smt.ARR), P.name(L["mem"].arr)))
    outs += ["; sym %d %s" % (k, v) for k, v in sorted(smt.SYMNAMES.items())]
    return P.text() + "\n" + "\n".join(outs) + "\n"


if __name__ == "__main__":
    sys.stdout.write(text([int(x, 16) for x in sys.argv[1:]]))
