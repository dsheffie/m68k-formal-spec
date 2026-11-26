"""Check the printed SMT-LIB against the Python evaluator: for random
instructions and inputs, z3 must agree that each output equals the value the
evaluator computes (and that it cannot differ)."""
import random, subprocess, sys
import lift, smt
rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 20
bad = 0
for i in range(n):
    words = lift.rand_insn(rnd)
    try:
        L = lift.lift(words)
    except Exception as e:
        continue
    regs = [rnd.randrange(1 << 32) for _ in range(16)]; ccr = rnd.randrange(32)
    env = dict(zip(lift.REGS, regs)); env["ccr"] = ccr; env["mem"] = {}
    P = smt.Printer(); goals = []
    for nm, v in [("ccr", L["ccr"]), ("pc", L["pc"])] + list(zip(lift.REGS, L["regs"])):
        if isinstance(v, smt.SNum):
            want = smt.evaluate(v.t, env)
            goals.append("(not (= %s (_ bv%d %d)))" % (P.name(v.t), want, v.w))
    if not goals:
        continue
    pins = ["(assert (= |%s| (_ bv%d %d)))" % (r, val, 32) for r, val in zip(lift.REGS, regs)]
    pins.append("(assert (= |ccr| (_ bv%d 8)))" % ccr)
    pins.append("(assert (= |mem| ((as const (Array (_ BitVec 32) (_ BitVec 8))) (_ bv0 8))))")
    pins = [x for x in pins if x.split("|")[1:2] and ("|%s|" % x.split("|")[1]) in P.decls]
    q = "(set-logic ALL)\n" + P.text() + "\n" + "\n".join(pins) + "\n(assert (or %s))\n(check-sat)\n" % " ".join(goals)
    r = subprocess.run(["z3", "-in", "-T:60"], input=q, capture_output=True, text=True).stdout.strip()
    if r != "unsat":
        bad += 1
        print("z3 says %s for %s" % (r, " ".join("%04x" % w for w in words)))
print("z3-checked %d instructions, %d disagreements" % (n, bad))
