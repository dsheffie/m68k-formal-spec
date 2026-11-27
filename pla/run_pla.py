#!/usr/bin/env python3
"""Prove each instruction of a set (extract.py's JSON) with prove_pla, in
parallel; results appended to OUT.jsonl (resumable: done instructions are
skipped).

  run_pla.py IN.json OUT.jsonl [-j N] [--timeout S] [--flags=-L]
"""
import argparse, json, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed

HERE = os.path.dirname(os.path.abspath(__file__))


def one(words, timeout, flags):
    hexw = ["%04x" % w for w in words]
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as f:
        path = f.name
    try:
        r = subprocess.run([sys.executable, os.path.join(HERE, "liftsmt.py")] + hexw, capture_output=True, text=True)
        if r.returncode != 0:
            last = (r.stderr.strip().splitlines() or ["?"])[-1]
            return {"w": hexw, "r": "LIFTERR", "why": last[:200]}
        open(path, "w").write(r.stdout)
        try:
            p = subprocess.run([os.path.join(HERE, "prove_pla")] + flags + [path] + hexw, capture_output=True, text=True,
                               timeout=timeout, env=dict(os.environ, PROVE_TIMEOUT_MS="30000"))
        except subprocess.TimeoutExpired:
            return {"w": hexw, "r": "TIMEOUT", "why": "wall %ds" % timeout}
        line = (p.stdout.strip().splitlines() or ["CRASH " + (p.stderr.strip().splitlines() or ["?"])[-1][:200]])[-1]
        tag, _, why = line.partition(" ")
        return {"w": hexw, "r": tag, "why": why}
    finally:
        os.unlink(path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("inp")
    ap.add_argument("out")
    ap.add_argument("-j", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--flags", default="", help="prove_pla flags: -L, -Lfold or -Lmis")
    a = ap.parse_args()
    insns = json.load(open(a.inp))["insns"]
    done = set()
    if os.path.exists(a.out):
        for l in open(a.out):
            done.add(tuple(json.loads(l)["w"]))
    todo, seen = [], set(done)
    for w in insns:  # the generators can repeat an instruction; prove it once
        k = tuple("%04x" % x for x in w)
        if k not in seen:
            seen.add(k)
            todo.append(w)
    print("%d to prove (%d done)" % (len(todo), len(done)), flush=True)
    with open(a.out, "a") as out, ThreadPoolExecutor(a.j) as ex:
        futs = [ex.submit(one, w, a.timeout, a.flags.split()) for w in todo]
        for k, f in enumerate(as_completed(futs)):
            out.write(json.dumps(f.result()) + "\n")
            out.flush()
            if (k + 1) % 200 == 0:
                print("%d / %d" % (k + 1, len(todo)), flush=True)


main()
