#!/usr/bin/env python3
"""Emit a finite Lean certificate from run_certificate_search.py JSON.

A generated theorem is accepted only if every finite obligation passes
kernel `decide`. No SAT result or external checker is trusted.
"""
import argparse
import json
from pathlib import Path


def emit(data):
    M, T = data["M"], data["T"]
    k = len(T)
    A, B, R = data["acc"], data["bad"], data["rel"]
    if not (isinstance(M, int) and M >= 3 and k > 0):
        raise ValueError("invalid alphabet or state count")
    if any(len(row) != M+1 or any(not 0 <= t < k for t in row) for row in T):
        raise ValueError("invalid transition table")
    if any(not 0 <= q < k for q in A+B):
        raise ValueError("invalid accepted/bad state")
    if any(not (0 <= q < k and 0 <= f <= M and 0 <= t < k) for q,f,t in R):
        raise ValueError("invalid relation")
    rows = ", ".join("[" + ", ".join(map(str,row)) + "]" for row in T)
    def array(xs):
        return "[" + ", ".join(map(str,xs)) + "]"
    # Use a dense Boolean table with kernel-reducible List lookup.
    rel = set(map(tuple,R))
    bits = ", ".join(
        "true" if (q,f,t) in rel else "false"
        for q in range(k) for f in range(M+1) for t in range(k))
    return f"""import F224RunBridge
import F224RunCheck
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent40F224Runs.Concrete

def T : List (List Nat) := [{rows}]
def A : List Nat := {array(A)}
def B : List Nat := {array(B)}
def R : List Bool := [{bits}]

def d : DFA {k} where
  start := 0
  next q a := ⟨((T.getD q.val []).getD a 0) % {k}, Nat.mod_lt _ (by decide)⟩
  final q := A.contains q.val

def c : Certificate {k} where
  rel q f t := f ≤ {M} && R.getD ((q.val * {M+1} + f) * {k} + t.val) false
  bad q := B.contains q.val

theorem valid : Valid d c {M} := by
  constructor <;> decide

theorem never (m : BB6Coverage.Machine)
    (hm : BB6Coverage.compatible BB6.Agent46Raw131F224.table m) :
    BB6Coverage.NeverHalts m :=
  never_of_run_certificate valid m hm

#print axioms valid
#print axioms never

end BB6.Agent40F224Runs.Concrete
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    a.output.write_text(emit(json.loads(a.input.read_text())))


if __name__ == "__main__":
    main()
