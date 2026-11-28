#!/usr/bin/env python3
"""Regression tests for proof-gated FAR outcomes."""
import unittest
from far_outcome import build_receipt, generate_lean

CODE="1RB0LD_1RC1LF_0RD1LA_1LD1RE_1RD0LB_---0LA"
F344="1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF"
F368="1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD"
HIT=(
 "HIT 1 1RB0LD_1RC1LF_0RD1LA_1LD1RE_1RD0LB_---0LA 4 0 DFA "
 "0 1 2 3 2 2 0 3 MASK 4194432 256 2097160 7340096 2359808 16777728 "
 "2621568 3145728 1081344 23658624 2097152 19957760 8212 16385 32768 "
 "33131976 1083392 26561300 5767312 1048576 2097160 6291456 2097152 "
 "16777216 16777216 6815948 31457345 7373896 1024 7372872 3932872 "
 "2097152 6292480 7373896 6291456 23593088 16253128 33411020 33131983 "
 "33131983 2165760 33131976 33411035 6291456 6292480 6291456 6291456 "
 "6291456 6291456 16777216 Z 25688882"
)

class Tests(unittest.TestCase):
 def test_zero_hit_unsat_unknown(self):
  log=(f"SMT target line=1 code={CODE} encoding=compose\n"
       "trying dfa=8 reflected=0 timeout_ms=300000\nUNSAT dfa=8 reflected=0\n"
       "trying dfa=8 reflected=1 timeout_ms=300000\nUNKNOWN dfa=8 reflected=1 reason=timeout\nNO_SMT_CERTIFICATE\n")
  r=build_receipt(CODE,log,"",None)
  self.assertEqual((r["candidate_count"],r["checked_hit_count"]),(0,0))
  self.assertEqual(r["outcome"],"no_candidate_emitted")
  self.assertIn("undecided",r["machine_verdict"])
  self.assertEqual([x["status"] for x in r["orientation_results"]],["unsat","unknown"])
 def test_raw0_f344_artifact(self):
  log=(f"SMT target line=1 code={F344} encoding=compose\n"
       "trying dfa=8 reflected=0 timeout_ms=300000\nUNSAT dfa=8 reflected=0\n"
       "trying dfa=8 reflected=1 timeout_ms=300000\nUNKNOWN dfa=8 reflected=1 reason=timeout\nNO_SMT_CERTIFICATE\n")
  r=build_receipt(F344,log,"",None)
  self.assertEqual(r["target"],F344)
  self.assertEqual([x["status"] for x in r["orientation_results"]],["unsat","unknown"])
 def test_raw0_f368_artifact(self):
  log=(f"SMT target line=1 code={F368} encoding=compose\n"
       "trying dfa=8 reflected=0 timeout_ms=300000\nUNKNOWN dfa=8 reflected=0 reason=timeout\n"
       "trying dfa=8 reflected=1 timeout_ms=300000\nUNKNOWN dfa=8 reflected=1 reason=timeout\nNO_SMT_CERTIFICATE\n")
  r=build_receipt(F368,log,"",None)
  self.assertEqual(r["target"],F368)
  self.assertEqual([x["status"] for x in r["orientation_results"]],["unknown","unknown"])
 def test_implications_encoding_is_recorded(self):
  log=(f"SMT target line=1 code={F344} encoding=implications\\n"
       "trying dfa=8 reflected=0 timeout_ms=300000\\nUNSAT dfa=8 reflected=0\\n"
       "NO_SMT_CERTIFICATE\\n")
  r=build_receipt(F344,log,"",None)
  self.assertEqual(r["encoding"],"implications")
  self.assertEqual(r["orientation_results"][0]["dfa_size"],8)
 def test_actual_hit_needs_axiom_report(self):
  log=f"SMT target line=1 code={CODE} encoding=compose\ntrying dfa=4 reflected=0 timeout_ms=60000\n"
  proof="'hard_1_d4_r0_h1' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
  r=build_receipt(CODE,log,HIT+"\n",proof)
  self.assertEqual((r["candidate_count"],r["checked_hit_count"]),(1,1))
  self.assertTrue(r["candidates"][0]["proof_checked"])
  self.assertEqual(r["orientation_results"][0]["status"],"candidate_emitted")
 def test_duplicate_ids_are_unique(self):
  log=f"SMT target line=1 code={CODE} encoding=compose\n"
  proof="'hard_1_d4_r0_h1' depends on axioms: [propext]\n'hard_1_d4_r0_h2' depends on axioms: [propext]\n"
  r=build_receipt(CODE,log,HIT+"\n"+HIT+"\n",proof)
  self.assertEqual([x["theorem_name"] for x in r["candidates"]],["hard_1_d4_r0_h1","hard_1_d4_r0_h2"])
  src=generate_lean(HIT+"\n"+HIT+"\n")
  self.assertIn("theorem hard_1_d4_r0_h1 ",src)
  self.assertIn("theorem hard_1_d4_r0_h2 ",src)
 def test_unapproved_axiom_fails(self):
  log=f"SMT target line=1 code={CODE} encoding=compose\n"
  with self.assertRaisesRegex(ValueError,"unapproved axioms"):
   build_receipt(CODE,log,HIT+"\n","'hard_1_d4_r0_h1' depends on axioms: [propext, Foo.bar]\n")
 def test_incomplete_log_fails(self):
  with self.assertRaisesRegex(ValueError,"completion marker"):
   build_receipt(CODE,"trying dfa=8 reflected=0 timeout_ms=1\n","",None)

if __name__=="__main__": unittest.main()
