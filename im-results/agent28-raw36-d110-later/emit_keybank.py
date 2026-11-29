"""Emit the exact numeric roster and its Lean proof from far_literals.py output."""
import json
from pathlib import Path

W = Path(__file__).resolve().parent
rows = json.loads((W / "c12allkeys.json").read_text())

def code(table):
    assert len(table) == 36
    a = 0
    for i in range(12):
        m = table[3*i:3*i+3]
        d = 0 if m == "---" else 2 + 12*int(m[0]) + 6*(m[1] == "R") + ord(m[2])-65
        a += d * 32**i
    return a

cs = [code(k) for k, _, _ in rows]
assert len(set(cs)) == len(cs) == 362
head = """import A28D110C12LiteralBank
import A28DigitTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A28D110C12KeyBank
open BB6Coverage BB6.Agent28Packed A28D110C12LiteralBank

theorem encode_inj {p q : PartialMachine} (h : encodeN p = encodeN q) : p = q := by
  rw [← decode_encodeN p, ← decode_encodeN q, h]

def keys : List Nat := bank.map (fun w => encodeN w.val)

theorem key_sound (c : Nat) (hc : c ∈ keys) (m : Machine) (hm : compatible (decodeN c) m) : NeverHalts m := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
  rw [decode_encodeN] at hm
  exact w.property m hm

theorem key_exact (p : PartialMachine) (hp : encodeN p ∈ keys) (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply key_sound (encodeN p) hp m
  simpa only [decode_encodeN] using hm

theorem keys_count : keys.length = 362 := by rw [keys,List.length_map,count]

-- The numerical key roster is independent of proof source or table functions.
"""
tail = """theorem exact_roster : keys = expected := by rfl
theorem distinct : expected.Nodup := by decide +kernel
theorem distinct_keys : keys.Nodup := exact_roster.symm ▸ distinct
#print axioms key_sound
#print axioms exact_roster
#print axioms distinct_keys
end A28D110C12KeyBank
"""
(W / "generated/A28D110C12KeyBank.lean").write_text(head + "def expected : List Nat := [" + ",".join(map(str,cs)) + "]\n" + tail)
