import CapDyadicPacket
import CapPositiveGate
namespace CapDyadic
open CapSieve

theorem ordinary_source {k q e r : Nat} (h : Ordinary k q e r) :
    bandMacro k q=some (k+1,r) := by
  have hP : 2*P k=10*2^k := by unfold P; rw [←Nat.mul_assoc]
  have hc : positiveCount k q=e := by unfold positiveCount; rw [hP]; exact ordinary_count h
  have hn : positiveNext k q=r := by
    unfold positiveNext positiveProduct
    rw [hc,hP]
    have he := h.2.2.2.2.1
    omega
  have hpass := positive_gate_pass h.1 (by rw [hP]; exact h.2.1) (by rw [hn]; exact h.2.2.2.2.2)
  rw [hn] at hpass
  exact hpass

/-- The packet skips no terminal: every band-limit query agrees with the
    exact query at its endpoint, even if the limit lies inside the packet. -/
theorem run_halt {k q r limit : Nat} {p : Packet} (h : Run k q p r) :
    bandHaltBy limit k q=bandHaltBy limit (k+p.n) r := by
  induction h with
  | empty => simp [Packet.empty]
  | single h =>
    change bandHaltBy limit _ _=bandHaltBy limit (_+1) _
    rw [bandHaltBy]
    split
    next hlarge =>
      symm
      rw [bandHaltBy,if_pos (by omega)]
    next => rw [ordinary_source h]; simp
  | @join k q r z a b ha hb ia ib =>
    rw [ia,ib]
    simp [Packet.join,Nat.add_assoc]

/-- A successful certificate can reduce the exact source halting query to
    its computed endpoint, without an untrusted exact state trajectory. -/
theorem check_halt {k q limit : Nat} {i : Interval} {c : Cert} {p : Packet}
    (hp : Pos k q) (hi : i.Has q) (hs : i.shift≤k) (hc : c.check k i=some p) :
    bandHaltBy limit k q=bandHaltBy limit (k+p.n) (p.m*q+3*p.d-10*2^k*p.c) := by
  obtain ⟨r,hr⟩ := Cert.check_sound hp hi hs hc
  have he := run_rel hr
  unfold Packet.Rel at he
  have he' : p.m*q+3*p.d-10*2^k*p.c=r := by omega
  rw [he']
  exact run_halt hr

theorem check_prefix {k q limit : Nat} {i : Interval} {c : Cert} {p : Packet}
    (hp : Pos k q) (hi : i.Has q) (hs : i.shift≤k) (hc : c.check k i=some p)
    (hl : limit<k+p.n) : bandHaltBy limit k q=false := by
  rw [check_halt hp hi hs hc,bandHaltBy,if_pos (by omega)]

#print axioms ordinary_source
#print axioms run_halt
#print axioms check_halt
#print axioms check_prefix
end CapDyadic
