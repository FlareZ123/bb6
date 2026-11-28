import EqualHighMod384
import Mod2688Source
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2F321EqualHighMod2688

open BB6.Agent31F321Density
open BB6.Agent2F321Diagonal
open BB6.Agent2F321Bulk
open BB6.Agent2F321EqualHigh
open BB6.Agent2F321EqualHighMod384
open BB6.Agent2F321Mod2688

private theorem pow2_mod7_768_mul (m : Nat) :
    2^(768*m) % 7 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hexp : 768*(m+1) = 768*m+768 := by omega
      rw [hexp, Nat.pow_add, Nat.mul_mod, ih]
      have h768 : 2^768 % 7 = 1 := by decide +kernel
      rw [h768]
      decide

private theorem pow2_mod7_492 : 2^492 % 7 = 1 := by decide +kernel
private theorem pow2_mod7_498 : 2^498 % 7 = 1 := by decide +kernel

/-- In the r=492 Equal-reset phase, the product source quotient forces
    the quotient lift k/768 to be divisible by seven. -/
theorem equalHigh_root_k492_lift
    {n k a A D : Nat}
    (hn : 0 < n)
    (hr : CounterReach 1 1 n a a)
    (hh : HighRun k (2*a+4) 1 A D)
    (ht : A = D + 1)
    (hk : k%768=492) :
    (k/768)%7=0 := by
  have hpred := equalHigh_root_predecessor_mod384 hn hr hh ht
  have ha384 : a%384=5 := by
    simpa [equalHighTargetResidue,hk] using hpred
  have hcoord := high_run_terminal_equation hh ht
  unfold X Y at hcoord
  have hsum : a+(k+10)/2=4*2^k := by omega
  let m := k/768
  have hkdecomp : k=492+768*m := by
    dsimp [m]
    have h := Nat.mod_add_div k 768
    rw [hk] at h
    omega
  have hhalf : (k+10)/2=251+384*m := by
    dsimp [m]
    omega
  have hpowm : 2^(768*m)%7=1 := pow2_mod7_768_mul m
  have hpow : 2^k%7=1 := by
    simpa [hkdecomp,Nat.pow_add,Nat.mul_mod,pow2_mod7_492,hpowm]
  have hsumMod : (a+(251+384*m))%7=4 := by
    calc
      _ = (a+(k+10)/2)%7 := by rw [hhalf]
      _ = (4*2^k)%7 := by rw [hsum]
      _ = 4 := by simp [Nat.mul_mod,hpow]
  have ha7 : a%7=(5+m%7)%7 := by omega
  rcases source_reached_live_or_seed hr with hseed | hhit
  · have hx := counterReach_X_growth hr
    unfold X at hx
    omega
  · have hdiag : hit2688 a a=true := hhit
    have hmod7 := diagonal_five_mod7 hdiag ha384
    omega

/-- In the r=498 Equal-reset phase, the product source quotient forces
    the quotient lift k/768 to be divisible by seven. -/
theorem equalHigh_root_k498_lift
    {n k a A D : Nat}
    (hn : 0 < n)
    (hr : CounterReach 1 1 n a a)
    (hh : HighRun k (2*a+4) 1 A D)
    (ht : A = D + 1)
    (hk : k%768=498) :
    (k/768)%7=0 := by
  have hpred := equalHigh_root_predecessor_mod384 hn hr hh ht
  have ha384 : a%384=2 := by
    simpa [equalHighTargetResidue,hk] using hpred
  have hcoord := high_run_terminal_equation hh ht
  unfold X Y at hcoord
  have hsum : a+(k+10)/2=4*2^k := by omega
  let m := k/768
  have hkdecomp : k=498+768*m := by
    dsimp [m]
    have h := Nat.mod_add_div k 768
    rw [hk] at h
    omega
  have hhalf : (k+10)/2=254+384*m := by
    dsimp [m]
    omega
  have hpowm : 2^(768*m)%7=1 := pow2_mod7_768_mul m
  have hpow : 2^k%7=1 := by
    simpa [hkdecomp,Nat.pow_add,Nat.mul_mod,pow2_mod7_498,hpowm]
  have hsumMod : (a+(254+384*m))%7=4 := by
    calc
      _ = (a+(k+10)/2)%7 := by rw [hhalf]
      _ = (4*2^k)%7 := by rw [hsum]
      _ = 4 := by simp [Nat.mul_mod,hpow]
  have ha7 : a%7=(2+m%7)%7 := by omega
  rcases source_reached_live_or_seed hr with hseed | hhit
  · have hx := counterReach_X_growth hr
    unfold X at hx
    omega
  · have hdiag : hit2688 a a=true := hhit
    have hmod7 := diagonal_two_mod7 hdiag ha384
    omega

/-- The two exceptional modulo-768 classes have only their base lift
    modulo 5376; the six other lifts of each are source-unreachable. -/
theorem equalHigh_root_k_no_high_lifts
    {n k a A D : Nat}
    (hn : 0 < n)
    (hr : CounterReach 1 1 n a a)
    (hh : HighRun k (2*a+4) 1 A D)
    (ht : A = D + 1) :
    (k%768=492 → k%5376=492) ∧
    (k%768=498 → k%5376=498) := by
  constructor
  · intro hk
    have hm := equalHigh_root_k492_lift hn hr hh ht hk
    have hdecomp : k=492+768*(k/768) := by
      have h := Nat.mod_add_div k 768
      rw [hk] at h
      omega
    omega
  · intro hk
    have hm := equalHigh_root_k498_lift hn hr hh ht hk
    have hdecomp : k=498+768*(k/768) := by
      have h := Nat.mod_add_div k 768
      rw [hk] at h
      omega
    omega

#print axioms equalHigh_root_k492_lift
#print axioms equalHigh_root_k498_lift
#print axioms equalHigh_root_k_no_high_lifts

end BB6.Agent2F321EqualHighMod2688
