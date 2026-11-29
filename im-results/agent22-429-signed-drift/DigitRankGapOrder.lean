import DigitComplexity
import RankGapOrder

namespace Signed429Digit

/-- Matching typed factors with low modular order of the rank gap
cannot persist. Cancellation by the terminal height gap is permitted. -/
theorem shared_factor_terminal_order_bound {u r v q : Nat → Nat} {d : Nat → Digit}
    {N P t s a : Nat} (h : FinitePath u r d N) (h' : FinitePath v q d N)
    (hgap : r 0<q 0) (hP : ∀ i, i≤N → r i≤P ∧ q i≤P)
    (hpow : 2*P<4^t) (ha : 0<a)
    (hd : (q 0-r 0) ∣ 4^s*(4^a-1)*(((v N:Int)-(u N:Int)).toNat)) :
    N<s+2*t+4*a := by
  apply Classical.byContradiction
  intro hlong
  let M := N-t-s
  let L := q 0-r 0
  let z := fun i => ((v i:Int)-(u i:Int)).toNat
  have hM : t+M+s=N := by dsimp [M]; omega
  have hc := shared_factor_cone h h' hgap (hP 0 (by omega)) (by omega : P<4^t)
  change (∀ i, t≤i → i≤N → 3*z i≤L) ∧
    (∀ i, t≤i → i<N → 4*z (i+1)=z i+L*mark (d i)) at hc
  have hp := RankGapOrder.period_of_terminal (b:=4) (L:=L) (t:=t) (N:=N)
    (s:=s) (a:=a) (by decide) (by dsimp [L]; omega) z (fun i => mark (d i)) hc.1 hc.2 hd
  have hper (i : Nat) (hi : i+a<M) : mark (d (t+(i+a)))=mark (d (t+i)) := by
    have he := (hp.2 (t+i) (by omega) (by omega)).symm
    rwa [show t+i+a=t+(i+a) by omega] at he
  have hsub := shift_finite h t M (by omega)
  have hb := finite_binary_period_bound hsub (fun i hi => (hP (t+i) (by omega)).1) hpow ha hper
  omega

theorem shared_factor_gap_order_bound {u r v q : Nat → Nat} {d : Nat → Digit}
    {N P t s a : Nat} (h : FinitePath u r d N) (h' : FinitePath v q d N)
    (hgap : r 0<q 0) (hP : ∀ i, i≤N → r i≤P ∧ q i≤P)
    (hpow : 2*P<4^t) (ha : 0<a) (hd : (q 0-r 0) ∣ 4^s*(4^a-1)) :
    N<s+2*t+4*a := by
  apply shared_factor_terminal_order_bound h h' hgap hP hpow ha
  exact Nat.dvd_trans hd (Nat.dvd_mul_right ..)

#print axioms shared_factor_terminal_order_bound
#print axioms shared_factor_gap_order_bound
end Signed429Digit
