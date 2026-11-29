import EvenParentFatalSource
import OddStreakBudget

namespace CascadeFastReturn
open CascadeBitSweep
open Agent7EvenParentFatal

def oddExitValuation (h : Nat) : Nat :=
  (stripTwos (4*2^(firstFailIndex h)+(h+firstFailIndex h)/2+3)).1

/-- The exact affine odd level-exit equation, with the same-level depth
and source valuation both retained. -/
theorem odd_level_exit_scaled_eq (entry h u m : Nat)
    (hp : SameLevelPath (firstFailIndex entry) entry h m)
    (ho : bitOutcome h=some u)
    (hodd : (h+firstFailIndex h)%2=1) :
    let k := firstFailIndex entry
    let t := oddExitValuation h
    2^(m+t+2)*(2*u+5) =
      3^(t+1)*((2*entry+5)+(2^(m+1)-1)*(2^(k+4)+(2*k+5))) := by
  let k := firstFailIndex entry
  have hk : firstFailIndex h=k := same_level_path_last k entry h m hp
  let P := 4*2^k+(h+k)/2+3
  let t := (stripTwos P).1
  let d := (stripTwos P).2
  have ht : oddExitValuation h=t := by simp [oddExitValuation,hk,P,t]
  change 2^(m+oddExitValuation h+2)*(2*u+5) =
    3^(oddExitValuation h+1)*((2*entry+5)+(2^(m+1)-1)*(2^(k+4)+(2*k+5)))
  rw [ht]
  let D := deficitAt k h
  let D0 := deficitAt k entry
  have hfac : D0=2^m*D := same_level_path_exact_deficit k entry h m hp
  have hbound := (firstFailIndex_spec h).2
  rw [hk] at hbound hodd
  have hb0 := (firstFailIndex_spec entry).2
  change entry+k+5<8*2^k at hb0
  have hDeq : D+h=8*2^k+k := by dsimp [D,deficitAt]; omega
  have hD0eq : D0+entry=8*2^k+k := by dsimp [D0,deficitAt]; omega
  have hp4 : 2^(k+4)=16*2^k := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  let A := 2^(k+4)+(2*k+5)
  have hA : 2*P+D=A := by dsimp [P,A]; rw [hp4]; omega
  have hA0 : 2*D0+(2*entry+5)=A := by dsimp [A]; rw [hp4]; omega
  have hPpos : 0<P := by dsimp [P]; omega
  have hPfac : P=2^t*d := (stripTwos_spec P hPpos).1
  have hdodd : d%2=1 := (stripTwos_spec P hPpos).2
  have hP7 : 7≤2^t*d := by
    rw [←hPfac]
    dsimp [P]
    have hp1 : 1≤2^k := Nat.one_le_pow k 2 (by decide)
    omega
  have hnot : h+k+4≠4*2^k := by
    intro hf
    have hn : bitOutcome h=none := by simp [bitOutcome,hk,hf]
    rw [hn] at ho
    cases ho
  have hpar : (h+k)%2≠0 := by omega
  have hu : u=(3^(t+1)*d-5)/2 := by
    simp [bitOutcome,hk,hnot,hpar,P,t,d] at ho
    exact ho.symm
  have hxeq : 2*u+5=3^(t+1)*d := by
    rw [hu]
    exact CascadeResetInverse.odd_output_equation t d hdodd hP7
  have hm1 : 2^(m+1)=2*2^m := by rw [Nat.pow_succ]; omega
  have hm2 : 2^(m+2)=2*2^(m+1) := by
    rw [show m+2=m+1+1 by omega,Nat.pow_succ]; omega
  have hDscale : 2^(m+1)*D=2*D0 := by rw [hm1,Nat.mul_assoc,hfac]
  let q := 2^(m+1)-1
  have hq : q+1=2^(m+1) := by
    have hpos : 0<2^(m+1) := Nat.pow_pos (by decide)
    dsimp [q]
    omega
  have hmul := congrArg (fun z => 2^(m+1)*z) hA
  simp only [Nat.mul_add] at hmul
  have hPscale : 2^(m+1)*(2*P)=2^(m+2)*P := by rw [hm2]; ac_rfl
  rw [hPscale,hDscale,←hq,Nat.add_mul,Nat.one_mul] at hmul
  have hEq : 2^(m+2)*P=(2*entry+5)+q*A := by omega
  have hpow : 2^(m+t+2)=2^(m+2)*2^t := by
    rw [←Nat.pow_add,show m+2+t=m+t+2 by omega]
  have hL : 2^(m+t+2)*d=2^(m+2)*P := by rw [hpow,Nat.mul_assoc,←hPfac]
  change 2^(m+t+2)*(2*u+5)=3^(t+1)*((2*entry+5)+q*A)
  rw [hxeq,←hEq,←hL]
  ac_rfl

/-- Genuine consecutive odd level exits, including arbitrary original
same-level reset blocks. H and W are exact path weights. -/
inductive SourceOddStreak : Nat → Nat → Nat → Nat → Prop where
  | nil (h : Nat) : SourceOddStreak h h 0 1
  | snoc {start entry h u m H W : Nat}
      (prev : SourceOddStreak start entry H W)
      (path : SameLevelPath (firstFailIndex entry) entry h m)
      (ho : bitOutcome h=some u)
      (hodd : (h+firstFailIndex h)%2=1) :
      SourceOddStreak start u (H+(m+oddExitValuation h+2))
        (W*(2^(m+2)*3^(oddExitValuation h)))

theorem source_odd_streak_level_mono {start endH H W : Nat}
    (hs : SourceOddStreak start endH H W) :
    firstFailIndex start≤firstFailIndex endH := by
  induction hs with
  | nil h => exact Nat.le_refl _
  | @snoc start entry h u m H W prev path ho hodd ih =>
    have hk := same_level_path_last (firstFailIndex entry) entry h m path
    have hu := bitOutcome_odd_address_increases h u ho hodd
    omega

theorem source_odd_streak_budget_chain {start endH H W a L : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a≤firstFailIndex start+4) (hL : firstFailIndex endH≤L) :
    OddBudgetChain a (2*L+5) (2*start+5) (2*endH+5) H W := by
  induction hs with
  | nil h => exact OddBudgetChain.nil _
  | @snoc start entry h u m H W prev path ho hodd ih =>
    have hk := same_level_path_last (firstFailIndex entry) entry h m path
    have hraise := bitOutcome_odd_address_increases h u ho hodd
    have hm := source_odd_streak_level_mono prev
    exact OddBudgetChain.snoc (ih (by omega)) (by omega) (by omega)
      (odd_level_exit_scaled_eq entry h u m path ho hodd)

/-- The exact initial even-entry decomposition and arbitrary-length odd
streak jointly force a minimum mixed precision cost before direct fatality. -/
theorem source_odd_streak_fatal_budget (j a entry h u m endH H W : Nat)
    (hj : 32≤j+1)
    (ha : firstFailIndex a=j) (hae : bitOutcome a=some entry)
    (heven : (a+j)%2=0) (hentry : firstFailIndex entry=j+1)
    (hpath : SameLevelPath (j+1) entry h m)
    (ho : bitOutcome h=some u) (hodd : (h+(j+1))%2=1)
    (hs : SourceOddStreak u endH H W) (hf : fatalAt endH) :
    let L := firstFailIndex endH
    let U := max (3*(j+3)^2) (6*(2*L+5))
    2^(j+1)≤(j+3)^2*(W*((U+(2*L+5))*(2*L+6))) := by
  obtain ⟨delta,D,P,t,d,hlo,hhi,hD,hDodd,hP,hfactor,hupper,hraise,hx⟩ :=
    even_parent_odd_source_data j a entry h u m ha hae heven hentry hpath ho hodd
  obtain ⟨prec,b,C,hprec,hbp,hb3,hbU,hQ,ht,hQlower,hx'⟩ :=
    even_parent_decomposition_with_budget (j+1) delta m D P t d hj
      (by omega) hhi hD hDodd hP hfactor
  let L := firstFailIndex endH
  let U := max (3*(j+3)^2) (6*(2*L+5))
  have hm := source_odd_streak_level_mono hs
  have chain := source_odd_streak_budget_chain (a:=prec) (L:=L) hs (by omega) (Nat.le_refl _)
  have h0 : 2*u+5=2^prec*C+b := hx.trans hx'
  have hbU' : b≤U := by
    change b≤max (3*(j+3)^2) (6*(2*L+5))
    exact Nat.le_trans (by simpa [show j+1+2=j+3 by omega] using hbU)
      (Nat.le_max_left _ _)
  have hvU : 6*(2*L+5)≤U := Nat.le_max_right _ _
  have hp3 : 2^(L+3)=8*2^L := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hfEq : (2*endH+5)+2*L+3=2^(L+3) := by
    change endH+L+4=4*2^L at hf
    rw [hp3]
    omega
  have hbound := odd_budget_no_direct chain C b U h0 hbp hb3 hbU' hvU
    (by omega) hfEq
  have hmul := Nat.mul_le_mul_left ((j+3)^2) hbound
  rw [show j+1+2=j+3 by omega] at hQlower
  exact Nat.le_trans hQlower hmul

#print axioms odd_level_exit_scaled_eq
#print axioms source_odd_streak_level_mono
#print axioms source_odd_streak_budget_chain
#print axioms source_odd_streak_fatal_budget
end CascadeFastReturn
