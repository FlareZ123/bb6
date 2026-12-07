import RootTailWindows
import ExactTwo

set_option maxHeartbeats 1000000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent31F321Density

/-- A nontrivial even diagonal is necessarily reached by a Far step.
Its shifted first coordinate is an odd number times a positive power
of four, not merely a multiple of four. -/
theorem root_even_diagonal_four {a d : Nat} (hr : Root a d)
    (he : a=d) (ha : a%2=0) (hl : 1<a) :
    ∃ n v, 1≤n ∧ v%2=1 ∧ a+2=4^n*v := by
  cases hr with
  | seed => omega
  | @step x y A D hroot hm =>
    cases hm with
    | high => omega
    | equal => omega
    | middleEven => omega
    | middleOdd => omega
    | far h1 h2 =>
      obtain ⟨r,b,f,p,q,_,_,_,_,_,hodd,_,hU⟩ :=
        below_even_far_tail hroot (by omega) (by omega)
      refine ⟨r+1,b+2,by omega,hodd,?_⟩
      rw [Nat.pow_succ]
      have h := congrArg (4*·) hU
      rw [show 4*(4^r*(b+2))=4^r*4*(b+2) by ac_rfl] at h
      omega

/-- Equal-only phase-one anchors have an odd exact valuation after
subtracting two. This follows from the entire forced predecessor
Far run and applies to all genuine small anchors. -/
theorem root_equal_valuation {A : Nat} (hr : ShiftRoot A 1)
    (hl : 8<A) (h4 : A%4=2) :
    ∃ n, 3≤n ∧ n%2=1 ∧ ExactTwo n (A-2) := by
  have hA := hr.1
  obtain ⟨a,ha,he⟩ := root_one_two_mod4_equal hr.2 rfl (by omega)
  obtain ⟨n,v,hn,hv,hav⟩ := root_even_diagonal_four ha rfl (by omega) (by omega)
  refine ⟨2*n+1,by omega,by omega,exactTwo_twice_four hv ?_⟩
  rw [Nat.mul_assoc,←hav]
  omega

/-- Every phase-two anchor has a positive even exact valuation. -/
theorem root_two_valuation {A : Nat} (hr : ShiftRoot A 2) :
    ∃ n, 2≤n ∧ n%2=0 ∧ ExactTwo n A := by
  have hA := hr.1
  obtain ⟨r,b,f,x,y,u,v,_,_,_,_,_,hodd,_,_,he⟩ := root_two_far_tail hr.2 rfl
  refine ⟨2*(r+1),by omega,by omega,exactTwo_four hodd ?_⟩
  omega

/-- Full-width odd-denominator virtual window: the phase-two low
residue has an even valuation whenever the window sees a nonzero bit. -/
theorem phase_two_full_valuation {k A T e h r b p L s : Nat}
    (ht : Target k T) (hs : SourceHFHM A 2 T e h r b)
    (hr : ShiftRoot A 2) (hp : p≤M k)
    (hl : (denom r b*L+42*r*2^b)%2^p=congrLow k 2 h r b%2^p)
    (hv : ExactTwo s L) (hsp : s<p) :
    2≤s ∧ s%2=0 := by
  obtain ⟨q,hq⟩ := anchor_residue ht hs hp hl
  obtain ⟨n,hn,hn2,hAn⟩ := root_two_valuation hr
  have he := exactTwo_cancel_odd (w:=7) (by decide) hAn hv hsp ⟨q,hq⟩
  omega

/-- In phase one, when the low residue forces an Equal parent, the
shifted low residue L+14 has an odd valuation, at least three. -/
theorem phase_one_equal_full_valuation {k A T e h r b p L s : Nat}
    (ht : Target k T) (hs : SourceHFHM A 1 T e h r b)
    (hr : ShiftRoot A 1) (hp : p≤M k) (hp2 : 2≤p)
    (hl : (denom r b*L+42*r*2^b)%2^p=congrLow k 1 h r b%2^p)
    (hL4 : L%4=2) (hv : ExactTwo s (L+14)) (hsp : s<p) :
    3≤s ∧ s%2=1 := by
  obtain ⟨q,hq⟩ := anchor_residue ht hs hp hl
  have hdiv : 2^p∣7*A+L := ⟨q,hq⟩
  have h4 : 4∣7*A+L := Nat.dvd_trans (Nat.pow_dvd_pow 2 hp2) hdiv
  have hm4 := Nat.mod_eq_zero_of_dvd h4
  have hA4 : A%4=2 := by omega
  obtain ⟨_,hfloor,_⟩ := anchor_low ht hs
  have hm : 4≤M k := by unfold M; omega
  have hlarge : 8<A := by
    have hh : 16≤2^M k := Nat.pow_le_pow_right (by decide : 0<2) hm
    omega
  obtain ⟨n,hn,hn2,hAn⟩ := root_equal_valuation hr hlarge hA4
  have hdiv' : 2^p∣7*(A-2)+(L+14) := by
    have he : 7*(A-2)+(L+14)=7*A+L := by omega
    rwa [he]
  have he := exactTwo_cancel_odd (w:=7) (by decide) hAn hv hsp hdiv'
  omega

theorem power_mod49 (k : Nat) : P k%49=(1+7*k)%49 := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold P M at *
    rw [show 24*(k+1)+21=24*k+21+24 by omega,Nat.pow_add,Nat.mul_mod,ih]
    rw [show (2^24:Nat)%49=8 by decide]
    omega

private theorem combine_mod28 {k : Nat} (h4 : k%4=3) (h7 : k%7=3) : k%28=3 := by omega

/-- The single-Far single-High case is on one residue class modulo 28,
with an exact affine-exponential expression for its incoming anchor. -/
theorem one_tail_exact_anchor {k A c T e h r : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r 1)
    (hr : ShiftRoot A c) :
    c=1 ∧ h=M k ∧ r=1 ∧ k%28=3 ∧ 49*A+1218*k+1234=240*P k := by
  obtain ⟨hc,hh,hr1,hk4⟩ := one_tail_single_far ht hs hr
  obtain ⟨_,_,_,_,_,u,z,U,_,_,_,hT,hpre,hfar,hsum,_,_,_⟩ := hfh_source_iff.mpr hs
  simp only [hc,hh,hr1] at hpre hfar hsum
  change A+1+3+M k=u+P k*(1+3) at hpre
  change P k*(1+3)+6*1+u=4^1*u+z at hfar
  change U+2^1*z=4^1*u+z+1 at hsum
  have htarg : 7*U+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  have hu : 49*u+42*k+9=44*P k := by omega
  have hmod := congrArg (·%49) hu
  rw [Nat.mul_mod,power_mod49] at hmod
  have hk7 : k%7=3 := by omega
  refine ⟨hc,hh,hr1,combine_mod28 hk4 hk7,?_⟩
  unfold M at hpre
  omega

#print axioms root_even_diagonal_four
#print axioms root_equal_valuation
#print axioms root_two_valuation
#print axioms phase_two_full_valuation
#print axioms phase_one_equal_full_valuation
#print axioms one_tail_exact_anchor
end BB6.Agent2F321AlternatingBudget
