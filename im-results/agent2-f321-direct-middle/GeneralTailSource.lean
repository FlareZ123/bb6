import AlternatingInverse
import GeneralTailArithmetic
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

private theorem weighted_inverse {D u U a C p r b k : Nat}
    (he : D*u+b=U+a*(C*p+6*r))
    (htarget : 7*U+42*k+44=16*p) :
    7*(D*u)+(42*k+44+7*b)=(16+7*C*a)*p+42*r*a := by
  have hh := congrArg (fun x : Nat => 7*x) he
  simp only [Nat.mul_add] at hh
  rw [show 7*(a*(C*p))=7*C*a*p by ac_rfl,
    show 7*(a*(6*r))=42*r*a by
      calc
        7*(a*(6*r))=7*6*r*a := by ac_rfl
        _=42*r*a := rfl] at hh
  rw [Nat.add_mul]
  omega

/-- Exact source-to-arithmetic seam. All six source blocks and guards
are retained through SourceHFHM; the initial target is unchanged. -/
theorem source_tail_congruence {k A c T e h r b j : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) (hj : k+1≤2^j) :
    ∃ C, (C=4∨C=5∨C=8) ∧ b≤24*k+21 ∧ 2*r≤24*k+23 ∧
      ((16+7*C*(2^b-1))*2^(24*k+21)+42*r*(2^b-1))%
        (2^(b+2*r)-(2^b-1))=(42*k+44+7*b)%(2^(b+2*r)-(2^b-1)) := by
  obtain ⟨u,z,U,hu,hz,hU,hT,he,huEq,hzEq,hAEq⟩ :=
    u_unique (hfh_source_iff.mpr hs)
  obtain ⟨a0,d0,a1,d1,a,d,hH,hF,hB,hl,hh',hT',hp⟩ := hs.2.2.2.2.2
  obtain ⟨hbm,hrm,hshape,_⟩ :=
    source_alternating_budget ht hs.1 hs.2.2.1 hs.2.2.2.1
      hH hF hB hT' hl hh' hj
  obtain ⟨C,hC,hW⟩ : ∃ C, (C=4∨C=5∨C=8) ∧ 2^h*(c+3)=C*P k := by
    rcases hshape with ⟨rfl,hh|hh⟩ | ⟨rfl,hh⟩
    · exact ⟨4,Or.inl rfl,by rw [hh]; unfold P; omega⟩
    · exact ⟨8,Or.inr (Or.inr rfl),by rw [hh,Nat.pow_succ]; unfold P; omega⟩
    · exact ⟨5,Or.inr (Or.inl rfl),by rw [hh]; unfold P; omega⟩
  let a := 2^b-1
  let D := denom r b
  let L := 42*k+44+7*b
  have hD : D=2^(b+2*r)-a := by
    unfold D denom a
    rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^2=4 by decide]
    have hR : 1≤4^r := Nat.pow_pos (by decide)
    have hB : 1≤2^b := Nat.two_pow_pos b
    have hh := congrArg (fun x : Nat => 2^b*x) (Nat.sub_add_cancel hR)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  have htarget : 7*U+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  unfold numerator at he
  rw [hW] at he
  change D*u+b=U+a*(C*P k+6*r) at he
  have heq : 7*(D*u)+L=(16+7*C*a)*P k+42*r*a :=
    weighted_inverse he htarget
  have hzero : (7*(D*u))%D=0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨7*u,by rw [←Nat.mul_assoc,Nat.mul_comm 7 D,Nat.mul_assoc]⟩
  have hm := congrArg (fun x : Nat => x%D) heq
  rw [Nat.add_mod (7*(D*u)),hzero,Nat.zero_add,Nat.mod_mod] at hm
  refine ⟨C,hC,by simpa [M] using hbm,by simpa [M] using hrm,?_⟩
  change ((16+7*C*a)*P k+42*r*a)%(2^(b+2*r)-a)=L%(2^(b+2*r)-a)
  rw [←hD]
  exact hm.symm

/-- Any authentic source feeder obeys the divisibility-or-quadratic
dichotomy. This is a restriction on exact guarded paths, not a census. -/
theorem source_tail_quadratic {k A c T e h r b j : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) (hj : k+1≤2^j) :
    let q := b+2*r
    let m := 24*k+21
    (2^b-1 ∣ 42*k+44+7*b) ∨
      q*q<2*b*m+(3*b+15)*q ∨ q*q<b*m+(2*b+j+18)*q := by
  obtain ⟨C,hC,hbM,hrM,hm⟩ := source_tail_congruence ht hs hj
  have hc : C≤8 := by rcases hC with rfl|rfl|rfl <;> decide
  exact general_tail_quadratic hs.2.2.2.1 hs.2.2.1 hbM hrM hc hj hm

/-- For two trailing High moves the exceptional divisibility branch
is impossible, uniformly over k. Thus Far length is O(sqrt(k)+log k)
for all source feeders of this shape. -/
theorem source_two_tail_quadratic {k A c T e h r j : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r 2) (hj : k+1≤2^j) :
    let q := 2+2*r
    let m := 24*k+21
    q*q<4*m+21*q ∨ q*q<2*m+(j+22)*q := by
  rcases source_tail_quadratic ht hs hj with hd|h1|h2
  · have hd' : 3∣42*k+44+14 := hd
    omega
  · exact Or.inl (by simpa using h1)
  · exact Or.inr (by simpa [show 2*2+j+18=j+22 by omega] using h2)

#print axioms source_tail_congruence
#print axioms source_tail_quadratic
#print axioms source_two_tail_quadratic
end BB6.Agent2F321AlternatingBudget
