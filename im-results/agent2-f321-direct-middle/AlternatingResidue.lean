import AlternatingLow
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

def congrLow (k c h r b : Nat) : Nat :=
  7*denom r b*(c+3+h)+42*k+44+7*b+42*r

private theorem weighted_balance {A H u W D t b k r U P C B : Nat}
    (ht : t+1=B) (hW : W=P*C)
    (hp : A+H=u+W)
    (he : D*u+b=U+t*(W+6*r))
    (hU : 7*U+42*k+44=16*P) :
    7*D*A+(7*D*H+42*k+44+7*b+42*r)=
      P*(16+7*t*C+7*D*C)+42*r*B := by
  have he' := congrArg (fun x : Nat => 7*x) he
  simp only [Nat.mul_add] at he'
  rw [show 7*(t*(6*r))=42*r*t by
    calc
      7*(t*(6*r))=7*6*r*t := by ac_rfl
      _=42*r*t := rfl] at he'
  have hp' := congrArg (fun x : Nat => 7*D*x) hp
  simp only [Nat.mul_add] at hp'
  rw [Nat.mul_assoc 7 D u] at hp'
  have ht' := congrArg (fun x : Nat => 42*r*x) ht
  simp only [Nat.mul_add,Nat.mul_one] at ht'
  have h1 : 7*D*A+(7*D*H+42*k+44+7*b+42*r)=
      16*P+7*(t*W)+7*D*W+42*r*B := by omega
  rw [h1,hW,Nat.mul_add,Nat.mul_add]
  rw [show 7*(t*(P*C))=P*(7*t*C) by ac_rfl,
      show 7*D*(P*C)=P*(7*D*C) by ac_rfl,
      Nat.mul_comm 16 P]

/-- Full dyadic congruence survives even when the last High block is
short: the exact inverse denominator is odd. -/
theorem denominator_balance {k A c T e h r b : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) :
    ∃ Q, 7*denom r b*A+congrLow k c h r b =
      2^M k*Q+42*r*2^b := by
  obtain ⟨hc,hh,hr,hb,hA,u,z,U,hu,hz,hU,hT,hpre,hfar,hsum,hlo,hhi,hphase⟩ :=
    hfh_source_iff.mpr hs
  obtain ⟨a0,d0,a1,d1,a,d,hH,hF,hB,hl,hh',hT',hp⟩ := hs.2.2.2.2.2
  obtain ⟨hbm,hrm,hshape,_⟩ :=
    source_alternating_budget ht hc hr hb hH hF hB hT' hl hh' (j:=k+1)
      (by have hp := Nat.lt_two_pow_self (n:=k+1); omega)
  let W := 2^h*(c+3)
  let D := denom r b
  let t := 2^b-1
  have ht1 : t+1=2^b := by
    dsimp [t]
    have hp := Nat.two_pow_pos b
    omega
  have htarget : 7*U+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  have he : D*u+b=U+t*(W+6*r) := by
    unfold D denom t W
    exact eliminate_u (Nat.two_pow_pos b) (Nat.pow_pos (by decide)) rfl hfar hsum
  change A+c+3+h=u+W at hpre
  have hhm : M k≤h := by rcases hshape with ⟨_,h|h⟩|⟨_,h⟩ <;> omega
  let C := 2^(h-M k)*(c+3)
  have hWC : W=P k*C := by
    unfold W P C
    rw [←Nat.mul_assoc,←Nat.pow_add,show M k+(h-M k)=h by omega]
  have hpre' : A+(c+3+h)=u+W := by omega
  exact ⟨16+7*t*C+7*D*C,weighted_balance ht1 hWC hpre' he htarget⟩

private theorem denom_odd (r b : Nat) (hb : 0<b) : denom r b%2=1 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  unfold denom
  rw [hj,Nat.pow_add,show (2:Nat)^1=2 by decide,Nat.mul_assoc]
  omega

private theorem cancel_odd {D S L A K J Q : Nat}
    (hD : D%2=1) (hS : S=2^Q)
    (he : (7*D*A+K)%S=J%S)
    (hl : (D*L+J)%S=K%S) :
    S∣7*A+L := by
  subst S
  let S := 2^Q
  change (7*D*A+K)%S=J%S at he
  change (D*L+J)%S=K%S at hl
  change S∣7*A+L
  have hs : 0<S := Nat.two_pow_pos Q
  have hh : (D*(7*A+L)+K)%S=K%S := by
    rw [show D*(7*A+L)+K=(7*D*A+K)+D*L by
      rw [Nat.mul_add,show D*(7*A)=7*D*A by ac_rfl]
      omega]
    rw [Nat.add_mod,he,←Nat.add_mod]
    rw [Nat.add_comm]
    exact hl
  have hm : D*(7*A+L)%S=0 := by
    rw [Nat.add_mod] at hh
    let x := D*(7*A+L)%S
    let y := K%S
    change (x+y)%S=y at hh
    change x=0
    have h1 : x<S := Nat.mod_lt _ hs
    have h2 : y<S := Nat.mod_lt _ hs
    by_cases h : x+y<S
    · rw [Nat.mod_eq_of_lt h] at hh
      omega
    · rw [Nat.mod_eq_sub_mod (show S≤x+y by omega),
          Nat.mod_eq_of_lt (show x+y-S<S by omega)] at hh
      omega
  have hcop : Nat.Coprime 2 D := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec,hD,Nat.gcd_one_left]
  apply (hcop.pow_left Q).dvd_of_dvd_mul_left
  exact Nat.dvd_iff_mod_eq_zero.mpr hm

/-- Choose any small low residue by modular arithmetic alone. This
recovers a window of length p even if b is only one. -/
theorem anchor_residue {k A c T e h r b p L : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) (hp : p≤M k)
    (hl : (denom r b*L+42*r*2^b)%2^p=congrLow k c h r b%2^p) :
    ∃ q, 7*A+L=2^p*q := by
  obtain ⟨Q,hQ⟩ := denominator_balance ht hs
  have he : (7*denom r b*A+congrLow k c h r b)%2^p=(42*r*2^b)%2^p := by
    rw [hQ,Nat.add_mod]
    have hpow : 2^M k=2^p*2^(M k-p) := by
      rw [←Nat.pow_add]; congr 1 <;> omega
    rw [hpow,Nat.mul_assoc]
    simp
  have hb : 0<b := hs.2.2.2.1
  exact cancel_odd (denom_odd r b hb) rfl he hl

#print axioms denominator_balance
#print axioms anchor_residue
end BB6.Agent2F321AlternatingBudget
