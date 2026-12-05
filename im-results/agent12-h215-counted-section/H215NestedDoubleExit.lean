import H215DoubleExit
namespace H215
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] run

def nestedDoubleParams (a eps t : Nat) : DoubleParams :=
  let d := 3*a/2
  let v := (d+eps)/2
  ⟨3*v+3,d+eps+1,6*t+9,(d+eps)%2⟩

theorem nested_double_entry (a eps t : Nat) (ha : a%2=0) :
    ∃ steps, 0<steps ∧
      run steps (B1 (P (3*a) (ZZ (Ones (4+eps)
        (P (6*t+9) (J t (cons true blank)))))) (K (Z eps blank))) =
      some (doubleSection (nestedDoubleParams a eps t).k (nestedDoubleParams a eps t).j
        (nestedDoubleParams a eps t).b (3*t+1) (nestedDoubleParams a eps t).rho 0) := by
  let d := 3*a/2
  let v := (d+eps)/2
  let r := (d+eps)%2
  have hd : 3*a=2*d := by dsimp [d]; omega
  have hv : d+eps=2*v+r := by dsimp [v,r]; omega
  have h := even_defect_combined d (4+eps) eps v r hv (by omega)
    (P (6*t+9) (J t (cons true blank))) blank
  rw [←hd,show d+(4+eps)-3=d+eps+1 by omega] at h
  have hl : J t (cons true blank)=Ones (3*t+1) (terminalTail 0) := by
    rw [j_ones]
    change Ones (3*t) (Ones 1 blank)=Ones (3*t+1) blank
    exact rep_add [true] (3*t) 1 blank
  rw [hl] at h ⊢
  refine ⟨d*(6*d+15)+21+14*v,by omega,?_⟩
  unfold nestedDoubleParams doubleSection
  exact h

theorem nested_double_imbalance (a eps t : Nat) :
    doubleImbalance (nestedDoubleParams a eps t) = -((3*a/2 : Nat) : Int)-(eps : Int)-10 := by
  unfold doubleImbalance nestedDoubleParams
  dsimp
  omega

theorem nested_double_safe_exit (a eps t : Nat) (ha : a%2=0) (ha' : 4≤a)
    (hat : a≤t) (he : eps≤1) :
    ∃ (steps : Nat) (s : DoubleParams), 0<steps ∧ run steps
      (B1 (P (3*a) (ZZ (Ones (4+eps) (P (6*t+9) (J t (cons true blank)))))) (K (Z eps blank))) =
      some (doubleSection s.k s.j s.b (3*t+1) s.rho 0) ∧
      7≤s.k ∧ 10≤s.b ∧ s.j≤s.k ∧ s.rho≤1 ∧
      (s.k%2≠1 ∨ s.j%3≠2) := by
  let s := nestedDoubleParams a eps t
  have hj : s.j≤s.k := by dsimp [s,nestedDoubleParams]; omega
  have hr : s.rho≤1 := by dsimp [s,nestedDoubleParams]; omega
  have hm : 24≤doubleOuterMass s := by unfold doubleOuterMass; dsimp [s,nestedDoubleParams]; omega
  let L := 6*t-1
  have hD : (doubleImbalance s).natAbs≤L := by
    rw [show s=nestedDoubleParams a eps t by rfl,nested_double_imbalance]
    dsimp [L]
    omega
  have hD' : (doubleImbalance s).natAbs<2^L := Nat.lt_of_le_of_lt hD Nat.lt_two_pow_self
  have hb : L+7≤s.b := by dsimp [L,s,nestedDoubleParams]; omega
  obtain ⟨steps,hs,h₁⟩ := nested_double_entry a eps t ha
  obtain ⟨n,u,hn,hchain,hk,hb',hj',hr',hout⟩ := double_active_exit_safe s L hj hr hm hD' hb
  obtain ⟨m,hm',h₂⟩ := double_even_chain_run hchain (3*t+1) 0
  have hb'' := double_chain_inner hchain
  have hbs : 10≤u.b := by dsimp [s,nestedDoubleParams,L] at hb'' hn; omega
  exact ⟨steps+m,u,by omega,chain h₁ h₂,hk,hbs,hj',hr',hout⟩

/-- In the large even nested-defect branch reached from a balanced critical
    marked pair, the log-size hypothesis on the shrinking inner block is
    automatic. No unbounded inner-pair erosion is possible. -/
theorem critical_balanced_even_chain_exit (k q rho t a eps : Nat)
    (hrho : rho≤1) (hkr : k+2*rho=2+2*t)
    (hj : 3*q+1≤k) (hq : q=2*a+1+eps)
    (he : eps≤1) (ha : a%2=0) (ha' : 4≤a) :
    ∃ (steps : Nat) (s : DoubleParams), 0<steps ∧ run steps (pairSection k (3*q+1) rho 1) =
      some (doubleSection s.k s.j s.b (3*t+1) s.rho 0) ∧
      7≤s.k ∧ 10≤s.b ∧ s.j≤s.k ∧ s.rho≤1 ∧
      (s.k%2≠1 ∨ s.j%3≠2) := by
  have hat : a≤t := by omega
  obtain ⟨n,s,hn,h₃,hk,hb,hj',hr',hout⟩ := nested_double_safe_exit a eps t ha ha' hat he
  have h₁ := critical_pair_nested k q rho t 0 hrho (by omega)
  have hc : eps=0 ∨ eps=1 := by omega
  rcases hc with h0|h1
  · subst eps
    have h₂ := nested_odd_triples_core a (P (6*t+9) (J t (cons true blank)))
    rw [show 2*a+1=q by omega] at h₂
    exact ⟨_,s,by omega,chain (chain h₁ h₂) h₃,hk,hb,hj',hr',hout⟩
  · subst eps
    have h₂ := nested_even_triples_core a (P (6*t+9) (J t (cons true blank)))
    rw [show 2*a+2=q by omega] at h₂
    exact ⟨_,s,by omega,chain (chain h₁ h₂) h₃,hk,hb,hj',hr',hout⟩

#print axioms nested_double_entry
#print axioms nested_double_safe_exit
#print axioms critical_balanced_even_chain_exit
end H215
