import F119RootInverse2
import F119AffineRoot
import F119ThirdArithmetic

namespace F119ThirdRoot
open F119 F119AffineInverse F119AffineRoot F119ThirdArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem factor_zero {h m x : Nat} (he : x=3^h*m) (hx : x%3≠0) : h=0 := by
  by_cases hn : h=0
  · exact hn
  exfalso
  have hd : 3 ∣ 3^h := by
    simpa using Nat.pow_dvd_pow 3 (show 1≤h by omega)
  have hd' : 3 ∣ x := by rw [he]; exact Nat.dvd_mul_right_of_dvd hd m
  exact hx (Nat.mod_eq_zero_of_dvd hd')

theorem nonmultiple_edge {x : Nat} {s : Section} (hx : x%3≠0) (hx2 : 2≤x)
    (he : Edge (x,1) s) :
    s=(x+x/3+x%3+2,1) := by
  generalize hs : (x,1)=source at he
  cases he with
  | @one z c h t ht hz =>
    have ex : x=z := congrArg Prod.fst hs
    have ec : 1=c := congrArg Prod.snd hs
    have h0 := factor_zero (ex.trans hz) hx
    subst h
    simp at hz
    simp only [←ex,←ec] at *
    congr 1
    omega
  | @two z c h t hz =>
    have ex : x=z := congrArg Prod.fst hs
    have ec : 1=c := congrArg Prod.snd hs
    have h0 := factor_zero (ex.trans hz) hx
    subst h
    simp at hz
    simp only [←ex,←ec] at *
    congr 1
    omega
  | @power h c r hr hm =>
    have ex : x=3^h := congrArg Prod.fst hs
    have h0 := factor_zero (m:=1) (by simpa using ex) hx
    subst h
    simp at ex
    omega

theorem root_small {s : Section} (hr : MacroReach start s) :
    32≤s.1 ∨ s=(4,1) ∨ s=(8,1) ∨ s=(14,1) ∨ s=(22,1) := by
  induction hr with
  | refl => simp [start]
  | tail hr he ih =>
    rcases ih with h|h|h|h|h
    · exact Or.inl (Nat.le_trans h (Nat.le_of_lt (edge_grows (root_invariant hr).1 he).1))
    · rw [h] at he
      have hh := nonmultiple_edge (by decide) (by decide) he
      exact Or.inr (Or.inr (Or.inl hh))
    · rw [h] at he
      have hh := nonmultiple_edge (by decide) (by decide) he
      exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
    · rw [h] at he
      have hh := nonmultiple_edge (by decide) (by decide) he
      exact Or.inr (Or.inr (Or.inr (Or.inr hh)))
    · rw [h] at he
      have hh := nonmultiple_edge (by decide) (by decide) he
      rw [hh]
      exact Or.inl (by decide)

theorem large_terminal_exponent {k : Nat} (hc : F119RootInverse2.secondClasses k)
    (hr : MacroReach start (3^k,1)) : 12≤k := by
  by_cases hn : 12≤k
  · exact hn
  exfalso
  unfold F119RootInverse2.secondClasses at hc
  have hk : k=0 ∨ k=3 := by omega
  rcases hk with rfl|rfl
  · have hh := (root_invariant hr).1.1
    simp at hh
  · have hh := root_small hr
    simp at hh

theorem first_parent_to_second {k y C : Nat}
    (hk : 12≤k) (hc : (C=39 ∧ k%12=0) ∨ (C=33 ∧ k%12=3))
    (hy : 10*y+C=3^(k+2)) (hr : MacroReach start (y,1)) :
    ∃ (i : Fin 4) (x : Nat), k%60=class60 i ∧ MacroReach start (x,1) ∧
      100*x+coeff i=3^(k+4) := by
  have hC : C=33 ∨ C=39 := by omega
  have hPow : 3^14≤3^(k+2) :=
    Nat.pow_le_pow_right (n:=3) (by decide) (by omega)
  have hN : 10*maxExceptional 9+C<3^(k+2) := by
    unfold maxExceptional
    omega
  generalize ht : (y,1)=target at hr
  cases hr with
  | refl =>
    have hy4 : y=4 := congrArg Prod.fst ht
    omega
  | tail hr he =>
    rw [←ht] at he
    have hgap : 2*(C+10*(6+4))<3^6 := by omega
    have hbudget : budget 10 C 9<3^9 := by unfold budget; omega
    obtain ⟨h,r,t,hh,hrange,htpos,hs,hgen⟩ :=
      (edge_iff_branch (H:=6) (A:=9) (root_invariant hr) (by decide) (by decide)
        (by decide) hgap (by decide) hbudget hN hy).mp he
    have heq : F119Inverse2.rhs C h r t=3^(k+2) := by
      unfold F119Inverse2.rhs
      change 10*generic h r t+C=3^(k+2)
      rw [←hgen]
      exact hy
    obtain ⟨h1,hclass⟩ := F119Inverse2.second_gate C h r t k hc hrange heq
    subst h
    rw [hs] at hr
    have heq' : 10*generic 1 r t+C=3^(k+2) := by rw [←hgen]; exact hy
    have hscaled := inverse_affine 10 C 1 r t (k+2) hrange heq'
    rcases hclass with ⟨rfl,h0|h48⟩|⟨rfl,h39|h3⟩
    · obtain ⟨rfl,hk0⟩ := h0
      refine ⟨0,_,hk0,hr,?_⟩
      simpa [coeff] using hscaled
    · obtain ⟨rfl,hk48⟩ := h48
      refine ⟨3,_,hk48,hr,?_⟩
      change 100*(3*(3*t+2))+741=3^(k+4)
      simpa [show k+2+1+1=k+4 by omega] using hscaled
    · obtain ⟨rfl,hk39⟩ := h39
      refine ⟨2,_,hk39,hr,?_⟩
      simpa [coeff] using hscaled
    · obtain ⟨rfl,hk3⟩ := h3
      refine ⟨1,_,hk3,hr,?_⟩
      simpa [coeff] using hscaled

theorem second_parent_reaches {k : Nat} (hk : 12≤k)
    (hc : F119RootInverse2.secondClasses k) (hr : MacroReach start (3^k,1)) :
    ∃ (i : Fin 4) (x : Nat), k%60=class60 i ∧ MacroReach start (x,1) ∧
      100*x+coeff i=3^(k+4) := by
  unfold F119RootInverse2.secondClasses at hc
  generalize ht : (3^k,1)=target at hr
  cases hr with
  | refl => exact False.elim (root_not_power k (congrArg Prod.fst ht).symm)
  | tail hr he =>
    rw [←ht] at he
    rename_i pred
    obtain ⟨_,h1,hp⟩ := incoming_power (root_invariant hr) he
    have ep : pred=(pred.1,1) := Prod.ext rfl h1
    rw [ep] at hr
    rcases hp with ⟨h4,t,hx,hy⟩|⟨h4,t,hx,hy⟩
    · have e : 10*pred.1+33=3^(k+2) := by rw [Nat.pow_add,hy,hx]; omega
      exact first_parent_to_second hk (Or.inr ⟨rfl,by omega⟩) e hr
    · have e : 10*pred.1+39=3^(k+2) := by rw [Nat.pow_add,hy,hx]; omega
      exact first_parent_to_second hk (Or.inl ⟨rfl,by omega⟩) e hr

theorem coeff_bounds : ∀ i : Fin 4, coeff i≤741 := by decide

theorem branch_class (i : Fin 4) (k h r : Nat)
    (hk : k%60=class60 i) (hb : thirdBranch i k h r) : thirdClasses k := by
  unfold thirdBranch at hb
  unfold thirdClasses
  rcases hb with h0|h2|h1|h3
  · have hi : i=(0 : Fin 4) := Fin.ext h0.1
    subst i
    exact Or.inl hk
  · have hi : i=(2 : Fin 4) := Fin.ext h2.1
    subst i
    exact Or.inr (Or.inl hk)
  · omega
  · omega

theorem incoming_second_parent {k y : Nat} {i : Fin 4} {s : Section}
    (hk : 12≤k) (hclass : k%60=class60 i) (hy : 100*y+coeff i=3^(k+4))
    (hs : Invariant s) (he : Edge s (y,1)) :
    ∃ h r t, thirdBranch i k h r ∧ s=(3^h*(3*t+r),1) ∧
      y=generic h r t := by
  have hC := coeff_bounds i
  have hPow : 3^16≤3^(k+4) :=
    Nat.pow_le_pow_right (n:=3) (by decide) (by omega)
  have hN : 100*maxExceptional 11+coeff i<3^(k+4) := by
    unfold maxExceptional
    omega
  have hgap : 2*(coeff i+100*(8+4))<3^8 := by omega
  have hbudget : budget 100 (coeff i) 11<3^11 := by unfold budget; omega
  obtain ⟨h,r,t,hh,hr,_,hsrc,hgen⟩ :=
    (edge_iff_branch (H:=8) (A:=11) hs (by decide) (by decide)
      (by decide) hgap (by decide) hbudget hN hy).mp he
  have hEq : 3^(k+4)=modulus h*t+offset i h r := by
    rw [←hy,hgen]
    unfold generic modulus offset
    rw [Nat.mul_assoc 100 (3*3^h+1) t]
    simp only [Nat.mul_add]
    omega
  have hm : 3^(k+4)%modulus h=offset i h r%modulus h := by
    rw [hEq,Nat.mul_add_mod]
  exact ⟨h,r,t,third_gate i k h r hh hr hclass hm,hsrc,hgen⟩

theorem root_third_class {k : Nat} (hc : F119RootInverse2.secondClasses k)
    (hr : MacroReach start (3^k,1)) : thirdClasses k := by
  have hk := large_terminal_exponent hc hr
  obtain ⟨i,y,hclass,hyreach,hy⟩ := second_parent_reaches hk hc hr
  generalize ht : (y,1)=target at hyreach
  cases hyreach with
  | refl =>
    have hy4 : y=4 := congrArg Prod.fst ht
    have hPow : 3^16≤3^(k+4) :=
      Nat.pow_le_pow_right (n:=3) (by decide) (by omega)
    have hC := coeff_bounds i
    omega
  | tail hr he =>
    rw [←ht] at he
    obtain ⟨h,r,t,hb,_,_⟩ := incoming_second_parent hk hclass hy (root_invariant hr) he
    exact branch_class i k h r hclass hb

theorem root_halts_iff_third_classes : Halts (.D 0 3 1) ↔
    ∃ k, thirdClasses k ∧ MacroReach start (3^k,1) := by
  rw [F119RootInverse2.root_halts_iff_second_classes]
  constructor
  · rintro ⟨k,hk,hr⟩
    exact ⟨k,root_third_class hk hr,hr⟩
  · rintro ⟨k,hk,hr⟩
    unfold thirdClasses at hk
    refine ⟨k,?_,hr⟩
    unfold F119RootInverse2.secondClasses
    omega

#print axioms root_halts_iff_third_classes
end F119ThirdRoot
