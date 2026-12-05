import H215SmallDefect
namespace H215
structure DoubleParams where
  k : Nat
  j : Nat
  b : Nat
  rho : Nat
def doubleImbalance (s : DoubleParams) : Int :=
  2*(s.k : Int)-4*(s.j : Int)+3*(s.rho : Int)-12
def DoubleEvenLink (s t : DoubleParams) : Prop :=
  ∃ d q a : Nat, 3≤d ∧ s.rho≤1 ∧ t.rho≤1 ∧
    s.k=2*d+1 ∧ s.j=3*q+2 ∧ d+q+1+s.rho=2*a+t.rho ∧
    t.k=3*a+3 ∧ t.j=d-3+s.rho+1 ∧ t.b+1=s.b
theorem double_even_imbalance {s t : DoubleParams} (h : DoubleEvenLink s t) :
    4*doubleImbalance t = -doubleImbalance s+2-(s.rho : Int) := by
  obtain ⟨d,q,a,hd,hr,hr',hk,hj,ha,hk',hj',hb⟩ := h
  unfold doubleImbalance
  omega
theorem double_even_nonzero {s t : DoubleParams} (h : DoubleEvenLink s t) :
    doubleImbalance s ≠ 0 := by
  have he := double_even_imbalance h
  obtain ⟨d,q,a,hd,hr,hr',hk,hj,ha,hk',hj',hb⟩ := h
  omega
theorem double_even_contract {s t : DoubleParams} (h : DoubleEvenLink s t) :
    2*(doubleImbalance t).natAbs≤(doubleImbalance s).natAbs := by
  have he := double_even_imbalance h
  obtain ⟨d,q,a,hd,hr,hr',hk,hj,ha,hk',hj',hb⟩ := h
  omega
inductive DoubleEvenChain : Nat → DoubleParams → DoubleParams → Prop
  | nil (s : DoubleParams) : DoubleEvenChain 0 s s
  | cons {n : Nat} {s u t : DoubleParams} :
      DoubleEvenLink s u → DoubleEvenChain n u t → DoubleEvenChain (n+1) s t
theorem double_chain_inner {n : Nat} {s t : DoubleParams} (h : DoubleEvenChain n s t) :
    t.b+n=s.b := by
  induction h with
  | nil s => omega
  | cons h₁ h₂ ih =>
    obtain ⟨d,q,a,hd,hr,hr',hk,hj,ha,hk',hj',hb⟩ := h₁
    omega
theorem double_chain_bound {n : Nat} {s t : DoubleParams}
    (h : DoubleEvenChain (n+1) s t) :
    2^n≤(doubleImbalance s).natAbs := by
  induction n generalizing s t with
  | zero =>
    cases h with
    | cons h₁ h₂ =>
      have hn := Int.natAbs_pos.mpr (double_even_nonzero h₁)
      change 1≤(doubleImbalance s).natAbs
      omega
  | succ n ih =>
    cases h with
    | cons h₁ h₂ =>
      have hn := ih h₂
      have hp : 0<2^n := Nat.pow_pos (by decide)
      have hc := double_even_contract h₁
      rw [Nat.pow_succ]
      omega
theorem double_chain_preserves_inner {n L : Nat} {s t : DoubleParams}
    (h : DoubleEvenChain n s t) (hD : (doubleImbalance s).natAbs<2^L)
    (hb : L+7≤s.b) :
    n≤L ∧ 7≤t.b := by
  have hn : n≤L := by
    by_cases hn : n≤L
    · exact hn
    · cases n with
      | zero => omega
      | succ n =>
        have hh := double_chain_bound h
        have hp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : L≤n)
        omega
  have hi := double_chain_inner h
  omega

attribute [local irreducible] run
theorem double_even_link_run {s t : DoubleParams} (h : DoubleEvenLink s t) (u tag : Nat) :
    ∃ steps, 0<steps ∧ run steps (doubleSection s.k s.j s.b u s.rho tag) =
      some (doubleSection t.k t.j t.b u t.rho tag) := by
  obtain ⟨d,q,a,hd,hr,hr',hk,hj,ha,hk',hj',hb⟩ := h
  let l := P t.b (Ones u (terminalTail tag))
  have hl : Ones 2 (P s.b (Ones u (terminalTail tag))) =
      pre [true,true,false] (Ones 1 l) := by
    dsimp [l]
    rw [←hb]
    rfl
  have h₁ := terminal_drain_uniform s.k q s.rho hr (Ones 2 (P s.b (Ones u (terminalTail tag))))
  have he : run (terminalEntryCost s.rho+(6*(s.k+2*s.rho)+9)*q)
      (doubleSection s.k s.j s.b u s.rho tag) =
      some (B1 (P s.k (pre [true,true,false] (Ones 1 l))) (scanRight q s.rho)) := by
    unfold doubleSection
    rw [hj]
    have hsplit : Ones (3*q+2) (P s.b (Ones u (terminalTail tag))) =
        J q (Ones 2 (P s.b (Ones u (terminalTail tag)))) := by
      rw [j_ones]
      exact (rep_add [true] (3*q) 2 (P s.b (Ones u (terminalTail tag)))).symm
    rw [hsplit,hl]
    rw [hl] at h₁
    exact h₁
  have h₂ := scan_two s.k q s.rho (by omega) (Ones 1 l)
  have h₃ := even_defect_uniform d (q+1) 1 s.rho a t.rho hd hr (by omega) l
  rw [show 2*d=s.k-1 by omega,←hk',←hj'] at h₃
  have hh : 0<evenDefectClock d s.rho a := by unfold evenDefectClock; split <;> omega
  exact ⟨_,by omega,chain (chain he h₂) h₃⟩

theorem double_even_chain_run {n : Nat} {s t : DoubleParams}
    (h : DoubleEvenChain n s t) (u tag : Nat) :
    ∃ steps, n≤steps ∧ run steps (doubleSection s.k s.j s.b u s.rho tag) =
      some (doubleSection t.k t.j t.b u t.rho tag) := by
  induction h with
  | nil s => exact ⟨0,by omega,by rw [run]⟩
  | cons h₁ h₂ ih =>
    obtain ⟨a,ha,ha'⟩ := double_even_link_run h₁ u tag
    obtain ⟨b,hb,hb'⟩ := ih
    exact ⟨a+b,by omega,chain ha' hb'⟩

theorem double_even_link_exists (s : DoubleParams) (hk : 7≤s.k) (hodd : s.k%2=1)
    (hj : s.j%3=2) (hb : 1≤s.b) (hr : s.rho≤1) :
    ∃ t, DoubleEvenLink s t := by
  let d := (s.k-1)/2
  let q := s.j/3
  let a := (d+q+1+s.rho)/2
  let r := (d+q+1+s.rho)%2
  refine ⟨⟨3*a+3,d-3+s.rho+1,s.b-1,r⟩,d,q,a,?_,hr,?_,?_,?_,?_,rfl,rfl,?_⟩ <;>
    dsimp [d,q,a,r] <;> omega

#print axioms double_even_imbalance
#print axioms double_chain_bound
#print axioms double_chain_preserves_inner
#print axioms double_even_link_run
#print axioms double_even_chain_run
#print axioms double_even_link_exists
end H215
