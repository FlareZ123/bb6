import H215SmallCritical
namespace H215

/-- Explicit output grammar of the whole prepared F family. This is not
    asserted to be forward invariant. -/
inductive FOutput : Config → Prop
  | unary (k j r : Nat) (hr : r≤1) :
      FOutput (A0 (pre [true,true] (P k (Ones j blank))) (cons true (Z r blank)))
  | marked (k j r : Nat) (hr : r≤1) :
      FOutput (A0 (pre [true,true] (P k (Ones j markTail))) (cons true (Z r blank)))
  | double (k j b q r : Nat) (hr : r≤1) :
      FOutput (A0 (pre [true,true] (P k (Ones j (P b (J q (cons true blank)))))) (cons true (Z r blank)))
  | special (k r : Nat) (hr : r≤1) :
      FOutput (A0 (pre [true,true] (P k (c0Tail 2))) (cons true (Z r blank)))

theorem f_critical_eq (m : Nat) : fEdge (3*m+1) = critical m := by
  unfold fEdge critical
  rw [show 3*(3*m+1)=9*m+3 by omega, j_ones]
  have h : pre [true,false,true,false,false,true] blank = Ones 1 (P 1 markTail) := rfl
  rw [h]
  simp only [Ones,rep_add]
  rw [show 2*(3*m+1)-1=3*(2*m)+1 by omega]

theorem j_unary_terminal (q : Nat) :
    J q (cons true blank) = Ones (3*q+1) blank := by
  rw [j_ones,ones_one_add (3*q) (3*q+1) rfl]

theorem marked_output (k : Nat) : FOutput (markedEdge k) := FOutput.marked k 0 0 (by omega)

attribute [local irreducible] run
theorem critical_total_return (m : Nat) :
    ∃ t c, 0<t ∧ run t (critical m) = some c ∧ FOutput c := by
  by_cases h0 : m=0
  · subst m
    exact ⟨2027,markedEdge 25,by omega,critical_small_zero,marked_output 25⟩
  by_cases h1 : m=1
  · subst m
    exact ⟨10028,_,by omega,critical_small_one,FOutput.unary 44 16 1 (by omega)⟩
  by_cases hp : m%2=0
  · have hm : m=2*(m/2-1+1) := by omega
    let n := m/2-1
    have h := critical_even_m_return n
    rw [j_unary_terminal] at h
    rw [show m=2*(n+1) by exact hm]
    refine ⟨_,_,?_,h,FOutput.unary _ _ 1 (by omega)⟩
    unfold criticalPrefixCost
    omega
  by_cases hp3 : m%4=3
  · let n := m/4
    have hm : m=4*n+3 := by dsimp [n]; omega
    rw [hm]
    refine ⟨_,_,?_,critical_three_return n,FOutput.double _ _ _ _ 0 (by omega)⟩
    unfold criticalPrefixCost
    omega
  by_cases hp1 : m%8=1
  · let v := m/8
    let a := (13*v+3)/2
    let r := (13*v+3)%2
    have hv : 1≤v := by dsimp [v]; omega
    have hm : m=8*v+1 := by dsimp [v]; omega
    rw [hm]
    refine ⟨_,_,?_,critical_mod8_one v a r hv (by dsimp [a,r]; omega),
      FOutput.double _ _ _ _ r (by dsimp [r]; omega)⟩
    unfold oddMClock criticalPrefixCost
    omega
  · let v := m/8
    have hm : m=8*v+5 := by dsimp [v]; omega
    rw [hm]
    refine ⟨_,_,?_,critical_mod8_five v,FOutput.special _ 1 (by omega)⟩
    unfold specialFiveCost mod8FivePrefixClock oddMClock criticalPrefixCost
    omega

/-- Every positive x has a verified positive-duration return to one of
    four explicit output families. No claim that these are first returns. -/
theorem f_total_return (x : Nat) (hx : 0<x) :
    ∃ t c, 0<t ∧ run t (fEdge x) = some c ∧ FOutput c := by
  by_cases h : x%3=1
  · have he : x=3*(x/3)+1 := by omega
    rw [he,f_critical_eq]
    exact critical_total_return (x/3)
  · obtain ⟨t,k,j,r,l,ht,hr,hl,hrun⟩ := f_other_returns x hx h
    rcases hl with rfl|rfl
    · exact ⟨t,_,ht,hrun,FOutput.unary k j r hr⟩
    · exact ⟨t,_,ht,hrun,FOutput.marked k j r hr⟩

theorem lift_f_total_return {c : BB6Coverage.Config} (x : Nat)
    (hx : 0<x) (hc : relative c = fEdge x) :
    ∃ t e, 0<t ∧ BB6Coverage.run table t c = some e ∧ FOutput (relative e) := by
  obtain ⟨t,d,ht,hr,hd⟩ := f_total_return x hx
  have h : run t (relative c) = some d := by rw [hc]; exact hr
  obtain ⟨e,he,her⟩ := lift_run h
  refine ⟨t,e,ht,he,?_⟩
  rw [her]
  exact hd

#print axioms f_total_return
#print axioms lift_f_total_return
end H215
