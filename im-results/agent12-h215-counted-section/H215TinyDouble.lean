import H215PostDouble
namespace H215
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
theorem tiny_double_1 (l : Tape) :
  run 70 (A0 (pre [true,true] (P 3 (Ones 2 (P 1 l)))) (cons true (Z 1 blank))) =
    some (⟨Q.D,pre [true,false,true,true] l,cons true (pre [false,true,false,true,false,true,false,false,true,false,true,true,false,true] blank)⟩ : Config) := rfl
theorem tiny_double_2 (l : Tape) :
  run 62 (⟨Q.D,pre [true,false,true,true] l,cons true (pre [false,true,false,true,false,true,false,false,true,false,true,true,false,true] blank)⟩ : Config) =
    some (A0 (pre [true,true] (P 3 l)) (S 1 (cons true (Z 1 blank)))) := rfl
attribute [local irreducible] run
theorem tiny_double (l : Tape) :
  run 146 (A0 (pre [true,true] (P 3 (Ones 2 (P 1 l)))) (cons true (Z 1 blank))) =
    some (A0 (pre [true,true] (P 6 l)) (cons true (Z 1 blank))) := by
  exact chain (chain (tiny_double_1 l) (tiny_double_2 l)) (a_sweep 3 1 l (cons true (Z 1 blank)))
end H215

namespace H215
attribute [local irreducible] run
theorem nested_double_small_exit (a eps t : Nat) (ha : a%2=0) (ha' : a<4)
    (he : eps≤1) (ht : 1≤t) (hbal : 6*a+3*eps+4≤2+2*t) :
    ∃ steps c, 0<steps ∧
      run steps (B1 (P (3*a) (ZZ (Ones (4+eps)
        (P (6*t+9) (J t (cons true blank)))))) (K (Z eps blank))) =
      some c ∧ PostDoubleCut 32 c := by
  obtain ⟨n,hn,hr⟩ := nested_double_entry a eps t ha
  have hac : a=0 ∨ a=2 := by omega
  have hec : eps=0 ∨ eps=1 := by omega
  rcases hac with h0|h2 <;> rcases hec with e0|e1
  · subst a; subst eps
    change run n _=some (doubleSection 3 1 (6*t+9) (3*t+1) 0 0) at hr
    have h₁ := double_one_corridor 3 0 (6*t+9) (3*t+1) 0 0 (by omega) (by omega)
    obtain ⟨m,c,hm,h₂,ho⟩ := corridor_initial_reduce (6*t+9-1) (3*t+1) 4 1 0
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨_,c,by omega,chain (chain hr h₁) h₂,.corridorCut (corridorCut_weaken (by unfold terminalSize; simp; omega) ho)⟩
  · subst a; subst eps
    change run n _=some (doubleSection 3 2 (6*t+9) (3*t+1) 1 0) at hr
    have h₁ := tiny_double (P (6*t+8) (Ones (3*t+1) (terminalTail 0)))
    rw [Padd,Padd] at h₁
    rw [show 1+(6*t+8)=6*t+9 by omega] at h₁
    refine ⟨_,_,by omega,chain hr h₁,.suffix (.terminal _ _ 1 0 (by omega) (by omega) (by omega) (by omega) ?_)⟩
    unfold terminalSize
    simp
    omega
  · subst a; subst eps
    change run n _=some (doubleSection 6 4 (6*t+9) (3*t+1) 1 0) at hr
    have h₁ := double_one_corridor 6 1 (6*t+9) (3*t+1) 1 0 (by omega) (by omega)
    obtain ⟨m,c,hm,h₂,ho⟩ := corridor_initial_reduce (6*t+9-1) (3*t+1) 9 2 0
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨_,c,by omega,chain (chain hr h₁) h₂,.corridorCut (corridorCut_weaken (by unfold terminalSize; simp; omega) ho)⟩
  · subst a; subst eps
    change run n _=some (doubleSection 9 5 (6*t+9) (3*t+1) 0 0) at hr
    let s : DoubleParams := ⟨9,5,6*t+9,0⟩
    let v : DoubleParams := ⟨12,2,6*t+8,0⟩
    have hlink : DoubleEvenLink s v := by
      refine ⟨4,1,3,?_⟩
      dsimp [s,v]
      omega
    obtain ⟨m,hm,h₁⟩ := double_even_link_run hlink (3*t+1) 0
    dsimp [s,v] at h₁
    obtain ⟨p,c,hp,h₂,ho⟩ := double_nonrepeat_reduce 12 2 (6*t+8) (3*t+1) 0 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨w,e,h₃,he'⟩ := double_nonrepeat_discharge ho
    have hmass : 32≤2*12+2+2*(6*t+8)+(3*t+1)+terminalSize 0+3*0+1-3 := by
      unfold terminalSize
      simp
      omega
    have hweaken : ∀ {a b : Nat} {c : Config}, a≤b → PostDoubleCut b c → PostDoubleCut a c := by
      intro a b c hab hh
      cases hh with
      | «section» h => exact .section (markedOutcome_weaken hab h)
      | suffix h => exact .suffix (suffixOutcome_weaken hab h)
      | frameCut h => exact .frameCut (generalFrame_weaken hab h)
      | corridorCut h => exact .corridorCut (corridorCut_weaken hab h)
    exact ⟨_,e,by omega,chain (chain (chain hr h₁) h₂) h₃,hweaken hmass he'⟩

theorem critical_balanced_even_complete (k q rho t a eps : Nat)
    (hrho : rho≤1) (hkr : k+2*rho=2+2*t)
    (hj : 3*q+1≤k) (hq : q=2*a+1+eps)
    (he : eps≤1) (ha : a%2=0) :
    ∃ n c mass, 0<n ∧ 32≤mass ∧ run n (pairSection k (3*q+1) rho 1)=some c ∧
      PostDoubleCut mass c := by
  by_cases hh : 4≤a
  · exact critical_balanced_even_postdouble k q rho t a eps hrho hkr hj hq he ha hh
  · obtain ⟨n,c,hn,h₃,ho⟩ := nested_double_small_exit a eps t ha (by omega) he (by omega) (by omega)
    have h₁ := critical_pair_nested k q rho t 0 hrho (by omega)
    have hc : eps=0 ∨ eps=1 := by omega
    rcases hc with h0|h1
    · subst eps
      have h₂ := nested_odd_triples_core a (P (6*t+9) (J t (cons true blank)))
      rw [show 2*a+1=q by omega] at h₂
      exact ⟨_,c,32,by omega,by omega,chain (chain h₁ h₂) h₃,ho⟩
    · subst eps
      have h₂ := nested_even_triples_core a (P (6*t+9) (J t (cons true blank)))
      rw [show 2*a+2=q by omega] at h₂
      exact ⟨_,c,32,by omega,by omega,chain (chain h₁ h₂) h₃,ho⟩

#print axioms tiny_double
#print axioms nested_double_small_exit
#print axioms critical_balanced_even_complete
end H215
