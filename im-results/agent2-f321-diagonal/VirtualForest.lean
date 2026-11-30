import VirtualFarLiftFinite
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2VirtualForest
open BB6.Agent2VirtualFarLift
open BB6.Agent2VirtualRay
open BB6.Agent31F321MovingTarget
open BB6.Agent31F321Density

inductive Letter where
  | high
  | far
deriving DecidableEq, Repr

/-- Exact, positive, phase-valid virtual transition. The final phase is
    explicit, as it is in a positive-depth Cross witness. -/
inductive Step : Letter → Nat → Nat → Nat → Nat → Prop
  | high {x y : Nat} (hx : 0<x) (hy : 0<y) (hp : VPhase x y)
      (he : y%2=0) (hp' : VPhase (x+y/2+7) (y/2)) :
      Step .high x y (x+y/2+7) (y/2)
  | far {x y : Nat} (hx : 0<x) (hy : 0<y) (hp : VPhase x y)
      (he : x%4=0) (hp' : VPhase (x/4) (y+3*(x/4)+42)) :
      Step .far x y (x/4) (y+3*(x/4)+42)

def Root (x y : Nat) : Prop := x≤y+7 ∧ y≤3*x+42

theorem step_image {l x y u v} (h : Step l x y u v) :
    (l=.high ∧ v+7<u ∧ x=u-v-7 ∧ y=2*v) ∨
    (l=.far ∧ 3*u+42<v ∧ x=4*u ∧ y=v-3*u-42) := by
  cases h with
  | high hx hy hp he hp' => left; exact ⟨rfl,by omega,by omega,by omega⟩
  | far hx hy hp he hp' => right; exact ⟨rfl,by omega,by omega,by omega⟩

theorem step_rank {l x y u v} (h : Step l x y u v) :
    x+y<u+v := by
  cases h <;> omega

theorem predecessor_unique {l l' x y x' y' u v}
    (h : Step l x y u v) (h' : Step l' x' y' u v) :
    l=l' ∧ x=x' ∧ y=y' := by
  rcases step_image h with ⟨hl,ha,hx,hy⟩ | ⟨hl,ha,hx,hy⟩ <;>
    rcases step_image h' with ⟨hl',ha',hx',hy'⟩ | ⟨hl',ha',hx',hy'⟩
  · exact ⟨hl.trans hl'.symm,hx.trans hx'.symm,hy.trans hy'.symm⟩
  · omega
  · omega
  · exact ⟨hl.trans hl'.symm,hx.trans hx'.symm,hy.trans hy'.symm⟩

theorem root_no_pred {l x y u v} (h : Step l x y u v)
    (hr : Root u v) : False := by
  unfold Root at hr
  rcases step_image h with hh | hf <;> omega

/-- An incoming edge exists exactly outside the closed root wedge. -/
theorem root_or_pred (u v : Nat) (hu : 0<u) (hv : 0<v)
    (hp : VPhase u v) :
    Root u v ∨ ∃ l x y, Step l x y u v := by
  by_cases hh : v+7<u
  · right
    let x := u-v-7
    let y := 2*v
    have hx : 0<x := by dsimp [x]; omega
    have hy : 0<y := by dsimp [y]; omega
    have he : y%2=0 := by dsimp [y]; omega
    have hp0 : VPhase x y := fun _ => he
    have hxu : x+y/2+7=u := by dsimp [x,y]; omega
    have hyv : y/2=v := by dsimp [y]; omega
    have hp1 : VPhase (x+y/2+7) (y/2) := by rw [hxu,hyv]; exact hp
    refine ⟨.high,x,y,?_⟩
    have h := Step.high hx hy hp0 he hp1
    rwa [hxu,hyv] at h
  · by_cases hf : 3*u+42<v
    · right
      let x := 4*u
      let y := v-3*u-42
      have hx : 0<x := by dsimp [x]; omega
      have hy : 0<y := by dsimp [y]; omega
      have he : x%4=0 := by dsimp [x]; omega
      have hp0 : VPhase x y := by unfold VPhase; dsimp [x]; omega
      have hxu : x/4=u := by dsimp [x]; omega
      have hyv : y+3*(x/4)+42=v := by dsimp [x,y]; omega
      have hp1 : VPhase (x/4) (y+3*(x/4)+42) := by rw [hxu,hyv]; exact hp
      refine ⟨.far,x,y,?_⟩
      have h := Step.far hx hy hp0 he hp1
      rwa [hxu,hyv] at h
    · left; unfold Root; omega

/-- Backwards ancestry, recording the letters in reverse chronological order. -/
inductive Back : List Letter → Nat → Nat → Nat → Nat → Prop
  | root {x y : Nat} (h : Root x y) : Back [] x y x y
  | cons {l w x y u v a b} (h : Step l x y u v)
      (tail : Back w x y a b) : Back (l::w) u v a b

theorem step_source {l x y u v} (h : Step l x y u v) :
    0<x ∧ 0<y ∧ VPhase x y := by
  cases h with
  | high hx hy hp he hp' => exact ⟨hx,hy,hp⟩
  | far hx hy hp he hp' => exact ⟨hx,hy,hp⟩

theorem ancestry_exists (u v : Nat) (hu : 0<u) (hv : 0<v)
    (hp : VPhase u v) :
    ∃ w a b, Back w u v a b := by
  rcases root_or_pred u v hu hv hp with hr | ⟨l,x,y,hs⟩
  · exact ⟨[],u,v,Back.root hr⟩
  · obtain ⟨hx,hy,hph⟩ := step_source hs
    obtain ⟨w,a,b,ht⟩ := ancestry_exists x y hx hy hph
    exact ⟨l::w,a,b,Back.cons hs ht⟩
termination_by u+v
decreasing_by exact step_rank hs

/-- Distinct roots cannot merge, nor can distinct paths from one root merge. -/
theorem ancestry_unique {w w' u v a b a' b'}
    (h : Back w u v a b) (h' : Back w' u v a' b') :
    w=w' ∧ a=a' ∧ b=b' := by
  induction h generalizing w' a' b' with
  | root hr =>
    cases h' with
    | root hr' => exact ⟨rfl,rfl,rfl⟩
    | cons hs ht => exact False.elim (root_no_pred hs hr)
  | cons hs ht ih =>
    cases h' with
    | root hr => exact False.elim (root_no_pred hs hr)
    | cons hs' ht' =>
      obtain ⟨hl,hx,hy⟩ := predecessor_unique hs hs'
      subst_vars
      obtain ⟨hw,ha,hb⟩ := ih ht'
      subst_vars
      exact ⟨rfl,rfl,rfl⟩

theorem farOne_root (k : Nat) : Root (42*k+44) (126*k+146) := by
  unfold Root; omega

theorem farOne_ancestry_unique {w w' u v b b'}
    (h : Back w u v (42*b+44) (126*b+146))
    (h' : Back w' u v (42*b'+44) (126*b'+146)) :
    w=w' ∧ b=b' := by
  obtain ⟨hw,hx,hy⟩ := ancestry_unique h h'
  exact ⟨hw,by omega⟩

/-- Exact H-block lift. It can be composed with arbitrary F-block lifts. -/
theorem high_block_prepend (j : Nat) {n x y u v : Nat}
    (hy : v=2^j*y) (hs : u+v+7*j=x+y) (hc : Cross n x y) :
    Cross (n+j) u v := by
  induction j generalizing u v with
  | zero =>
    simp at hy hs ⊢
    subst v
    have hu : u=x := by omega
    subst u
    exact hc
  | succ j ih =>
    have hv : v=2*(2^j*y) := by
      rw [hy,Nat.pow_succ]
      ac_rfl
    have hdiv : v/2=2^j*y := by omega
    have he : v%2=0 := by omega
    have hsum : (u+v/2+7)+v/2+7*j=x+y := by omega
    have ht := ih hdiv hsum
    have hp : VPhase u v := fun _ => he
    have h' := Cross.high hp he ht
    have hn : n+(j+1)=(n+j)+1 := by omega
    rw [hn]
    exact h'

/-- The mixed H^6 F^3 family has a complete original-source exclusion for
    every member with b<65536, inherited from the accepted uniform depth. -/
theorem mixed_H6F3_unreachable {i A D t : Nat}
    (hi : i<16)
    (hA : 7*A+42*(134+253*i)+58=2^(24*(134+253*i)+25))
    (hD : D+2*(24624+46116*i)=3*A+1) (hlo : A+1≤D) :
    ¬ CounterReach 1 1 t A D := by
  intro hr
  have hc := dangerous_cross hA hD hlo hr
  have hcF : Cross (24*(134+253*i)+18+2*3) (363008+680064*i) (4304+8064*i) := by
    apply far_block_prepend 3 (x:=42*(134+253*i)+44) (y:=126*(134+253*i)+146+14*(24624+46116*i)) _ _ _ _ hc
    · rw [show (4:Nat)^3=64 by decide]
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      omega
    · simp only [Nat.mul_add, ← Nat.mul_assoc]
      omega
    · omega
    · omega
  have hcH : Cross (24*(134+253*i)+18+2*3+6)
      (42*(2185+4096*i)+44) (126*(2185+4096*i)+146) := by
    apply high_block_prepend 6 (x:=363008+680064*i) (y:=4304+8064*i) _ _ hcF
    · rw [show (2:Nat)^6=64 by decide]
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      omega
    · simp only [Nat.mul_add, ← Nat.mul_assoc]
      omega
  have hlt := offset_depth_lt first65536_uniform (Nat.zero_le (2185+4096*i)) (by omega) hcH
  omega

#print axioms predecessor_unique
#print axioms root_or_pred
#print axioms ancestry_exists
#print axioms ancestry_unique
#print axioms farOne_ancestry_unique
#print axioms high_block_prepend
#print axioms mixed_H6F3_unreachable
end BB6.Agent2VirtualForest
