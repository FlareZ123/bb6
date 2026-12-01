import H1142TemporalSource
import H1142ParametricScripts

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

theorem RCellPlan.repeat {b : Bool} {near far : List Pair} {v : Nat}
    (h : RCellPlan b near far b v) (n : Nat) :
    ∃ k, RCellPlan b (scriptRep near n) (scriptRep far n) b k := by
  induction n with
  | zero => exact ⟨0,RCellPlan.nil _⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨v+k,h.append hk⟩

structure TemporalRow where
  before : Bool
  middle : Bool
  farPre : List Pair
  farLoop : List Pair

def temporalBits : List TemporalRow → List Bool
  | [] => []
  | r::rs => r.before::temporalBits rs

def temporalCheck (fuel : Nat) : List TemporalRow → List Pair → List Pair → List Pair → List Pair → Bool
  | [],near,loop,far,farLoop => near == far && loop == farLoop
  | r::rs,near,loop,far,farLoop =>
    rightCheckCell fuel r.before near r.farPre r.middle &&
    rightCheckCell fuel r.middle loop r.farLoop r.middle &&
    temporalCheck fuel rs r.farPre r.farLoop far farLoop

theorem temporalCheck_sound (fuel : Nat) (rs : List TemporalRow) (near loop far farLoop : List Pair)
    (h : temporalCheck fuel rs near loop far farLoop = true) (n : Nat) :
    PrefixPlans (temporalBits rs) (near++scriptRep loop n) (far++scriptRep farLoop n) := by
  induction rs generalizing near loop with
  | nil =>
    simp [temporalCheck] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons r rs ih =>
    simp only [temporalCheck,Bool.and_eq_true] at h
    obtain ⟨⟨hpre,hloop⟩,ht⟩ := h
    obtain ⟨m,hm⟩ := rightCheck_sound fuel r.before r.middle near r.farPre hpre
    obtain ⟨k,hk⟩ := rightCheck_sound fuel r.middle r.middle loop r.farLoop hloop
    obtain ⟨j,hj⟩ := hk.repeat n
    exact ⟨_,r.middle,m+j,hm.append hj,ih r.farPre r.farLoop ht⟩

theorem PrefixPlans.append {a b : List Bool} {near mid far : List Pair}
    (h : PrefixPlans a near mid) (g : PrefixPlans b mid far) : PrefixPlans (a++b) near far := by
  induction a generalizing near with
  | nil => simp [PrefixPlans] at h; subst mid; exact g
  | cons c cs ih =>
    obtain ⟨w,z,k,hp,ht⟩ := h
    exact ⟨w,z,k,hp,ih ht⟩

theorem scriptRep_add (w : List Pair) (n m : Nat) : scriptRep w (n+m) = scriptRep w n ++ scriptRep w m := by
  induction n with
  | zero => simp [scriptRep]
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega]
    simp only [scriptRep,ih,List.append_assoc]

theorem rightFuture_rep (n : Nat) : rightFuture (51*n) 0 2 = scriptRep (rightFuture 51 0 2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 51*(n+1)=51+51*n by omega,rightFuture_add,advance_round,rightEnd_round,ih]
    rfl

#print axioms temporalCheck_sound
#print axioms rightFuture_rep
end BB6.Agent6H1142.Interaction
