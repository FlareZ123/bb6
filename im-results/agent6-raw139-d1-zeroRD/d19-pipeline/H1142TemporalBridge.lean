import H1142TemporalRows

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent6H1142

theorem zeros_getD (n i : Nat) : (List.replicate n false).getD i false = false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem pad_getD (u : List Bool) (n i : Nat) : (u++List.replicate n false).getD i false = u.getD i false := by
  induction u generalizing i with
  | nil => exact zeros_getD n i
  | cons b u ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem embed_pad (z : Z) (n m : Nat) :
    embed {z with l := z.l++List.replicate n false, r := z.r++List.replicate m false} = embed z := by
  unfold embed
  congr 1
  funext x
  simp only [atCell,pad_getD]

def temporalBase (seed : List Bool) (h : Int) : Z :=
  ⟨2,h,seed.headD false::leftShape 0 [],seed.tail⟩

/-- The extra right blanks and the left stock are extensional padding.
This bridge consumes the already established authentic seed reachability
rather than redoing its 51,622-step packed replay. -/
theorem never_of_temporal_seed {L : List Pair → Prop} (hc : BlankClosed L)
    (seed : List Bool) (hseed : seed ≠ []) (r0 : Nat)
    (hp : ∀ n, ∃ w, L w ∧ PrefixPlans seed (rightFuture (51*(r0+n)) 0 2) w)
    (hreach : ∃ z, zrun p 51622 start = some z ∧ embed (temporalBase seed z.h) = embed z)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨w,hw,hplan⟩ := hp n
  have hr := prefix_partial hplan (blank_partial hc n w hw [])
  rw [List.append_nil] at hr
  have hl := round_stock (r0+n) 0 []
  rw [List.append_nil] at hl
  obtain ⟨k,t,hk,ht⟩ := partial_interleave (51*(r0+n)) (n+seed.length) 0 2 hl hr
  obtain ⟨z0,hz0,hbase⟩ := hreach
  let zpad : Z := {temporalBase seed z0.h with
    l := (temporalBase seed z0.h).l ++ List.replicate (6*(r0+n)) false,
    r := (temporalBase seed z0.h).r ++ List.replicate n false}
  have he : embed zpad = embed z0 := (embed_pad _ _ _).trans hbase
  have hproj : project zpad = cfg 2 ((seed++List.replicate n false).headD false ::
      leftShape 0 (List.replicate (6*(r0+n)) false)) (seed++List.replicate n false).tail := by
    cases seed with
    | nil => contradiction
    | cons b bs => rfl
  have hz : (zrun p k zpad).map project = some t := by
    rw [run_project,hproj]; exact ht
  cases hzr : zrun p k zpad with
  | none => simp [hzr] at hz
  | some z =>
    have h1 := zrun_sound p m hm 51622 start z0 hz0
    have h2 := zrun_sound p m hm k zpad z hzr
    rw [start_embed] at h1
    rw [he] at h2
    have htotal : run m (51622+k) blank = some (embed z) := by
      rw [run_append,h1]; exact h2
    rw [show 51622+k=n+(51622+k-n) by omega,run_append] at htotal
    cases he : run m n blank with
    | none => simp [he] at htotal
    | some c => rfl

#print axioms never_of_temporal_seed
end BB6.Agent6H1142.Interaction
