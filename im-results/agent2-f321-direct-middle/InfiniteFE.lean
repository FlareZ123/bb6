import FrontierProducer
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321DirectMiddleVirtual
open BB6.Agent2F321DirectMiddle
open BB6.Agent2F321DirectMiddleDanger
open BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddleEntry

private theorem reject_grid8 {x y a b : Nat} (h : rejectPoint 8 x y=true) :
    rejectPoint 8 (x+512*a) (y+512*b)=true := by
  apply safe_complete
  intro t ht ha
  change accepts 8 (x+512*a+0*t) (y+512*b+0*t) at ha
  simp only [Nat.zero_mul,Nat.add_zero] at ha
  exact rejectPoint_sound h ((accepts_add_grid 8 x y a b).mp ha)

private def rejectLow (l c : Nat) : Bool :=
  (if l%4=0 then rejectPoint 8 (l/4) (3*(l/4)+7*(3-c)) else true) &&
  (if c=1 ∧ l%2=0 then rejectPoint 8 (l/2+7) (l/2) else true)

private theorem rejectLow_lift (l c t : Nat) (h : rejectLow l c=true) :
    rejectLow (l+2048*t) c=true := by
  unfold rejectLow at h ⊢
  have h4 : (l+2048*t)%4=l%4 := by omega
  have h2 : (l+2048*t)%2=l%2 := by omega
  rw [h4,h2]
  simp only [Bool.and_eq_true] at h ⊢
  constructor
  · split
    next hc =>
      have hh := h.1
      rw [if_pos hc] at hh
      have hx : (l+2048*t)/4=l/4+512*t := by omega
      have hy : 3*((l+2048*t)/4)+7*(3-c)=3*(l/4)+7*(3-c)+512*(3*t) := by omega
      rw [hy,hx]
      exact reject_grid8 hh
    next => rfl
  · split
    next hc =>
      have hh := h.2
      rw [if_pos hc] at hh
      have hx : (l+2048*t)/2+7=l/2+7+512*(2*t) := by omega
      have hy : (l+2048*t)/2=l/2+512*(2*t) := by omega
      rw [hx,hy]
      exact reject_grid8 hh
    next => rfl

private theorem record_lift {s : Small} {l c t : Nat}
    (hl : s.low=l+2048*t) (hc : s.phase=c)
    (h : rejectLow l c=true) : rejectFERecord 8 s=true := by
  change rejectLow s.low s.phase=true
  rw [hl,hc]
  exact rejectLow_lift l c t h

private theorem initial_reject (t e : Nat) (he : Phase e) :
    rejectFERecord 8 (init (1024*t) e)=true := by
  have hl : (init (1024*t) e).low=176+2048*(84*t) := by
    simp [init,initialLow]; omega
  rcases he with rfl | rfl
  · exact record_lift (c:=1) hl rfl (by decide +kernel)
  · exact record_lift (c:=2) hl rfl (by decide +kernel)

private theorem pull_case {s : Small} {l c t : Nat}
    (hl : s.low=l+2048*t) (hc : s.phase=c)
    (hr : rejectLow l c=true)
    (hs : ((c==1 && l%8==0) || (c==2 && l%8==4))=false) :
    rejectFERecord 8 s=true ∧ sigSmall s=false := by
  refine ⟨record_lift hl hc hr,?_⟩
  have h8 : (l+2048*t)%8=l%8 := by omega
  simpa [sigSmall,hl,hc,h8] using hs

private theorem pull_props (t e c h : Nat)
    (hm : (c,h)∈labels (init (1024*t) e)) :
    rejectFERecord 8 (pull (init (1024*t) e) c h)=true ∧
      sigSmall (pull (init (1024*t) e) c h)=false := by
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with hm | hm | hm | hm <;> rcases hm with ⟨rfl,rfl⟩
  · have hl : (pull (init (1024*t) e) 1 ((init (1024*t) e).j-1)).low=212+2048*(105*t) := by
      simp [pull,init,initialLow,scaleExp]; omega
    exact pull_case (c:=1) hl rfl (by decide +kernel) (by decide +kernel)
  · have hl : (pull (init (1024*t) e) 1 (init (1024*t) e).j).low=219+2048*(105*t) := by
      simp [pull,init,initialLow,scaleExp]; omega
    exact pull_case (c:=1) hl rfl (by decide +kernel) (by decide +kernel)
  · have hl : (pull (init (1024*t) e) 2 ((init (1024*t) e).j-1)).low=219+2048*(105*t) := by
      simp [pull,init,initialLow,scaleExp]; omega
    exact pull_case (c:=2) hl rfl (by decide +kernel) (by decide +kernel)
  · have hl : (pull (init (1024*t) e) 2 (init (1024*t) e).j).low=226+2048*(105*t) := by
      simp [pull,init,initialLow,scaleExp]; omega
    exact pull_case (c:=2) hl rfl (by decide +kernel) (by decide +kernel)

private theorem pred_props {t e : Nat} {s : Small}
    (hm : s∈smallPred (init (1024*t) e)) :
    rejectFERecord 8 s=true ∧ sigSmall s=false := by
  obtain ⟨⟨c,h⟩,hl,hh⟩ := List.mem_filterMap.mp hm
  simp only at hh
  split at hh
  · have he : pull (init (1024*t) e) c h=s := Option.some.inj hh
    subst s
    exact pull_props t e c h hl
  · simp at hh

private theorem no_stem (t e : Nat) :
    smallStem (init (1024*t) e)=none := by
  unfold smallStem
  apply List.find?_eq_none.mpr
  intro s hs
  rw [(pred_props hs).2]
  decide

/-- An infinite arithmetic progression, not just a finite scan:
    both entry producer types are rejected at every parameter divisible
    by 1024, in both phases, even if all four initial labels are retained. -/
theorem rejectFE_multiple1024 (t e : Nat) (he : Phase e) :
    rejectFE (1024*t) e 8=true := by
  unfold rejectFE
  apply List.all_eq_true.mpr
  intro s hs
  unfold compressed at hs
  have hd : horizon (1024*t)+5=(horizon (1024*t)+4)+1 := by omega
  rw [hd] at hs
  simp only [smallFrontier,no_stem,List.append_nil,List.mem_cons] at hs
  rcases hs with rfl | hs
  · exact initial_reject t e he
  · exact (pred_props hs).1

/-- Every genuinely reachable dangerous target in this infinite ray has
    a non-direct Middle entry, with a checked virtual restriction. -/
theorem multiple1024_root_requires_middle {t T e : Nat} (ht : 1≤t)
    (hd : Danger (1024*t) T) (he : Phase e) (hroot : ShiftRoot T e) :
    ∃ s∈compressed (1024*t) e, ∃ A a d, Rep s A ∧ Entry ShiftRoot A s.phase ∧
      Root a d ∧ A=4*(a+2) ∧ a<d ∧ d<3*a+1 ∧ (d-a)%2=2-s.phase ∧
      accepts 8 (s.low/4) (2^(8+2)-7*(d+3)%2^(8+2)) := by
  apply root_requires_middle hd he _ (rejectFE_multiple1024 t e he) hroot
  have h := (horizon_properties (1024*t)).2
  omega

#print axioms rejectFE_multiple1024
#print axioms multiple1024_root_requires_middle
end BB6.Agent2F321DirectMiddleVirtual
