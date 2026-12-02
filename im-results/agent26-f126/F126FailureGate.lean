import F126MultiMarker

namespace BB6.Agent26F126FailureGate
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126SweepTransducer BB6.Agent26F126RightPass
open BB6.Agent26F126LeftPass BB6.Agent26F126RunModel
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunOrbit
open BB6.Agent26F126Normalized BB6.Agent26F126FreshBlocks BB6Coverage.Agent50Zipper
open BB6.Agent26F126RunTotal BB6.Agent26F126ShallowClosure BB6.Agent26F126MultiMarker

private theorem ones_add (a b : Nat) : ones (a+b)=ones a++ones b := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.succ_add]
    change true::ones (a+b)=(true::ones a)++ones b
    rw [ih]
    rfl

private theorem pair_ones (k : Nat) : rep pair k=ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+2 by omega]; rfl

private theorem pick_spec {m : Bool} {g : Nat} {a : Gap} (h : pick m g=some a) :
    m=a.mode ∧ g=gapLen a := by
  cases m <;> rcases g with _|_|_|_|g <;> simp [pick] at h
  all_goals subst a <;> decide

private theorem cross_word (a : Gap) (k : Nat) (odd : Bool) (L : List Bool) :
    zeros (gapLen a) ++ (ones (need a+2*k+(if odd then 1 else 0)) ++ L) =
    a.prefix++rep pair k++(if odd then [true] else [])++L := by
  rw [ones_add,ones_add,←pair_ones]
  cases a <;> cases odd <;> simp [gapLen,need,Gap.prefix,ones,zeros,rep,List.append_assoc]

/-- At a length-two gap-one target, an A scan reaches E0 regardless of
the right buffer and whether the following zero is explicit or blank. -/
theorem a1_two_gate (rs : Runs) (R : List Bool) (hv : Valid rs) :
    run0 p 8 (frameA (tapeTail ((1,2)::rs)) R)=none := by
  cases rs with
  | nil => rfl
  | cons gx rs =>
    rcases gx with ⟨g,x⟩
    have hg : 0<g := (hv (g,x) (by simp)).1
    cases g with
    | zero => omega
    | succ g => rfl

/-- If every live run has length at least two and all short runs have
incoming gap one, any compact scan rejection is a genuine source
undefined transition, not an unsupported but live singleton macro.
The proof transports the gate across an arbitrary crossed prefix. -/
theorem scan_none_halts (rs : Runs) (hf : RunFloor 2 rs) (m : Bool)
    (n : Nat) (ns : List Nat) (hn : scan m n ns rs=none) :
    ∃ t, run0 p t (leftConf m (tapeTail rs) (n::ns))=none := by
  induction rs generalizing m n ns with
  | nil => simp [scan] at hn
  | cons gx rs ih =>
    rcases gx with ⟨g,x⟩
    have H := hf (g,x) (by simp)
    have hg : 0<g := H.1
    have hx : 2≤x := H.2.1
    have hl : g≠1 → 6≤x := fun h => H.2.2.resolve_left h
    have hr := floor_tail hf
    simp only [scan] at hn
    split at hn
    next hw => simp at hn
    next hw =>
      split at hn
      next hm =>
        simp [hx] at hn
      next hm =>
        split at hn
        next hp =>
          have hcases : g=1 ∨ g=2 ∨ g=3 := by omega
          rcases hcases with rfl|rfl|rfl <;> cases m <;> simp [pick] at hp hm
        next a hp =>
          obtain ⟨hm',hg'⟩ := pick_spec hp
          split at hn
          next hneed =>
            let k := (x-need a)/2
            let odd := (x-need a)%2==1
            have he : x=need a+2*k+(if odd then 1 else 0) := by
              dsimp [k,odd]
              split <;> simp_all <;> omega
            have hw' : tapeTail ((g,x)::rs)=a.prefix++rep pair k++(if odd then [true] else [])++tapeTail rs := by
              change zeros g++(ones x++tapeTail rs)=_
              rw [hg',he,cross_word]
            obtain ⟨s,hs⟩ := BB6.Agent26F126LeftPass.cross a k odd (tapeTail rs) n ns
            rw [←hm',←hw'] at hs
            obtain ⟨t,ht⟩ := ih hr (!odd) (2*k+a.base) (a.extra++n::ns) hn
            refine ⟨s+t,?_⟩
            rw [run0_add,hs]
            exact ht
          next hneed =>
            cases a with
            | a1 =>
              change m=false at hm'
              change g=1 at hg'
              change ¬3≤x at hneed
              have hx' : x=2 := by omega
              subst m
              subst g
              subst x
              exact ⟨8,by simpa [leftConf,frame] using a1_two_gate rs (buffer (n::ns)) (floor_valid (by decide : 1≤2) hr)⟩
            | a2 =>
              change g=2 at hg'
              change ¬4≤x at hneed
              have hx6 := hl (by omega)
              omega
            | a3 =>
              change ¬2≤x at hneed
              omega
            | f2 =>
              change g=2 at hg'
              change ¬4≤x at hneed
              have hx6 := hl (by omega)
              omega
            | f3 =>
              change ¬2≤x at hneed
              omega

/-- The compact left frame is reached from the actual source section
tip by the exact unary head sweep. -/
theorem start_scan (w : Word) (hu : 12≤w.u) :
    ∃ t, run0 p t (rightBlank (render w))=
      some (leftConf w.mode (tapeTail w.rs) [2*w.u-5]) := by
  let k := w.u-4
  have hn : 3+2*k=2*w.u-5 := by dsimp [k]; omega
  have hb : one3++rep pair k=ones (2*w.u-5) := by
    rw [pair_ones,show one3=ones 3 by rfl,←ones_add,hn]
  cases hmode : w.mode
  · have hy : 2*w.u-4=4+2*k := by dsimp [k]; omega
    have hw : render w=one4++rep pair k++tapeTail w.rs := by
      simp only [render,tip,hmode,Bool.false_eq_true,if_false,encode,pair_ones]
      rw [show one4=ones 4 by rfl,←ones_add,hy]
    have hs := start_even k (tapeTail w.rs)
    rw [←hw,hb] at hs
    exact ⟨_,by simpa only [leftConf,frame,hmode,Bool.false_eq_true,if_false,buffer] using hs⟩
  · have hy : 2*w.u-5=3+2*k := hn.symm
    have hw : render w=one3++rep pair k++tapeTail w.rs := by
      simp only [render,tip,hmode,if_true,encode,pair_ones]
      rw [show one3=ones 3 by rfl,←ones_add,hy]
    have hs := start_odd k (tapeTail w.rs)
    rw [←hw,hb] at hs
    exact ⟨_,by simpa only [leftConf,frame,hmode,if_true,buffer] using hs⟩

theorem next_none_halts (w : Word) (hu : 12≤w.u) (hf : RunFloor 2 w.rs)
    (hn : next w=none) : ∃ t, run0 p t (rightBlank (render w))=none := by
  have hs : scan w.mode (2*w.u-5) [] w.rs=none := by
    cases he : scan w.mode (2*w.u-5) [] w.rs with
    | none => rfl
    | some t =>
      obtain ⟨v,hv,_,_⟩ := next_of_scan w t hu (floor_valid (by decide : 1≤2) hf) he
      rw [hn] at hv
      contradiction
  obtain ⟨s,hs'⟩ := start_scan w hu
  obtain ⟨t,ht⟩ := scan_none_halts w.rs hf w.mode (2*w.u-5) [] hs
  refine ⟨s+t,?_⟩
  rw [run0_add,hs']
  exact ht

theorem compact_reach_sound {i : Nat} {w : Word} (hr : CompactReach i w) :
    ∃ t, run0 p t ⟨0,[],[]⟩=some (rightBlank (render w)) := by
  induction hr with
  | root =>
    exact ⟨374,by rw [rootWord_render]; exact root20_live⟩
  | @step i w v hr hn ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨s,_,hs⟩ := normalized_sound (next_sound w v hn).toNormalized
    exact ⟨t+s,join0 ht hs⟩

/-- A failed compact step on the blank-root orbit is an actual finite
source halt as long as no live singleton exists. This condition is
strictly weaker than all earlier multi-marker safety criteria. -/
theorem reached_failure_halts {i : Nat} {w : Word} (hr : CompactReach i w)
    (hf : RunFloor 2 w.rs) (hn : next w=none) :
    ∃ t, run0 p t ⟨0,[],[]⟩=none := by
  obtain ⟨hu,_⟩ := reached_floor1 hr
  obtain ⟨s,hs⟩ := compact_reach_sound hr
  obtain ⟨t,ht⟩ := next_none_halts w hu hf hn
  refine ⟨s+t,?_⟩
  rw [run0_add,hs]
  exact ht

#print axioms a1_two_gate
#print axioms scan_none_halts
#print axioms start_scan
#print axioms next_none_halts
#print axioms compact_reach_sound
#print axioms reached_failure_halts
end BB6.Agent26F126FailureGate
