import F126ShallowClosure

namespace BB6.Agent26F126MultiMarker
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126LeftPass BB6.Agent26F126RunModel
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunOrbit
open BB6.Agent26F126Normalized BB6.Agent26F126FreshBlocks BB6Coverage.Agent50Zipper
open BB6.Agent26F126RunTotal BB6.Agent26F126ShallowClosure

/-- Unlike the earlier one-marker guard, this invariant permits arbitrarily
many buried shortened runs. Every short run retains its incoming singleton
gap until it is crossed or shortened again. -/
def RunFloor (k : Nat) (rs : Runs) : Prop :=
  ∀ gx ∈ rs, 0<gx.1 ∧ k≤gx.2 ∧ (gx.1=1 ∨ 6≤gx.2)

theorem floor_valid {k : Nat} {rs : Runs} (hk : 1≤k) (hf : RunFloor k rs) : Valid rs := by
  intro gx hg
  have H := hf gx hg
  exact ⟨H.1,by omega⟩

theorem floor_tail {k g x : Nat} {rs : Runs} (hf : RunFloor k ((g,x)::rs)) : RunFloor k rs := by
  intro gx hg
  exact hf gx (by simp [hg])

theorem floor_cons {k g x : Nat} {rs : Runs}
    (hg : 0<g) (hx : k≤x) (hl : g=1 ∨ 6≤x) (hf : RunFloor k rs) :
    RunFloor k ((g,x)::rs) := by
  intro gx hm
  simp only [List.mem_cons] at hm
  rcases hm with rfl|hm
  · exact ⟨hg,hx,hl⟩
  · exact hf gx hm

theorem long_floor {k : Nat} {rs : Runs} (hk : k≤6) (hl : Long rs) :
    RunFloor k rs := by
  intro gx hg
  have H := hl gx hg
  exact ⟨H.1,by omega,Or.inr H.2⟩

/-- One successful left scan can lower a run below the previous floor only
by an F1 turn at a target exactly on that floor. Its residual is precisely
one shortened pair at the front of an otherwise unchanged-floor suffix. -/
theorem scan_residual (k n : Nat) (mode : Bool) (ns : List Nat) (rs : Runs)
    (t : Turn) (hf : RunFloor k rs) (hs : scan mode n ns rs=some t) :
    RunFloor k t.rs ∨
      ∃ tail, t.phase=false ∧ t.y=3 ∧ t.rs=(1,k-1)::tail ∧ RunFloor k tail := by
  induction rs generalizing mode n ns with
  | nil =>
    cases mode <;> simp [scan,turnSize] at hs
    all_goals subst t <;> left <;> simp [RunFloor]
  | cons gx rs ih =>
    rcases gx with ⟨g,x⟩
    have H := hf (g,x) (by simp)
    have hG : 0<g := H.1
    have hX : k≤x := H.2.1
    have hr := floor_tail hf
    simp only [scan] at hs
    split at hs
    next hw =>
      have he := Option.some.inj hs
      subst t
      unfold wideTurn
      split
      · exact Or.inl hr
      · left
        have hx6 : 6≤x := by
          rcases H.2.2 with hg|hx
          · omega
          · exact hx
        exact floor_cons (by omega) hX (Or.inr hx6) hr
    next hw =>
      split at hs
      next hm =>
        split at hs
        next hx =>
          have he := Option.some.inj hs
          subst t
          by_cases hlt : k<x
          · exact Or.inl (floor_cons (by decide) (by omega) (Or.inl rfl) hr)
          · have heq : x=k := by omega
            exact Or.inr ⟨rs,rfl,rfl,by simp [heq],hr⟩
        next hx => simp at hs
      next hm =>
        split at hs
        next hp => simp at hs
        next a hp =>
          split at hs
          next hx => exact ih _ _ _ hr hs
          next hx => simp at hs

/-- A word whose short runs are gap-one and whose runs have length at
least three always admits a complete left scan, independent of how many
marked runs occur or how deeply they are buried. -/
theorem scan_total3 (rs : Runs) (hf : RunFloor 3 rs) (m : Bool)
    (n : Nat) (ns : List Nat) : ∃ t, scan m n ns rs=some t := by
  induction rs generalizing m n ns with
  | nil => exact ⟨_,rfl⟩
  | cons gx rs ih =>
    rcases gx with ⟨g,x⟩
    have H := hf (g,x) (by simp)
    have hg : 0<g := H.1
    have hx : 3≤x := H.2.1
    have hr := floor_tail hf
    by_cases hw : 4≤g
    · exact ⟨wideTurn m n ns g x rs,by simp [scan,hw]⟩
    · have hcases : g=1 ∨ g=2 ∨ g=3 := by omega
      have hlong : g≠1 → 6≤x := by
        intro h
        exact H.2.2.resolve_left h
      rcases hcases with rfl|rfl|rfl
      · cases m
        · simp [scan,pick,need,hx]
          exact ih hr _ _ _
        · exact ⟨_,by simp [scan,show 2≤x by omega]⟩
      · have hx6 := hlong (by decide)
        cases m <;> simp [scan,pick,need,show 4≤x by omega] <;> exact ih hr _ _ _
      · cases m <;> simp [scan,pick,need,show 2≤x by omega] <;> exact ih hr _ _ _

/-- All fresh right-pass runs have length at least six. A reset changes
only the incoming gap of a fresh long run; therefore any floor up to six
which holds on the scan residual also holds at the normalized successor. -/
theorem next_floor_of_scan (k : Nat) (w : Word) (t : Turn) (hk : k≤6)
    (hu : 12≤w.u) (hv : Valid w.rs)
    (hs : scan w.mode (2*w.u-5) [] w.rs=some t) (hf : RunFloor k t.rs) :
    ∃ v, next w=some v ∧ 12≤v.u ∧ RunFloor k v.rs := by
  obtain ⟨v,hnext,hu',_⟩ := next_of_scan w t hu hv hs
  have hrdy := scan_ready w.mode (2*w.u-5) [] w.rs t hv hs
  have hleft := scan_sound w.mode (2*w.u-5) [] w.rs t hs
  have ha := left_atoms hleft (by intro n hn; simp at hn; omega)
  obtain ⟨pre,hpre,hprel,_⟩ := right_prefix t.phase t.buf t.y t.rs hrdy.1 ha
  have hpos : 0<t.y := by cases hm : t.phase <;> simp [hm] at hrdy <;> omega
  let z := right t.phase t.buf t.y t.rs
  have hz : RunFloor k z.2 := by
    change RunFloor k (right t.phase t.buf t.y t.rs).2
    rw [hpre]
    intro gx hg
    simp only [List.mem_append] at hg
    rcases hg with hg|hg
    · exact long_floor hk hprel gx hg
    · exact hf gx hg
  have ho : ordinary w=some z := by simp [ordinary,hs,hpos,z]
  refine ⟨v,hnext,hu',?_⟩
  unfold next at hnext
  split at hnext
  next hw =>
    rw [ho] at hnext
    simp only at hnext
    split at hnext
    next hy =>
      split at hnext
      next he => simp at hnext
      next g x rs he =>
        split at hnext
        next hg =>
          have heq := Option.some.inj hnext
          subst v
          rw [he] at hz
          have hx := hz (g,x) (by simp)
          have hx6 : 6≤x := by
            rcases hx.2.2 with h1|h6
            · omega
            · exact h6
          exact floor_cons (by omega) hx.2.1 (Or.inr hx6) (floor_tail hz)
        next hg => simp at hnext
    next hy =>
      split at hnext
      next hg =>
        have heq := Option.some.inj hnext
        subst v
        exact hz
      next hg => simp at hnext
  next hw => simp at hnext

theorem root_floor (k : Nat) (hk : k≤6) : RunFloor k rootWord.rs := by
  intro gx hg
  simp [rootWord] at hg
  subst gx
  exact ⟨by decide,by omega,Or.inl rfl⟩

/-- Every successful genuine compact prefix preserves the short-gap
property, even after arbitrarily many shortening events. -/
theorem reached_floor1 {i : Nat} {w : Word} (hr : CompactReach i w) :
    12≤w.u ∧ RunFloor 1 w.rs := by
  induction hr with
  | root => exact ⟨by decide,root_floor 1 (by decide)⟩
  | @step i w v hr hn ih =>
    have hv := floor_valid (by decide : 1≤1) ih.2
    obtain ⟨t,ht⟩ := (scan_iff_next w ih.1 hv).mpr ⟨v,hn⟩
    rcases scan_residual 1 (2*w.u-5) w.mode [] w.rs t ih.2 ht with hf|⟨tail,_,_,he,_⟩
    · obtain ⟨v',hnext,hu',hf'⟩ := next_floor_of_scan 1 w t (by decide) ih.1 hv ht hf
      have heq : v'=v := Option.some.inj (hnext.symm.trans hn)
      subst v'
      exact ⟨hu',hf'⟩
    · have hready := scan_ready w.mode (2*w.u-5) [] w.rs t hv ht
      have hb := hready.2 (1,1-1) (by rw [he]; simp)
      omega

/-- All failures of the compact evaluator on the authentic root orbit
must involve a live run of length at most two with incoming gap one.
No other run or normalization guard can cause the first failure. -/
theorem unavailable_has_thin {i : Nat} {w : Word} (hr : CompactReach i w)
    (hn : next w=none) : ∃ gx ∈ w.rs, gx.1=1 ∧ gx.2≤2 := by
  obtain ⟨hu,hf⟩ := reached_floor1 hr
  by_cases h : ∃ gx ∈ w.rs, gx.1=1 ∧ gx.2≤2
  · exact h
  · have h3 : RunFloor 3 w.rs := by
      intro gx hg
      have H := hf gx hg
      refine ⟨H.1,?_,H.2.2⟩
      rcases H.2.2 with hgap|hlen
      · by_cases hh : 3≤gx.2
        · exact hh
        · exact False.elim (h ⟨gx,hg,hgap,by omega⟩)
      · omega
    obtain ⟨t,ht⟩ := scan_total3 w.rs h3 w.mode (2*w.u-5) []
    obtain ⟨v,he,_,_⟩ := next_of_scan w t hu (floor_valid (by decide : 1≤3) h3) ht
    rw [hn] at he
    contradiction

/-- Global nonhalting reduces to excluding F1 shortening a length-three
target, not to bounding the number of buried markers or their depths.
The local statement can be checked on the actual source-linked scan. -/
theorem never_if_no_thin_hit
    (hc : ∀ i w t tail, CompactReach i w → RunFloor 3 w.rs →
      scan w.mode (2*w.u-5) [] w.rs=some t → t.rs≠(1,2)::tail)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ i, ∃ t w, i≤t ∧ CompactReach i w ∧ 12≤w.u ∧ RunFloor 3 w.rs ∧
      run0 p t ⟨0,[],[]⟩=some (rightBlank (render w)) := by
    intro i
    induction i with
    | zero =>
      refine ⟨374,rootWord,by decide,.root,by decide,root_floor 3 (by decide),?_⟩
      rw [rootWord_render]
      exact root20_live
    | succ i ih =>
      obtain ⟨t,w,ht,hr,hu,hf,hrun⟩ := ih
      obtain ⟨turn,hs⟩ := scan_total3 w.rs hf w.mode (2*w.u-5) []
      have hf' : RunFloor 3 turn.rs := by
        rcases scan_residual 3 (2*w.u-5) w.mode [] w.rs turn hf hs with hh|⟨tail,_,_,he,_⟩
        · exact hh
        · exact False.elim (hc i w turn tail hr hf hs he)
      obtain ⟨v,hn,hvu,hvf⟩ := next_floor_of_scan 3 w turn (by decide) hu
        (floor_valid (by decide : 1≤3) hf) hs hf'
      obtain ⟨s,hpos,hsr⟩ := normalized_sound (next_sound w v hn).toNormalized
      exact ⟨t+s,v,by omega,.step hr hn,hvu,hvf,join0 hrun hsr⟩
  intro n
  obtain ⟨t,w,ht,_,_,_,hr⟩ := arbitrary n
  have hz : (zrun p t Agent31Pump.start).map project = some (rightBlank (render w)) :=
    (run_project p t Agent31Pump.start).trans hr
  cases h : zrun p t Agent31Pump.start with
  | none =>
    simp at hz
    obtain ⟨z,hz,_⟩ := hz
    rw [h] at hz <;> contradiction
  | some z =>
    have H := zrun_sound p m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms scan_residual
#print axioms scan_total3
#print axioms next_floor_of_scan
#print axioms reached_floor1
#print axioms unavailable_has_thin
#print axioms never_if_no_thin_hit
end BB6.Agent26F126MultiMarker
