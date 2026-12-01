import F126RunTotal
import F126ShallowSafety

namespace BB6.Agent26F126ShallowClosure
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126LeftPass BB6.Agent26F126RunModel
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunOrbit
open BB6.Agent26F126Normalized BB6.Agent26F126FreshBlocks BB6Coverage.Agent50Zipper
open BB6.Agent26F126ShallowSafety (Post marked scan_long rank_zero_available protected_hit hit_tip hit_one1 hit_one3)
open BB6.Agent26F126RunTotal

def Safe (w : Word) : Prop :=
  Long w.rs ∨ ∃ p x rs, w=marked w.u p x rs ∧ p.good ∧ 3+p.rank≤x ∧ Long rs

theorem root_safe : Safe rootWord := by
  left
  intro gx hg
  simp [rootWord] at hg
  subst gx
  decide

theorem safe_valid {w : Word} (h : Safe w) : Valid w.rs := by
  rcases h with hl|⟨p,x,rs,he,hp,hx,hl⟩
  · exact long_valid hl
  · rw [he]
    intro gx hg
    cases p <;> simp [marked,Post.runs] at hg
    all_goals
      rcases hg with rfl|hg
      · simp [Post.good] at hp
        first | exact ⟨by simp,by simp at * <;> omega⟩ | exact ⟨by simp,by simp at * <;> omega⟩
      · first
        | exact long_valid hl gx hg
        | rcases hg with rfl|hg
          · exact ⟨by simp,by simp at * <;> omega⟩
          · exact long_valid hl gx hg

/-- Even a deep F1 hit cannot fail on the step that first creates the
damage: every safe word admits a completed normalized section. -/
theorem safe_total (w : Word) (hu : 12≤w.u) (h : Safe w) :
    ∃ v, next w=some v := by
  have hv := safe_valid h
  rcases h with hl|⟨p,x,rs,he,hp,hx,hl⟩
  · obtain ⟨t,ht⟩ := scan_long w.rs hl w.mode (2*w.u-5) []
    exact (scan_iff_next w hu hv).mp ⟨t,ht⟩
  · by_cases hr : p.rank=0
    · obtain ⟨t,ht⟩ := rank_zero_available p x (2*w.u-5) rs hp hr (by omega) hl
      apply (scan_iff_next w hu hv).mp
      refine ⟨t,?_⟩
      rw [he]
      exact ht
    · obtain ⟨u',p',hn,_,_,_,_⟩ := protected_hit w.u x p rs hu hp (by omega) hx
      exact ⟨marked u' p' (x-1) rs,by rw [he]; exact hn⟩

/-- A scan that stops at blank or a wide gap, after crossing any number
of sufficiently long short-gap atoms. The unprocessed suffix is long;
crossed blocks themselves need not have length six. -/
inductive CleanStop : Bool → Runs → Prop where
  | blank (m : Bool) : CleanStop m []
  | wide (m : Bool) (g x : Nat) (rs : Runs) (hg : 4≤g) (hx : 6≤x)
      (hl : Long rs) : CleanStop m ((g,x)::rs)
  | cross (m : Bool) (g x : Nat) (rs : Runs) (a : Gap)
      (hg : ¬4≤g) (hf : ¬(m && g==1)=true) (ha : pick m g=some a)
      (hx : need a≤x) (h : CleanStop (!((x-need a)%2==1)) rs) :
      CleanStop m ((g,x)::rs)

theorem clean_scan {m : Bool} {rs : Runs} (h : CleanStop m rs)
    (n : Nat) (ns : List Nat) : ∃ t, scan m n ns rs=some t ∧ Long t.rs := by
  induction h generalizing n ns with
  | blank m => exact ⟨_,rfl,by simp [Long]⟩
  | wide m g x rs hg hx hl =>
    refine ⟨wideTurn m n ns g x rs,by simp [scan,hg],?_⟩
    unfold wideTurn
    split
    · exact hl
    · intro gx hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl|hm
      · exact ⟨by omega,hx⟩
      · exact hl gx hm
  | cross m g x rs a hg hf ha hx h ih =>
    obtain ⟨t,ht,hl⟩ := ih (2*((x-need a)/2)+a.base) (a.extra++n::ns)
    exact ⟨t,by simpa [scan,hg,hf,ha,hx] using ht,hl⟩

theorem next_clean_of_scan (w : Word) (t : Turn) (hu : 12≤w.u) (hv : Valid w.rs)
    (hs : scan w.mode (2*w.u-5) [] w.rs=some t) (hl : Long t.rs) :
    ∃ v, next w=some v ∧ 12≤v.u ∧ Long v.rs := by
  obtain ⟨v,hvnext,hu',hv'⟩ := next_of_scan w t hu hv hs
  have hrdy := scan_ready w.mode (2*w.u-5) [] w.rs t hv hs
  have hleft := scan_sound w.mode (2*w.u-5) [] w.rs t hs
  have ha := left_atoms hleft (by intro n hn; simp at hn; omega)
  obtain ⟨pre,hpre,hprel,_⟩ := right_prefix t.phase t.buf t.y t.rs hrdy.1 ha
  have hpos : 0<t.y := by cases hm : t.phase <;> simp [hm] at hrdy <;> omega
  let z := right t.phase t.buf t.y t.rs
  have hz : Long z.2 := by
    change Long (right t.phase t.buf t.y t.rs).2
    rw [hpre]
    intro gx hg
    simp only [List.mem_append] at hg
    rcases hg with hg|hg
    · exact hprel gx hg
    · exact hl gx hg
  have ho : ordinary w=some z := by simp [ordinary,hs,hpos,z]
  refine ⟨v,hvnext,hu',?_⟩
  unfold next at hvnext
  split at hvnext
  next hw =>
    rw [ho] at hvnext
    simp only at hvnext
    split at hvnext
    next hy =>
      split at hvnext
      next he => simp at hvnext
      next g x rs he =>
        split at hvnext
        next hg =>
          have heq := Option.some.inj hvnext
          subst v
          rw [he] at hz
          intro gx hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl|hmem
          · exact ⟨by omega,(hz (g,x) (by simp)).2⟩
          · exact hz gx (by simp [hmem])
        next hg => simp at hvnext
    next hy =>
      split at hvnext
      next hg =>
        have heq := Option.some.inj hvnext
        subst v
        exact hz
      next hg => simp at hvnext
  next hw => simp at hvnext

theorem clean_stop_preserves (w : Word) (hu : 12≤w.u) (hv : Valid w.rs)
    (h : CleanStop w.mode w.rs) :
    ∃ v, next w=some v ∧ 12≤v.u ∧ Safe v := by
  obtain ⟨t,ht,hl⟩ := clean_scan h (2*w.u-5) []
  obtain ⟨v,hn,hu',hl'⟩ := next_clean_of_scan w t hu hv ht hl
  exact ⟨v,hn,hu',Or.inl hl'⟩

/-- A shallow F1 hit on a fresh long target. These are precisely the six
possible scan prefixes with zero or one preceding crossing. -/
inductive FreshHit : Word → Prop where
  | tip (u x : Nat) (rs : Runs) (hx : 6≤x) (hl : Long rs) :
      FreshHit ⟨u,true,(1,x)::rs⟩
  | a1 (u a x : Nat) (rs : Runs) (ha : 3≤a) (hp : a%2=1) (hx : 6≤x) (hl : Long rs) :
      FreshHit ⟨u,false,(1,a)::(1,x)::rs⟩
  | a2 (u a x : Nat) (rs : Runs) (ha : 4≤a) (hp : a%2=0) (hx : 6≤x) (hl : Long rs) :
      FreshHit ⟨u,false,(2,a)::(1,x)::rs⟩
  | a3 (u a x : Nat) (rs : Runs) (ha : 2≤a) (hp : a%2=0) (hx : 6≤x) (hl : Long rs) :
      FreshHit ⟨u,false,(3,a)::(1,x)::rs⟩
  | f2 (u a x : Nat) (rs : Runs) (ha : 4≤a) (hp : a%2=0) (hx : 6≤x) (hl : Long rs) :
      FreshHit ⟨u,true,(2,a)::(1,x)::rs⟩
  | f3 (u a x : Nat) (rs : Runs) (ha : 2≤a) (hp : a%2=0) (hx : 6≤x) (hl : Long rs) :
      FreshHit ⟨u,true,(3,a)::(1,x)::rs⟩

private theorem hit_a2 (u a x : Nat) (rs : Runs) (hu : 12≤u) (ha : 4≤a)
    (he : a%2=0) (hx : 6≤x) :
    next ⟨u,false,(2,a)::(1,x)::rs⟩ =
      some (marked (u+a/2+3) (.tip true) (x-1) rs) := by
  have hp : (a-4)%2=0 := by omega
  have hb : 2*((a-4)/2)+3=a-1 := by omega
  have hy : 2*u-5+(a-1+3+4)=2*u+a+1 := by omega
  have hm : (2*u+a+1)%2=1 := by omega
  have hc : (2*u+a+1+5)/2=u+a/2+3 := by omega
  simp [next,ordinary,marked,Post.mode,Post.runs,proper,scan,pick,need,Gap.base,Gap.extra,
    right,tip,coordinate,hu,show 0<a by omega,ha,show 2≤x by omega,
    show 0<x-1 by omega,hp,hb,hy,show 2*u+a+1≠3 by omega,
    show 2*u-4+2≤2*u+a+1 by omega,hm,hc]

private theorem hit_f2 (u a x : Nat) (rs : Runs) (hu : 12≤u) (ha : 4≤a)
    (he : a%2=0) (hx : 6≤x) :
    next ⟨u,true,(2,a)::(1,x)::rs⟩ =
      some ⟨3*(u/2),false,(1+2*(u%2),a+5)::(1,x-1)::rs⟩ := by
  have hp : (a-4)%2=0 := by omega
  have hb : 2*((a-4)/2)+5=a+1 := by omega
  simp [next,ordinary,proper,scan,pick,need,Gap.base,Gap.extra,right,
    hu,show 0<a by omega,ha,show 2≤x by omega,hp,hb,
    show 2*u-5≠2 by omega,show 2*u-5-2=2*u-7 by omega,
    show a+1+3+1=a+5 by omega]

private theorem hit_f3 (u a x : Nat) (rs : Runs) (hu : 12≤u) (ha : 2≤a)
    (he : a%2=0) (hx : 6≤x) :
    next ⟨u,true,(3,a)::(1,x)::rs⟩ =
      some ⟨3*(u/2),false,(1+2*(u%2),a+6)::(1,x-1)::rs⟩ := by
  have hp : (a-2)%2=0 := by omega
  have hb : 2*((a-2)/2)+4=a+2 := by omega
  simp [next,ordinary,proper,scan,pick,need,Gap.base,Gap.extra,right,
    hu,show 0<a by omega,ha,show 2≤x by omega,hp,hb,
    show 2*u-5≠2 by omega,show 2*u-5-2=2*u-7 by omega,
    show a+2+3+1=a+6 by omega]

private theorem post_rank_le_two (p : Post) : p.rank≤2 := by
  cases p with
  | tip m => cases m <;> decide
  | one1 a => change (if a%2=1 then 2 else 0)≤2; split <;> decide
  | one3 a => change (if a%2=0 then 1 else 0)≤2; split <;> decide

private theorem safe_marked (u x : Nat) (p : Post) (rs : Runs)
    (hp : p.good) (hx : 3+p.rank≤x) (hl : Long rs) : Safe (marked u p x rs) := by
  exact Or.inr ⟨p,x,rs,rfl,hp,hx,hl⟩

/-- A fresh shallow hit preserves the safety budget, irrespective of the
actual forced reset bit. -/
theorem fresh_hit_preserves (w : Word) (hu : 12≤w.u) (h : FreshHit w) :
    ∃ v, next w=some v ∧ 12≤v.u ∧ Safe v := by
  cases h with
  | tip u x rs hx hl =>
    change 12≤u at hu
    exact ⟨_,hit_tip u x rs hu (by omega),by change 12≤u+1; omega,
      safe_marked _ _ (.tip false) rs trivial (by simp [Post.rank]; omega) hl⟩
  | a1 u a x rs ha hp hx hl =>
    change 12≤u at hu
    refine ⟨_,hit_one1 u a x rs hu ha hp (by omega),by change 12≤3*(u/2); omega,?_⟩
    -- The emitted gap depends on the OLD head, not the updated one.
    by_cases hbit : u%2=0
    · simpa [marked,Post.mode,Post.runs,hbit] using
        safe_marked (3*(u/2)) (x-1) (.one1 (a+5)) rs (by change 6≤a+5; omega)
          (by have hh := post_rank_le_two (.one1 (a+5)); omega) hl
    · have hbit' : u%2=1 := by omega
      simpa [marked,Post.mode,Post.runs,hbit'] using
        safe_marked (3*(u/2)) (x-1) (.one3 (a+5)) rs (by change 6≤a+5; omega)
          (by have hh := post_rank_le_two (.one3 (a+5)); omega) hl
  | a2 u a x rs ha hp hx hl =>
    change 12≤u at hu
    exact ⟨_,hit_a2 u a x rs hu ha hp hx,by change 12≤u+a/2+3; omega,
      safe_marked _ _ (.tip true) rs trivial (by simp [Post.rank]; omega) hl⟩
  | a3 u a x rs ha hp hx hl =>
    change 12≤u at hu
    have hh := BB6.Agent26F126ShallowSafety.hit_one3 u a x rs hu ha hp (by omega)
    exact ⟨_,hh,by change 12≤u+a/2+3; omega,
      safe_marked _ _ (.tip false) rs trivial (by simp [Post.rank]; omega) hl⟩
  | f2 u a x rs ha hp hx hl =>
    change 12≤u at hu
    refine ⟨_,hit_f2 u a x rs hu ha hp hx,by change 12≤3*(u/2); omega,?_⟩
    by_cases hbit : u%2=0
    · simpa [marked,Post.mode,Post.runs,hbit] using
        safe_marked (3*(u/2)) (x-1) (.one1 (a+5)) rs (by change 6≤a+5; omega)
          (by have hh := post_rank_le_two (.one1 (a+5)); omega) hl
    · have hbit' : u%2=1 := by omega
      simpa [marked,Post.mode,Post.runs,hbit'] using
        safe_marked (3*(u/2)) (x-1) (.one3 (a+5)) rs (by change 6≤a+5; omega)
          (by have hh := post_rank_le_two (.one3 (a+5)); omega) hl
  | f3 u a x rs ha hp hx hl =>
    change 12≤u at hu
    refine ⟨_,hit_f3 u a x rs hu ha hp hx,by change 12≤3*(u/2); omega,?_⟩
    by_cases hbit : u%2=0
    · simpa [marked,Post.mode,Post.runs,hbit] using
        safe_marked (3*(u/2)) (x-1) (.one1 (a+6)) rs (by change 6≤a+6; omega)
          (by have hh := post_rank_le_two (.one1 (a+6)); omega) hl
    · have hbit' : u%2=1 := by omega
      simpa [marked,Post.mode,Post.runs,hbit'] using
        safe_marked (3*(u/2)) (x-1) (.one3 (a+6)) rs (by change 6≤a+6; omega)
          (by have hh := post_rank_le_two (.one3 (a+6)); omega) hl

/-- The remaining global obligation: every reached safe word must stop
cleanly, shorten a fresh shallow target, or continue an active protected
marker of positive rank. All such steps preserve Safe. -/
def Allowed (w : Word) : Prop :=
  CleanStop w.mode w.rs ∨ FreshHit w ∨
    ∃ p x rs, w=marked w.u p x rs ∧ p.good ∧ 0<p.rank ∧ 3+p.rank≤x ∧ Long rs

theorem allowed_preserves (w : Word) (hu : 12≤w.u) (h : Safe w) (ha : Allowed w) :
    ∃ v, next w=some v ∧ 12≤v.u ∧ Safe v := by
  rcases ha with hc|hf|⟨p,x,rs,he,hp,hr,hx,hl⟩
  · exact clean_stop_preserves w hu (safe_valid h) hc
  · exact fresh_hit_preserves w hu hf
  · obtain ⟨u',p',hn,hu',hp',hx',_⟩ := protected_hit w.u x p rs hu hp hr hx
    exact ⟨_,by rw [he]; exact hn,hu',safe_marked u' (x-1) p' rs hp' hx' hl⟩

/-- Actual deterministic compact reachability, without any extra guard. -/
inductive CompactReach : Nat → Word → Prop where
  | root : CompactReach 0 rootWord
  | step {i : Nat} {w v : Word} (h : CompactReach i w) (hs : next w=some v) :
      CompactReach (i+1) v

/-- It is enough to exclude a deep F1 hit from reached safe words. The
hypothesis is expressed by the exact three allowed local alternatives.
The proof produces unbounded original-machine runs, not merely abstract
walks or extrapolated simulations. -/
theorem never_if_allowed
    (hc : ∀ i w, CompactReach i w → Safe w → Allowed w)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ i, ∃ t w, i≤t ∧ CompactReach i w ∧ 12≤w.u ∧ Safe w ∧
      run0 p t ⟨0,[],[]⟩=some (rightBlank (render w)) := by
    intro i
    induction i with
    | zero =>
      refine ⟨374,rootWord,by decide,.root,by decide,root_safe,?_⟩
      rw [rootWord_render]
      exact root20_live
    | succ i ih =>
      obtain ⟨t,w,ht,hr,hu,hSafe,hrun⟩ := ih
      obtain ⟨v,hnext,hvu,hvs⟩ := allowed_preserves w hu hSafe (hc i w hr hSafe)
      obtain ⟨s,hs,hsr⟩ := normalized_sound (next_sound w v hnext).toNormalized
      exact ⟨t+s,v,by omega,.step hr hnext,hvu,hvs,join0 hrun hsr⟩
  intro n
  obtain ⟨t,w,ht,_,_,_,hr⟩ := arbitrary n
  have hz : (zrun p t Agent31Pump.start).map project = some (rightBlank (render w)) :=
    (run_project p t Agent31Pump.start).trans hr
  cases h : zrun p t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never_if_allowed

#print axioms safe_total
#print axioms clean_stop_preserves
#print axioms fresh_hit_preserves
#print axioms allowed_preserves
end BB6.Agent26F126ShallowClosure
