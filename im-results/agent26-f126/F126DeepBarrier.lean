import F126ShallowClosure

namespace BB6.Agent26F126DeepBarrier
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126LeftPass BB6.Agent26F126RunModel
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunOrbit
open BB6.Agent26F126Normalized BB6.Agent26F126FreshBlocks BB6Coverage.Agent50Zipper
open BB6.Agent26F126RunTotal BB6.Agent26F126ShallowClosure
open BB6.Agent26F126ShallowSafety (Post marked)

/-- A marked target of length x lies beyond a four-zero barrier. Its
first prefix run has length six and its incoming gap is one or three. -/
def barrierWord (u g a x : Nat) (rs : Runs) : Word :=
  ⟨u,false,(g,6)::(4,a)::(1,x)::rs⟩

/-- Two-cross F1 buffer [old,2,6,a] (oldest first) creates precisely
the barrier family. The scan premise refers to the actual compact scan. -/
theorem emit_barrier (w : Word) (a x : Nat) (rs : Runs)
    (hu : 12≤w.u) (hv : Valid w.rs) (hx : 2≤x)
    (hs : scan w.mode (2*w.u-5) [] w.rs =
      some ⟨false,[a,6,2,2*w.u-5],3,(1,x-1)::rs⟩) :
    next w=some (barrierWord (3*(w.u/2)) (1+2*(w.u%2)) (a+4) (x-1) rs) := by
  simp [next,ordinary,hs,valid_proper hv,hu,right,barrierWord,
    show 2*w.u-5≠2 by omega,show 2*w.u-5-2=2*w.u-7 by omega,
    show a+3+1=a+4 by omega]

/-- Two-cross F1 buffer [old,6,2,a] creates just one protected prefix. -/
theorem emit_collapsed (w : Word) (a x : Nat) (rs : Runs)
    (hu : 12≤w.u) (hv : Valid w.rs) (hx : 2≤x)
    (hs : scan w.mode (2*w.u-5) [] w.rs =
      some ⟨false,[a,2,6,2*w.u-5],3,(1,x-1)::rs⟩) :
    next w=some ⟨3*(w.u/2),false,(1+2*(w.u%2),a+14)::(1,x-1)::rs⟩ := by
  simp [next,ordinary,hs,valid_proper hv,hu,right,
    show 2*w.u-5≠2 by omega,show 2*w.u-5-2=2*w.u-7 by omega,
    show 6+(a+3+4)+1=a+14 by omega]

/-- A gap-three front restores the barrier, increasing its second block
by six while leaving the marked length x entirely unchanged. -/
theorem barrier_three (u a x : Nat) (rs : Runs) (hu : 12≤u) :
    next (barrierWord u 3 a x rs)=
      some (barrierWord (3*(u/2)) (1+2*(u%2)) (a+6) x rs) := by
  simp [next,ordinary,barrierWord,proper,scan,pick,need,Gap.base,Gap.extra,
    wideTurn,turnBuf,turnSize,right,hu,
    show 2*u-5≠2 by omega,show 2*u-5-2=2*u-7 by omega,
    show 0<5+a by omega,show 5+a+1=a+6 by omega]

/-- A gap-one front collapses the barrier, reducing to the existing
shallow protected-marker family, again with no shortening of x. -/
theorem barrier_one (u a x : Nat) (rs : Runs) (hu : 12≤u) :
    next (barrierWord u 1 a x rs)=
      some ⟨3*(u/2),false,(1+2*(u%2),a+14)::(1,x)::rs⟩ := by
  simp [next,ordinary,barrierWord,proper,scan,pick,need,Gap.base,Gap.extra,
    wideTurn,turnBuf,turnSize,right,hu,
    show 2*u-5≠2 by omega,show 2*u-5-2=2*u-7 by omega,
    show 0<6+a by omega,show 0<a+14 by omega,show 7+(6+a)+1=a+14 by omega]

theorem reset_prefix_safe (v b a x : Nat) (rs : Runs)
    (hb : b=1 ∨ b=3) (ha : 6≤a) (hx : 5≤x) (hl : Long rs) :
    Safe ⟨v,false,(b,a)::(1,x)::rs⟩ := by
  rcases hb with rfl|rfl
  · refine Or.inr ⟨.one1 a,x,rs,rfl,ha,?_,hl⟩
    change 3+(if a%2=1 then 2 else 0)≤x
    split <;> omega
  · refine Or.inr ⟨.one3 a,x,rs,rfl,ha,?_,hl⟩
    change 3+(if a%2=0 then 1 else 0)≤x
    split <;> omega

/-- No bound on the number of postponement sections is needed. An infinite
gap-three sequence is safe as well: x is unchanged at each step. -/
def Barrier (w : Word) : Prop :=
  ∃ g a x rs, w=barrierWord w.u g a x rs ∧
    (g=1 ∨ g=3) ∧ 6≤a ∧ 5≤x ∧ Long rs

def DeepSafe (w : Word) : Prop := Safe w ∨ Barrier w

theorem barrier_preserves (w : Word) (hu : 12≤w.u) (h : Barrier w) :
    ∃ v, next w=some v ∧ 12≤v.u ∧ DeepSafe v := by
  obtain ⟨g,a,x,rs,he,hg,ha,hx,hl⟩ := h
  have hb : 1+2*(w.u%2)=1 ∨ 1+2*(w.u%2)=3 := by omega
  rcases hg with rfl|rfl
  · have hn := barrier_one w.u a x rs hu
    rw [←he] at hn
    refine ⟨_,hn,by change 12≤3*(w.u/2); omega,Or.inl ?_⟩
    exact reset_prefix_safe _ _ _ _ _ hb (by omega) hx hl
  · have hn := barrier_three w.u a x rs hu
    rw [←he] at hn
    refine ⟨_,hn,by change 12≤3*(w.u/2); omega,Or.inr ?_⟩
    exact ⟨1+2*(w.u%2),a+6,x,rs,rfl,hb,by omega,hx,hl⟩

/-- Fresh F1 turns with either of the two exact buffer shapes. A previously
shortened target is not accepted by this constructor unless it is long
enough to begin a new safety budget. -/
inductive FreshDeep (w : Word) : Prop where
  | barrier (a x : Nat) (rs : Runs) (ha : 2≤a) (hx : 6≤x) (hl : Long rs)
      (hs : scan w.mode (2*w.u-5) [] w.rs =
        some ⟨false,[a,6,2,2*w.u-5],3,(1,x-1)::rs⟩) : FreshDeep w
  | collapsed (a x : Nat) (rs : Runs) (hx : 6≤x) (hl : Long rs)
      (hs : scan w.mode (2*w.u-5) [] w.rs =
        some ⟨false,[a,2,6,2*w.u-5],3,(1,x-1)::rs⟩) : FreshDeep w

theorem fresh_deep_preserves (w : Word) (hu : 12≤w.u) (hv : Valid w.rs)
    (h : FreshDeep w) :
    ∃ v, next w=some v ∧ 12≤v.u ∧ DeepSafe v := by
  have hb : 1+2*(w.u%2)=1 ∨ 1+2*(w.u%2)=3 := by omega
  cases h with
  | barrier a x rs ha hx hl hs =>
    have hn := emit_barrier w a x rs hu hv (by omega) hs
    refine ⟨_,hn,by change 12≤3*(w.u/2); omega,Or.inr ?_⟩
    exact ⟨1+2*(w.u%2),a+4,x-1,rs,rfl,hb,by omega,by omega,hl⟩
  | collapsed a x rs hx hl hs =>
    have hn := emit_collapsed w a x rs hu hv (by omega) hs
    refine ⟨_,hn,by change 12≤3*(w.u/2); omega,Or.inl ?_⟩
    exact reset_prefix_safe _ _ _ _ _ hb (by omega) (by omega) hl

/-- This extends the prior source criterion: a protected barrier needs no
extra global assumption; only ordinary Safe configurations must be
classified as clean, shallow, or one of the two exact deep buffers. -/
theorem never_if_deep_allowed
    (hc : ∀ i w, CompactReach i w → Safe w → Allowed w ∨ FreshDeep w)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ i, ∃ t w, i≤t ∧ CompactReach i w ∧ 12≤w.u ∧ DeepSafe w ∧
      run0 p t ⟨0,[],[]⟩=some (rightBlank (render w)) := by
    intro i
    induction i with
    | zero =>
      refine ⟨374,rootWord,by decide,.root,by decide,Or.inl root_safe,?_⟩
      rw [rootWord_render]
      exact root20_live
    | succ i ih =>
      obtain ⟨t,w,ht,hr,hu,hSafe,hrun⟩ := ih
      have step : ∃ v, next w=some v ∧ 12≤v.u ∧ DeepSafe v := by
        rcases hSafe with hs|hb
        · rcases hc i w hr hs with ha|hd
          · obtain ⟨v,hn,hv,hvs⟩ := allowed_preserves w hu hs ha
            exact ⟨v,hn,hv,Or.inl hvs⟩
          · exact fresh_deep_preserves w hu (safe_valid hs) hd
        · exact barrier_preserves w hu hb
      obtain ⟨v,hn,hvu,hvs⟩ := step
      obtain ⟨s,hs,hsr⟩ := normalized_sound (next_sound w v hn).toNormalized
      exact ⟨t+s,v,by omega,.step hr hn,hvu,hvs,join0 hrun hsr⟩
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

#print axioms emit_barrier
#print axioms emit_collapsed
#print axioms barrier_three
#print axioms barrier_one
#print axioms reset_prefix_safe
#print axioms barrier_preserves
#print axioms fresh_deep_preserves
#print axioms never_if_deep_allowed
end BB6.Agent26F126DeepBarrier
