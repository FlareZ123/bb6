import H1142RightCrossing

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-- A script may complete all requests, or an unfinished request can execute
at least k steps. This allows certificates that never return from an excursion. -/
inductive RPartial (k : Nat) : List Pair → List Bool → Prop where
  | nil (u) : RPartial k [] u
  | cons {a z : Q} {w : List Pair} {u v : List Bool} {n : Nat} :
      RExc a z u v n → RPartial k w v → RPartial k ((a,z)::w) u
  | openRun {a z : Q} {w : List Pair} {u : List Bool} :
      (∀ l : List Bool, ∃ t, run0 p k (cfg a (u.headD false::l) u.tail) = some t) →
      RPartial k ((a,z)::w) u

theorem RPartial.zero (w : List Pair) (u : List Bool) : RPartial 0 w u := by
  cases w with
  | nil => exact RPartial.nil u
  | cons az w =>
    rcases az with ⟨a,z⟩
    exact RPartial.openRun fun l => ⟨_,rfl⟩

theorem run0_prefix {n m : Nat} {s t : Z0} (h : n ≤ m) (hr : run0 p m s = some t) :
    ∃ u, run0 p n s = some u := by
  induction n generalizing m s with
  | zero => exact ⟨s,rfl⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      change (((p (s.q,s.l.headD false)).bind id).map (fun mv => move0 mv s)).bind (run0 p m) = some t at hr
      cases hs : (p (s.q,s.l.headD false)).bind id with
      | none => rw [hs] at hr; contradiction
      | some mv =>
        rw [hs] at hr
        obtain ⟨u,hu⟩ := ih (by omega : n ≤ m) hr
        refine ⟨u,?_⟩
        change (((p (s.q,s.l.headD false)).bind id).map (fun mv => move0 mv s)).bind (run0 p n) = some u
        rw [hs]; exact hu

/-- Each locally consistent cell raises the guaranteed safe pre by one,
even if its far script never completes. -/
theorem rplan_partial {k b c near far v} (h : RCellPlan b near far c v)
    {u : List Bool} (s : RPartial k far u) : RPartial (k+1) near (b::u) := by
  induction h generalizing u with
  | nil b => exact RPartial.nil _
  | @near b c a z near far m ha hp ih =>
    exact RPartial.cons ⟨by decide,fun l => step_far ha l u⟩ (ih s)
  | @far b c a z x y near far m ha hp ih =>
    cases s with
    | @cons _ _ _ _ mid nf he ht =>
      have hs := ih ht
      cases hs with
      | @cons _ _ _ _ mid2 ni hi hr =>
        exact RPartial.cons ⟨by omega,fun l => join0 (join0 (step_right_pad ha l u) (he.2 ((!b)::l))) (hi.2 l)⟩ hr
      | openRun hi =>
        -- The inner unfinished request is safe for k+1 steps, preceded by
        -- a nonempty return. Truncate the combined execution to k+1.
        apply RPartial.openRun
        intro l
        obtain ⟨t,ht⟩ := hi l
        have H := join0 (join0 (step_right_pad ha l u) (he.2 ((!b)::l))) ht
        exact run0_prefix (by omega : k+1 ≤ 1+nf+(k+1)) H
    | openRun he =>
      apply RPartial.openRun
      intro l
      obtain ⟨t,ht⟩ := he ((!b)::l)
      change ∃ t, run0 p (k+1) (cfg a (b::l) u) = some t
      simpa only [Nat.add_comm 1 k] using (show ∃ t, run0 p (1+k) (cfg a (b::l) u) = some t from
        ⟨t,join0 (step_right_pad ha l u) ht⟩)

/-- A language of finite crossing scripts can certify a blank ray by
coinduction in space: every member has a local plan whose far script is
again in the language. There is no termination or decreasing-size premise. -/
def BlankClosed (L : List Pair → Prop) : Prop :=
  ∀ near, L near → ∃ far c v, L far ∧ RCellPlan false near far c v

theorem blank_partial {L : List Pair → Prop} (hc : BlankClosed L)
    (k : Nat) (near : List Pair) (h : L near) (u : List Bool) :
    RPartial k near (List.replicate k false ++ u) := by
  induction k generalizing near with
  | zero => exact RPartial.zero _ _
  | succ k ih =>
    obtain ⟨far,c,v,hf,hp⟩ := hc near h
    have H := rplan_partial hp (ih far hf)
    simpa only [List.replicate_succ,List.cons_append] using H

/-- A finite nonblank pre may be handled by a separate chain of
crossing-language refinements. -/
def PrefixPlans : List Bool → List Pair → List Pair → Prop
  | [],near,far => near = far
  | b::u,near,far => ∃ mid c v, RCellPlan b near mid c v ∧ PrefixPlans u mid far

theorem prefix_partial {pre : List Bool} {near far : List Pair}
    (h : PrefixPlans pre near far) {k : Nat} {u : List Bool}
    (s : RPartial k far u) : RPartial (k+pre.length) near (pre++u) := by
  induction pre generalizing near with
  | nil => simp [PrefixPlans] at h; subst far; simpa using s
  | cons b bs ih =>
    obtain ⟨mid,c,v,hp,ht⟩ := h
    have H := rplan_partial hp (ih ht)
    simpa only [List.length_cons,Nat.add_assoc,List.cons_append] using H

#print axioms blank_partial
#print axioms prefix_partial
#print axioms rplan_partial
end BB6.Agent6H1142.Interaction
