import H1142RightDriver

set_option maxHeartbeats 0
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

abbrev Node (D : Type) := Option (Phase × D × Q)
def node {D : Type} (i : Phase) (d : D) (q : Q) : Node D := some (i,d,q)

/-- A backward finite automaton for the exact right driver. The left-stack
    summary is phase-local; its empty value is distinguished at boundary
    moves, and no reachability assumption about a nonempty summary is needed.
    All possible predecessor summaries are included in interior left rules. -/
structure RightFAR (D : Type) where
  start : Phase → D
  push : Phase → D → Bool → D
  edge : Bool → Node D → Node D → Prop
  zero : Node D → Prop
  stop_zero : zero none
  stop_loop : ∀ b, edge b none none
  zero_equiv : ∀ s, zero s ↔ ∃ t, edge false s t ∧ zero t
  undefined_bad : ∀ i d q b, act q b = none → edge b (node i d q) none
  right_closed : ∀ i d q b z, act q b = some (true,z) →
    edge b (node i d q) (node i (push i d (!b)) z)
  left_closed : ∀ i d e q b c z v t, act q b = some (false,z) →
    push i d c = e → edge c (node i d z) v → edge (!b) v t → edge b (node i e q) t
  wrong_boundary : ∀ i q b z, act q b = some (false,z) → z ≠ (pairAt i).1 →
    edge b (node i (start i) q) none
  boundary_closed : ∀ i q b z t, act q b = some (false,z) → z = (pairAt i).1 →
    edge (!b) (node (nextPhase i) (start (nextPhase i)) (pairAt i).2) t →
    edge b (node i (start i) q) t

def RightFAR.leftVal {D : Type} (C : RightFAR D) (i : Phase) : List Bool → D
  | [] => C.start i
  | b::l => C.push i (C.leftVal i l) b

def RightFAR.bad {D : Type} (C : RightFAR D) : List Bool → Node D → Prop
  | [],s => C.zero s
  | b::r,s => ∃ t, C.edge b s t ∧ C.bad r t

theorem RightFAR.bad_unfold {D : Type} (C : RightFAR D) (r : List Bool) (s : Node D) :
    C.bad r s ↔ ∃ t, C.edge (r.headD false) s t ∧ C.bad r.tail t := by
  cases r with
  | nil => exact C.zero_equiv s
  | cons b r => rfl

theorem RightFAR.stop_bad {D : Type} (C : RightFAR D) (r : List Bool) : C.bad r none := by
  induction r with
  | nil => exact C.stop_zero
  | cons b r ih => exact ⟨none,C.stop_loop b,ih⟩

def RightFAR.safe {D : Type} (C : RightFAR D) (s : RightState) : Prop :=
  ¬ C.bad s.r (node s.phase (C.leftVal s.phase s.l) s.q)

/-- Backward closure excludes both the F1 query and wrong boundary returns.
    A left summary may merge empty and nonempty stacks, but both applicable
    rules must then hold. This makes the theorem valid for arbitrary DFAs. -/
theorem RightFAR.safe_step {D : Type} (C : RightFAR D) (s : RightState)
    (hs : C.safe s) : ∃ t, rightStep s = some t ∧ C.safe t := by
  rcases s with ⟨i,q,l,r⟩
  change ¬ C.bad r (node i (C.leftVal i l) q) at hs
  let b := r.headD false
  cases ha : act q b with
  | none =>
    exfalso
    exact hs ((C.bad_unfold r _).2 ⟨none,C.undefined_bad i _ q b ha,C.stop_bad r.tail⟩)
  | some dz =>
    rcases dz with ⟨d,z⟩
    cases d with
    | true =>
      refine ⟨⟨i,z,(!b)::l,r.tail⟩,?_,?_⟩
      · simp only [rightStep,b,ha]
      · intro ht
        exact hs ((C.bad_unfold r _).2 ⟨_,C.right_closed i _ q b z ha,ht⟩)
    | false =>
      cases l with
      | cons c l =>
        refine ⟨⟨i,z,l,c::(!b)::r.tail⟩,?_,?_⟩
        · simp only [rightStep,b,ha]
        · intro ht
          change ∃ v, C.edge c (node i (C.leftVal i l) z) v ∧
            ∃ w, C.edge (!b) v w ∧ C.bad r.tail w at ht
          obtain ⟨v,hv,w,hw,hr⟩ := ht
          exact hs ((C.bad_unfold r _).2 ⟨w,C.left_closed i _ _ q b c z v w ha rfl hv hw,hr⟩)
      | nil =>
        by_cases hb : z=(pairAt i).1
        · refine ⟨⟨nextPhase i,(pairAt i).2,[],(!b)::r.tail⟩,?_,?_⟩
          · simp only [rightStep,b,ha,hb,ite_true]
          · intro ht
            change ∃ t, C.edge (!b) (node (nextPhase i) (C.start (nextPhase i)) (pairAt i).2) t ∧ C.bad r.tail t at ht
            obtain ⟨t,he,hr⟩ := ht
            exact hs ((C.bad_unfold r _).2 ⟨t,C.boundary_closed i q b z t ha hb he,hr⟩)
        · exfalso
          exact hs ((C.bad_unfold r _).2 ⟨none,C.wrong_boundary i q b z ha hb,C.stop_bad r.tail⟩)

theorem RightFAR.survival {D : Type} (C : RightFAR D) (s : RightState) (hs : C.safe s) :
    ∀ n, (rightRun n s).isSome = true := by
  intro n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t,ht,hSafe⟩ := C.safe_step s hs
    simpa only [rightRun,ht,Option.bind_some] using ih t hSafe

#print axioms RightFAR.safe_step
#print axioms RightFAR.survival
end BB6.Agent6H1142.Interaction
