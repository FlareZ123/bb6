import H1142RightDriver

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-- Dual to a left-stack FAR: summarize the *right* suffix by a reverse DFA.
The recursive call relation is an overapproximation of completed excursions;
no termination assumption is needed. A safe excursion may diverge, which is
also enough for source nonhalting. Different phases may use different DFAs. -/
structure RightSummary (D : Type) where
  root : Phase → D
  push : Phase → Bool → D → D
  blank : ∀ i, push i false (root i) = root i
  safe : Phase → Q → D → Prop
  ret : Phase → Q → D → Q → D → Prop
  transfer : Phase → D → D → Prop
  transfer_root : ∀ i, transfer i (root i) (root (nextPhase i))
  transfer_push : ∀ i b u v, transfer i u v →
    transfer i (push i b u) (push (nextPhase i) b v)
  defined : ∀ i q b u, safe i q (push i b u) → act q b ≠ none
  left_closed : ∀ i q b u z, safe i q (push i b u) → act q b = some (false,z) →
    ret i q (push i b u) z (push i (!b) u)
  right_closed : ∀ i q b u z, safe i q (push i b u) → act q b = some (true,z) →
    safe i z u ∧ ∀ a v, ret i z u a v →
      safe i a (push i (!b) v) ∧ ∀ c w, ret i a (push i (!b) v) c w →
        ret i q (push i b u) c w
  boundary : Phase → Q → D → Prop
  boundary_safe : ∀ i q t, boundary i q t → safe i q t
  boundary_closed : ∀ i q t z u, boundary i q t → ret i q t z u →
    z = (pairAt i).1 ∧ ∀ v, transfer i u v → boundary (nextPhase i) (pairAt i).2 v

def RightSummary.value {D : Type} (C : RightSummary D) (i : Phase) : List Bool → D
  | [] => C.root i
  | b::r => C.push i b (C.value i r)

theorem RightSummary.value_unfold {D : Type} (C : RightSummary D) (i : Phase) (r : List Bool) :
    C.value i r = C.push i (r.headD false) (C.value i r.tail) := by
  cases r with
  | nil => exact (C.blank i).symm
  | cons b r => rfl

theorem RightSummary.value_transfer {D : Type} (C : RightSummary D) (i : Phase) (r : List Bool) :
    C.transfer i (C.value i r) (C.value (nextPhase i) r) := by
  induction r with
  | nil => exact C.transfer_root i
  | cons b r ih => exact C.transfer_push i b _ _ ih

/-- The actual left stack retains pending callers. Every allowed abstract
return is required to satisfy its caller, including the periodic driver
boundary. This is a finite-control proof interface, not a bounded-stack test. -/
def RightSummary.good {D : Type} (C : RightSummary D) (i : Phase) : List Bool → Q → D → Prop
  | [],q,t => C.safe i q t ∧ ∀ z u, C.ret i q t z u →
      z = (pairAt i).1 ∧ ∀ v, C.transfer i u v → C.boundary (nextPhase i) (pairAt i).2 v
  | b::l,q,t => C.safe i q t ∧ ∀ z u, C.ret i q t z u → C.good i l z (C.push i b u)

theorem RightSummary.good_safe {D : Type} (C : RightSummary D) {i : Phase} {l : List Bool} {q : Q} {t : D}
    (h : C.good i l q t) : C.safe i q t := by
  cases l <;> exact h.1

theorem RightSummary.good_weaken {D : Type} (C : RightSummary D) {i : Phase} {l : List Bool} {q a : Q} {t v : D}
    (h : C.good i l q t) (hs : C.safe i a v)
    (hr : ∀ z u, C.ret i a v z u → C.ret i q t z u) : C.good i l a v := by
  cases l <;> exact ⟨hs, fun z u hret => h.2 z u (hr z u hret)⟩

theorem RightSummary.boundary_good {D : Type} (C : RightSummary D) {i : Phase} {q : Q} {t : D}
    (h : C.boundary i q t) : C.good i [] q t :=
  ⟨C.boundary_safe i q t h, fun z u => C.boundary_closed i q t z u h⟩

def RightSummary.safeState {D : Type} (C : RightSummary D) (s : RightState) : Prop :=
  C.good s.phase s.l s.q (C.value s.phase s.r)

theorem RightSummary.safe_step {D : Type} (C : RightSummary D) (s : RightState) (hs : C.safeState s) :
    ∃ t, rightStep s = some t ∧ C.safeState t := by
  rcases s with ⟨i,q,l,r⟩
  change C.good i l q (C.value i r) at hs
  rw [C.value_unfold i r] at hs
  let b := r.headD false
  let u := C.value i r.tail
  change C.good i l q (C.push i b u) at hs
  have hsafe := C.good_safe hs
  cases ha : act q b with
  | none => exact False.elim (C.defined i q b u hsafe ha)
  | some dz =>
    rcases dz with ⟨d,z⟩
    cases d with
    | true =>
      obtain ⟨hchild,hret⟩ := C.right_closed i q b u z hsafe ha
      refine ⟨⟨i,z,(!b)::l,r.tail⟩,?_,?_⟩
      · simp only [rightStep,b,ha]
      · change C.good i ((!b)::l) z u
        exact ⟨hchild,fun a v hr => C.good_weaken hs (hret a v hr).1 (hret a v hr).2⟩
    | false =>
      have hr := C.left_closed i q b u z hsafe ha
      cases l with
      | cons c l =>
        refine ⟨⟨i,z,l,c::(!b)::r.tail⟩,?_,?_⟩
        · simp only [rightStep,b,ha]
        · exact hs.2 z _ hr
      | nil =>
        obtain ⟨hz,hb⟩ := hs.2 z _ hr
        refine ⟨⟨nextPhase i,(pairAt i).2,[],(!b)::r.tail⟩,?_,?_⟩
        · simp only [rightStep,b,ha,hz,ite_true]
        · apply C.boundary_good
          exact hb _ (C.value_transfer i ((!b)::r.tail))

theorem RightSummary.survival {D : Type} (C : RightSummary D) (s : RightState) (hs : C.safeState s) :
    ∀ n, (rightRun n s).isSome = true := by
  intro n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t,ht,hts⟩ := C.safe_step s hs
    simpa only [rightRun,ht,Option.bind_some] using ih t hts

#print axioms RightSummary.safe_step
#print axioms RightSummary.survival
end BB6.Agent6H1142.Interaction
