import Box27OrbitTree
import Box27LiteralBank

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent49.Box27Residual
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent13.Box17 (Witness slot slots_complete ordinaryExcept ordinaryExcept_sound haltBound leafCheck)
open BB6.Agent49.Box27Slice (Good)
open BB6.Agent49.Box27OrbitTree (Tree audit)

/-- The only weight-sensitive term of the terminal checker is its bound on
    the exact possible initial blank delays. No tape or automata replay is
    needed when raising a previously checked score threshold. -/
theorem haltBound_mono {B C : Nat} (hBC : B ≤ C)
    (p : PartialMachine) (n : Nat) (h : haltBound p n B = true) :
    haltBound p n C = true := by
  simp only [haltBound, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, List.all_eq_true.mpr ?_⟩
  intro d hd
  have hdB : d+n+1 ≤ B := of_decide_eq_true (List.all_eq_true.mp h.2 d hd)
  exact decide_eq_true (Nat.le_trans hdB hBC)

theorem leafCheck_mono {B C : Nat} (hBC : B ≤ C)
    (known : Array PartialMachine) (p : PartialMachine) (w : Witness)
    (h : leafCheck B known p w = true) : leafCheck C known p w = true := by
  cases w with
  | halt n => exact haltBound_mono hBC p n h
  | cycle entry period right boundary => exact h
  | last i n =>
    simp only [leafCheck, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, haltBound_mono hBC _ _ h.2⟩
  | cert i => exact h

/-- A checked tree remains checked at every larger weight. Certificate rows
    are compared literally; their proofs may be supplied at the larger score.
    In particular a residual literal need not satisfy the small finite-leaf
    bound used to audit the rest of the tree. -/
theorem audit_mono {B C : Nat} (hBC : B ≤ C)
    (known : Array PartialMachine) (fuel : Nat) (p : PartialMachine) (t : Tree)
    (h : audit B known fuel p t = true) : audit C known fuel p t = true := by
  induction fuel generalizing p t with
  | zero =>
    cases t with
    | terminal w => exact leafCheck_mono hBC known p w h
    | automata c => exact h
    | branch s kids | orbit s kids => simp [audit] at h
  | succ fuel ih =>
    cases t with
    | terminal w => exact leafCheck_mono hBC known p w h
    | automata c => exact h
    | branch s kids =>
      simp only [audit, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, List.all_eq_true.mpr ?_⟩
      intro e he
      rcases e with ⟨v,u⟩
      exact ih _ _ (List.all_eq_true.mp h.2 (v,u) he)
    | orbit s kids =>
      simp only [audit, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, List.all_eq_true.mpr ?_⟩
      intro e he
      rcases e with ⟨v,u⟩
      exact ih _ _ (List.all_eq_true.mp h.2 (v,u) he)

/-- The literal obtained by assigning halt to every as-yet unknown slot. -/
def haltDefault (p : PartialMachine) : Machine := fun s => (p s).getD none

theorem haltDefault_compatible (p : PartialMachine) : compatible p (haltDefault p) := by
  intro s t h
  simp [haltDefault,h]

/-- In a one-hole ordinary cylinder only its halt-default completion can halt.
    Every other completion has twelve ordinary transitions. This is the local
    Box17-source equivalent of the hard-root one-halt Cover interface and
    does not import the global Canonical37/Raw114 theorem chain. -/
theorem oneHole_iff (B : Nat) (p : PartialMachine) (s : Slot)
    (ho : ordinaryExcept p s = true) :
    Good B p ↔ WeightedBound B (haltDefault p) := by
  constructor
  · intro h
    exact h _ (haltDefault_compatible p)
  · intro h m hm
    cases hs : m s with
    | some mv =>
      exact weighted_of_never B m (ordinaryExcept_sound p s ho m hm ⟨mv,hs⟩)
    | none =>
      have he : m = haltDefault p := by
        funext t
        cases hp : p t with
        | some tr => simpa [haltDefault,hp] using hm t tr hp
        | none =>
          by_cases ht : t = s
          · subst t
            simp [haltDefault,hp,hs]
          · have hv := List.all_eq_true.mp ho t (slots_complete t)
            simp [ht,hp] at hv
      exact he.symm ▸ h

#print axioms haltBound_mono
#print axioms audit_mono
#print axioms oneHole_iff
end BB6.Agent49.Box27Residual
