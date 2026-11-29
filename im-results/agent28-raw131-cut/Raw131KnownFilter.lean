import Raw131CompleteBase

namespace BB6.Agent28Raw131
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot BB6.Agent8TNFPath BB6.Agent10ZipAudit BB6.Agent31ThreeHole

structure BoundEntry (B : Nat) where
  table : PartialMachine
  bound : ∀ m, compatible table m → WeightedBound B m

def covered {B : Nat} (entries : List (BoundEntry B)) (p : PartialMachine) : Bool :=
  entries.any (fun e => tableOK p e.table)

def remaining {α : Type} {B : Nat} (entries : List (BoundEntry B))
    (frontier : List (α × PartialMachine)) :=
  frontier.filter (fun e => !(covered entries e.2))

theorem covered_sound {B : Nat} {entries : List (BoundEntry B)} {p : PartialMachine}
    (h : covered entries p = true) : ∀ m, compatible p m → WeightedBound B m := by
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp h
  have heq := tableOK_sound p e.table he
  intro m hm
  exact e.bound m (heq ▸ hm)

theorem frontier_bound {α : Type} {B T : Nat} (hle : B ≤ T)
    (entries : List (BoundEntry B)) (frontier : List (α × PartialMachine))
    (hrest : ∀ e ∈ remaining entries frontier, ∀ m, compatible e.2 m → WeightedBound T m) :
    ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m := by
  intro e he m hm
  cases h : covered entries e.2 with
  | false => exact hrest e (List.mem_filter.mpr ⟨he, by simp [h]⟩) m hm
  | true =>
    intro k d hk hd
    exact Nat.le_trans (covered_sound h m hm k d hk hd) hle

#print axioms covered_sound
#print axioms frontier_bound
end BB6.Agent28Raw131
