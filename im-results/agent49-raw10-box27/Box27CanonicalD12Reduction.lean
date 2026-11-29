import Box27CanonicalFrontier
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27CanonicalD12Reduction
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49.Box27CanonicalFrontier
open BB6.Agent49Box BB6.Agent49BoxBridge

def discharged (d v : Fin 25) : Prop :=
  (d=12 ∧ (v=2 ∨ v=4 ∨ v=18)) ∨ (d=14 ∧ v=18)
instance (d v : Fin 25) : Decidable (discharged d v) := by unfold discharged; infer_instance

def remaining (d v : Fin 25) : Bool := canonical d v && !decide (discharged d v)
def keys : List (Fin 25 × Fin 25) := canonicalKeys.filter (fun (d,v) => remaining d v)
theorem remainingCount : keys.length = 124 := by decide

def ChildBound (B : Nat) (d v : Fin 25) : Prop :=
  ∀ m, child d v m → WeightedBound B m

theorem liftBound (B b : Nat) (hb : b ≤ B) (d v : Fin 25)
    (h : ChildBound b d v) : ChildBound B d v := by
  intro m hm k e hk hd
  exact Nat.le_trans (h m hm k e hk hd) hb

theorem cover_iff_remaining (B : Nat) (hB : 255 ≤ B)
    (h02 : ChildBound 255 12 2) (h04 : ChildBound 255 12 4)
    (h18 : ChildBound 255 12 18) (h1418 : ChildBound 255 14 18) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound B m) ↔
    (∀ d v : Fin 25, remaining d v = true → ChildBound B d v) := by
  constructor
  · intro h d v hc m hm; exact h m hm.1
  · intro h
    apply cover_of_canonical B hB
    intro d v hc
    by_cases he : discharged d v
    · rcases he with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl⟩
      · exact liftBound B 255 hB 12 2 h02
      · exact liftBound B 255 hB 12 4 h04
      · exact liftBound B 255 hB 12 18 h18
      · exact liftBound B 255 hB 14 18 h1418
    · exact h d v (by simp [remaining,hc,he])

def remaining123 (d v : Fin 25) : Bool :=
  remaining d v && !decide (d=12 ∧ v=20)

theorem remainingCount123 :
    (canonicalKeys.filter (fun (d,v) => remaining123 d v)).length = 123 := by decide

theorem cover_iff_remaining123 (B : Nat) (hB : 255 ≤ B)
    (h02 : ChildBound 255 12 2) (h04 : ChildBound 255 12 4)
    (h18 : ChildBound 255 12 18) (h1418 : ChildBound 255 14 18)
    (h20 : ChildBound 255 12 20) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound B m) ↔
    (∀ d v : Fin 25, remaining123 d v = true → ChildBound B d v) := by
  constructor
  · intro h d v hc m hm; exact h m hm.1
  · intro h
    apply (cover_iff_remaining B hB h02 h04 h18 h1418).2
    intro d v hc
    by_cases he : d=12 ∧ v=20
    · rcases he with ⟨rfl,rfl⟩
      exact liftBound B 255 hB 12 20 h20
    · exact h d v (by simp [remaining123,hc,he])

def remaining121 (d v : Fin 25) : Bool :=
  remaining123 d v && !decide (d=12 ∧ (v=3 ∨ v=17))

theorem remainingCount121 :
    (canonicalKeys.filter (fun (d,v) => remaining121 d v)).length = 121 := by decide

theorem cover_iff_remaining121 (B : Nat) (hB : 423 ≤ B)
    (h02 : ChildBound 255 12 2) (h04 : ChildBound 255 12 4)
    (h18 : ChildBound 255 12 18) (h1418 : ChildBound 255 14 18)
    (h20 : ChildBound 255 12 20)
    (h03 : ChildBound 423 12 3) (h17 : ChildBound 391 12 17) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound B m) ↔
    (∀ d v : Fin 25, remaining121 d v = true → ChildBound B d v) := by
  constructor
  · intro h d v hc m hm; exact h m hm.1
  · intro h
    apply (cover_iff_remaining123 B (by omega) h02 h04 h18 h1418 h20).2
    intro d v hc
    by_cases he : d=12 ∧ (v=3 ∨ v=17)
    · rcases he with ⟨rfl,rfl|rfl⟩
      · exact liftBound B 423 hB 12 3 h03
      · exact liftBound B 391 (by omega) 12 17 h17
    · exact h d v (by simp [remaining121,hc,he])

#print axioms remainingCount
#print axioms cover_iff_remaining
#print axioms remainingCount123
#print axioms cover_iff_remaining123
#print axioms remainingCount121
#print axioms cover_iff_remaining121
end BB6.Agent49.Box27CanonicalD12Reduction
