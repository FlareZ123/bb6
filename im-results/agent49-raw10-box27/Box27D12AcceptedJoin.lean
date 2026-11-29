import Box27D12V19Canonical120
import Box27Orbit12V03Source
import Box27Orbit12V17Source
import Box27Orbit12V19Source
import Box27Orbit12V20Source

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent49.Box27D12AcceptedJoin
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49Box BB6.Agent49BoxBridge
open BB6.Agent49.Box27CanonicalFrontier
open BB6.Agent49.Box27CanonicalD12Reduction (ChildBound liftBound)
open BB6.Agent49.Box27Symmetry (ef efCode decode_surjective)
open BB6.Agent13.Box17 (decode slot)
open BB6.Agent16WeightedSymmetry

theorem source03 : ChildBound 423 12 3 :=
  BB6.Agent49.Box27Orbit12V03.source_bound

theorem source17 : ChildBound 391 12 17 :=
  BB6.Agent49.Box27Orbit12V17.source_bound

theorem source19 : ChildBound 1687 12 19 :=
  BB6.Agent49.Box27Orbit12V19.source_bound

theorem source20 : ChildBound 255 12 20 :=
  BB6.Agent49.Box27Orbit12V20.source_bound

/-- The seven exact canonical children of D0=12. -/
theorem d12_keys (v : Fin 25) (h : canonical 12 v = true) :
    v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 := by
  revert v
  decide

/-- The restricted D0=12 bound uses only its canonical children. -/
theorem d12_of_canonical (B : Nat) (hB : 255 ≤ B)
    (h : ∀ v : Fin 25, canonical 12 v = true → ChildBound B 12 v)
    (m : Machine) (hm : Fits raw10Remainder[27]! m)
    (hd : m (3,false) = decode 12) : WeightedBound B m := by
  obtain ⟨v,hv⟩ := decode_surjective (m (slot (query 12)))
  have hc : child 12 v m := ⟨hm,hd,hv.symm⟩
  by_cases hclosed : closed 12 v = true
  · intro k e hk he
    exact Nat.le_trans (closed_bound 12 v m hc hclosed k e hk he) hB
  · have hsrc : (12 : Fin 25) ∈ sourceD0 ∧
        (12 : Fin 25) ∉ BB6.Agent49.Box27D0FastPumps.fastCodes := by decide
    have hp : pending 12 v = true := by simp [pending,hsrc,hclosed]
    rcases orbit_representative 12 v hp with hr | hr
    · exact h v hr m hc
    · have hdrename : efCode (12 : Fin 25) = 12 := by decide
      rw [hdrename] at hr
      have hrename := child_rename 12 v m hc
      rw [hdrename] at hrename
      exact (weightedBound_rename_iff B ef (by decide) m).mp
        (h (efCode v) hr (renameTable ef m) hrename)

/-- D0=12 is closed at 1687 using the three earlier accepted child bounds.
No child outside D0=12 is required. -/
theorem d12_bound (h02 : ChildBound 255 12 2)
    (h04 : ChildBound 255 12 4) (h18 : ChildBound 255 12 18)
    (m : Machine) (hm : Fits raw10Remainder[27]! m)
    (hd : m (3,false) = decode 12) : WeightedBound 1687 m := by
  apply d12_of_canonical 1687 (by decide) _ m hm hd
  intro v hv
  rcases d12_keys v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact liftBound 1687 255 (by decide) 12 2 h02
  · exact liftBound 1687 423 (by decide) 12 3 source03
  · exact liftBound 1687 255 (by decide) 12 4 h04
  · exact liftBound 1687 391 (by decide) 12 17 source17
  · exact liftBound 1687 255 (by decide) 12 18 h18
  · exact source19
  · exact liftBound 1687 255 (by decide) 12 20 source20

/-- Parent reduction consuming the four newly source-accepted child artifacts.
The four older, independently accepted bounds remain explicit parameters
until their original compiled closures can be joined. -/
theorem cover_iff_remaining120_of_accepted (B : Nat) (hB : 1687 ≤ B)
    (h02 : ChildBound 255 12 2) (h04 : ChildBound 255 12 4)
    (h18 : ChildBound 255 12 18) (h1418 : ChildBound 255 14 18) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound B m) ↔
    (∀ d v : Fin 25,
      BB6.Agent48.Box27D12V19Canonical120.remaining120 d v = true →
        ChildBound B d v) := by
  exact BB6.Agent48.Box27D12V19Canonical120.cover_iff_remaining120
    B 1687 (by omega) h02 h04 h18 h1418 source20 source03 source17 source19

#print axioms source03
#print axioms source17
#print axioms source19
#print axioms source20
#print axioms d12_keys
#print axioms d12_of_canonical
#print axioms d12_bound
#print axioms cover_iff_remaining120_of_accepted
end BB6.Agent49.Box27D12AcceptedJoin
