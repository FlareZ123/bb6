import Box33D0Cut
import Box33D18V12Closure
import Box33D18V21Closure
import Box33D18V23Closure

namespace BB6.Agent13.Box33D0RecoveredPair
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49Box
open BB6.Agent49BoxBridge (raw10Remainder)
open BB6.Agent13.Box33D0

def recovered (d v : Fin 25) : Prop :=
  d.val = 18 ∧ (v.val = 12 ∨ v.val = 21 ∨ v.val = 23)

def remainingRecovered (d : Fin 25) : List (Fin 25) :=
  (remaining d).filter (fun v => !(d.val == 18 && (v.val == 12 || v.val == 21 || v.val == 23)))

theorem remaining_count : (retained.map fun d => (remainingRecovered d).length).sum = 158 := by decide

theorem recovered_bound (d v : Fin 25) (h : recovered d v)
    (m : Machine) (hm : compatible (child d v) m) :
    WeightedBound 1000000 m := by
  rcases h with ⟨hd,hv⟩
  have hd' : d = (18 : Fin 25) := Fin.ext hd
  subst d
  rcases hv with hv|hv|hv
  · have hv' : v = (12 : Fin 25) := Fin.ext hv
    subst v
    exact BB6.Agent13.Box33D18V12.sourceBound m hm
  · have hv' : v = (21 : Fin 25) := Fin.ext hv
    subst v
    exact BB6.Agent13.Box33D18V21.sourceBound m hm
  · have hv' : v = (23 : Fin 25) := Fin.ext hv
    subst v
    exact BB6.Agent13.Box33D18V23.sourceBound m hm

-- Can be used with any existing set of discharged cylinders; no monolithic
-- recompilation of those cylinders is required to certify this transfer.
theorem transfer (P : Fin 25 → Fin 25 → Prop)
    (hP : ∀ d v, P d v → ∀ m, compatible (child d v) m → WeightedBound 1000000 m)
    (hOpen : ∀ d ∈ retained, ∀ v ∈ remaining d, ¬ P d v → ¬ recovered d v →
      ∀ m, compatible (child d v) m → WeightedBound 1000000 m) :
    ∀ m, Fits raw10Remainder[33]! m → WeightedBound 1000000 m := by
  apply source_upper 1000000 (by omega)
  intro d hd v hv m hm
  by_cases hr : recovered d v
  · exact recovered_bound d v hr m hm
  · by_cases hp : P d v
    · exact hP d v hp m hm
    · exact hOpen d hd v hv hp hr m hm

#print axioms recovered_bound
#print axioms remaining_count
#print axioms transfer
end BB6.Agent13.Box33D0RecoveredPair
