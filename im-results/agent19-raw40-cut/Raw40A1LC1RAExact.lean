import Raw40C1LC1RAAll
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- An attaining completion of the B1=1RA five-hole child. -/
def witness : Machine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some ⟨true,true,1⟩
  | 0,true => some ⟨true,false,2⟩
  | 1,false => some ⟨true,true,2⟩
  | 1,true => some ⟨true,true,0⟩
  | 2,false => some ⟨false,true,3⟩
  | 2,true => some ⟨false,false,4⟩
  | 3,false => some ⟨true,false,3⟩
  | 3,true => some ⟨true,false,0⟩
  | 4,true => some ⟨true,false,5⟩
  | 5,false => some ⟨false,true,1⟩
  | 5,true => some ⟨true,true,3⟩
  | _,_ => none

theorem witness_compatible : compatible p witness := by
  intro s t ht
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> first
    | have h : p (_,_) = none := by decide; rw [h] at ht; contradiction
    | cases ht <;> rfl

/-- The exact 88-move sparse-tape endpoint. -/
def witnessPartial : PartialMachine := fun s => some (witness s)
def witnessEnd : Z :=
  ⟨4,-4,[false],[false,true,true,false,true,true,false,true,true,true,true]⟩

theorem witnessPartial_compatible : compatible witnessPartial witness := by
  intro s t h
  cases h
  rfl

theorem witnessTrace : zrun witnessPartial 88 start = some witnessEnd := by
  rfl

theorem witness_halts : HaltsAfter witness 88 := by
  have h := zrun_sound witnessPartial witness witnessPartial_compatible
    88 start witnessEnd witnessTrace
  rw [start_embed] at h
  constructor
  · rw [h]
    rfl
  · rw [show 88+1=88+1 by rfl, run_append, h]
    rfl

theorem witness_delay : 0 ∈ delays (zeroNext witness) 0 := by decide

/-- Exact weighted bound: the universal upper bound is attained after 88 moves. -/
theorem exact_weighted : (∀ m, compatible p m → WeightedBound 89 m) ∧
    ∀ B < 89, ∃ m, compatible p m ∧ ¬ WeightedBound B m := by
  refine ⟨all, ?_⟩
  intro B hB
  refine ⟨witness, witness_compatible, ?_⟩
  intro hb
  have h := hb 88 0 witness_halts witness_delay
  omega

#print axioms exact_weighted
end BB6.Agent19Raw40.Raw40C1LC1RA
