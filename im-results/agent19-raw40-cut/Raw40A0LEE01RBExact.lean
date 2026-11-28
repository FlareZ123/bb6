import Raw40A0LEE01RBAll
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40A0LEE01RB
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def witness : Machine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some ⟨true,true,1⟩
  | 0,true => some ⟨false,false,4⟩
  | 1,false => some ⟨true,true,2⟩
  | 1,true => some ⟨true,false,1⟩
  | 2,false => some ⟨false,true,3⟩
  | 2,true => some ⟨true,true,2⟩
  | 3,false => some ⟨true,false,3⟩
  | 3,true => some ⟨true,false,0⟩
  | 4,false => some ⟨true,true,1⟩
  | 4,true => some ⟨false,false,5⟩
  | 5,true => some ⟨false,false,1⟩
  | _,_ => none

theorem witness_compatible : compatible p witness := by
  intro s t ht
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> first
    | have h : p (_,_) = none := by decide; rw [h] at ht; contradiction
    | cases ht <;> rfl

def witnessPartial : PartialMachine := fun s => some (witness s)
def witnessEnd : Z := ⟨5,-68,[],[false,false] ++ rep [true,true,true,false] 19 ++ [true,true,true]⟩
theorem witnessPartial_compatible : compatible witnessPartial witness := by
  intro s t h; cases h; rfl
theorem witnessTrace : zrun witnessPartial 3106 start = some witnessEnd := by rfl

theorem witness_halts : HaltsAfter witness 3106 := by
  have h := zrun_sound witnessPartial witness witnessPartial_compatible 3106 start witnessEnd witnessTrace
  rw [start_embed] at h
  constructor
  · rw [h]; rfl
  · rw [show 3106+1=3106+1 by rfl,run_append,h]; rfl

theorem witness_delay : 0 ∈ delays (zeroNext witness) 0 := by decide

theorem exact_weighted : (∀ m, compatible p m → WeightedBound 3107 m) ∧
    ∀ B < 3107, ∃ m, compatible p m ∧ ¬ WeightedBound B m := by
  refine ⟨all, ?_⟩
  intro B hB
  refine ⟨witness, witness_compatible, ?_⟩
  intro hb
  have h := hb 3106 0 witness_halts witness_delay
  omega

#print axioms exact_weighted
end BB6.Agent19Raw40.Raw40A0LEE01RB
