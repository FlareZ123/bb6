import Raw40E1ThirtyNineCount
import SweepPumping
import SparseBlankDelay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1LastWitness
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent42Raw40E1ThirtyNineCount

/-- Exact completion attaining weighted score 6052, with F1 the halt. -/
def witness : Machine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some ⟨true,true,1⟩
  | 0,true => some ⟨true,true,4⟩
  | 1,false => some ⟨true,true,2⟩
  | 1,true => some ⟨false,true,0⟩
  | 2,false => some ⟨false,true,3⟩
  | 2,true => some ⟨false,true,0⟩
  | 3,false => some ⟨true,false,3⟩
  | 3,true => some ⟨true,false,0⟩
  | 4,false => some ⟨true,true,5⟩
  | 4,true => some ⟨false,false,4⟩
  | 5,false => some ⟨true,true,0⟩
  | _,_ => none

theorem witness_compatible : compatible lastChild witness := by
  intro s t ht
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> first
    | have h : lastChild (_,_) = none := by decide; rw [h] at ht; contradiction
    | cases ht <;> rfl

def witnessPartial : PartialMachine := fun s => some (witness s)
def witnessEnd : Z := ⟨5,51,[true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true],[true,true,true,true,true,true,true]⟩
theorem witnessPartial_compatible : compatible witnessPartial witness := by
  intro s t h; cases h; rfl

theorem witnessTrace : zrun witnessPartial 6051 start = some witnessEnd := by decide +kernel

theorem witness_halts : HaltsAfter witness 6051 := by
  have h := zrun_sound witnessPartial witness witnessPartial_compatible 6051 start witnessEnd witnessTrace
  rw [start_embed] at h
  constructor
  · rw [h]; rfl
  · rw [show 6051+1=6051+1 by rfl,run_append,h]; rfl

theorem witness_delay : 0 ∈ delays (zeroNext witness) 0 := by decide

theorem lower (B : Nat) (hB : B < 6052) :
    ∃ m, compatible lastChild m ∧ ¬ WeightedBound B m := by
  refine ⟨witness,witness_compatible,?_⟩
  intro hb
  have h := hb 6051 0 witness_halts witness_delay
  omega

#print axioms witness_halts
#print axioms lower
end BB6.Agent42Raw40E1LastWitness
