import Agent16PackedSweep
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump346
open BB6Coverage Agent31Pump Auto Packed

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

def cert : Packed.Cert := ⟨774, ⟨1, .lit [], .periodic [false,false,false,false] [true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false] (.lit [false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true])⟩, 1, [
  .steps 21, .right 1 249, .steps 252, .left 0 171, .steps 45, .right 1 249,
  .steps 274, .left 0 171, .steps 42, .right 1 249, .steps 307, .left 0 171,
  .steps 83, .right 1 249, .steps 338, .left 0 171, .steps 77, .right 1 249,
  .steps 382, .left 2 171, .steps 101, .right 1 249, .steps 404, .left 2 171,
  .steps 81, .right 1 249, .steps 442, .left 2 171, .steps 117, .right 1 249,
  .steps 466, .left 0 171, .steps 113, .right 2 249, .steps 515, .left 0 171,
  .steps 95, .right 5 249, .steps 570, .left 0 171, .steps 68], 4200, 4793⟩

theorem verified : Packed.check table cert = true := by decide +kernel

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  Packed.never table cert verified m hm

#print axioms never
end BB6Coverage.Agent16.Raw44Pump346
