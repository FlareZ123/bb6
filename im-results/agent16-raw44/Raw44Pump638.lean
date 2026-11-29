import Agent16PackedSweep
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump638
open BB6Coverage Agent31Pump Auto Packed

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none

def cert : Packed.Cert := ⟨1713, ⟨1, .lit [], .periodic [true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true] [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true] (.periodic [false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true] [false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true] (.lit []))⟩, 1, [
  .steps 32, .right 1 48, .steps 13, .right 1 90, .steps 82, .left 0 90,
  .steps 11, .left 0 64, .steps 59, .right 1 48, .steps 12, .right 1 90,
  .steps 78, .left 0 90, .steps 11, .left 0 64, .steps 73, .right 1 48,
  .steps 12, .right 1 90, .steps 86, .left 0 90, .steps 11, .left 0 64,
  .steps 83, .right 1 48, .steps 12, .right 1 90, .steps 78, .left 0 90,
  .steps 11, .left 0 64, .steps 87, .right 1 48, .steps 12, .right 1 90,
  .steps 102, .left 0 90, .steps 11, .left 0 64, .steps 117, .right 1 48,
  .steps 12, .right 1 90, .steps 98, .left 0 90, .steps 11, .left 0 64,
  .steps 73, .right 1 48, .steps 12, .right 1 90, .steps 106, .left 0 90,
  .steps 11, .left 0 64, .steps 121, .right 1 48, .steps 12, .right 1 90,
  .steps 98, .left 0 90, .steps 11, .left 0 64, .steps 73, .right 1 48,
  .steps 12, .right 1 90, .steps 122, .left 0 90, .steps 11, .left 0 64,
  .steps 115, .right 1 48, .steps 12, .right 1 90, .steps 118, .left 0 90,
  .steps 11, .left 0 64, .steps 87, .right 1 48, .steps 12, .right 1 90,
  .steps 126, .left 0 90, .steps 11, .left 0 64, .steps 101, .right 1 48,
  .steps 12, .right 1 90, .steps 118, .left 0 90, .steps 11, .left 0 64,
  .steps 111, .right 1 48, .steps 12, .right 1 90, .steps 142, .left 0 90,
  .steps 11, .left 0 64, .steps 115, .right 1 48, .steps 12, .right 1 90,
  .steps 138, .left 0 90, .steps 11, .left 0 64, .steps 145, .right 1 48,
  .steps 12, .right 1 90, .steps 146, .left 0 90, .steps 11, .left 0 64,
  .steps 101, .right 1 48, .steps 12, .right 1 90, .steps 138, .left 0 90,
  .steps 11, .left 0 64, .steps 149, .right 1 48, .steps 12, .right 1 90,
  .steps 162, .left 0 90, .steps 11, .left 0 64, .steps 101, .right 1 48,
  .steps 12, .right 1 90, .steps 158, .left 0 90, .steps 11, .left 0 64,
  .steps 143, .right 1 48, .steps 12, .right 1 90, .steps 166, .left 0 90,
  .steps 11, .left 0 64, .steps 115, .right 1 48, .steps 12, .right 1 90,
  .steps 158, .left 0 90, .steps 11, .left 0 64, .steps 129, .right 1 48,
  .steps 12, .right 1 90, .steps 182, .left 0 90, .steps 11, .left 0 64,
  .steps 139, .right 1 48, .steps 12, .right 1 90, .steps 178, .left 0 90,
  .steps 11, .left 0 64, .steps 143, .right 1 48, .steps 12, .right 1 90,
  .steps 186, .left 0 90, .steps 11, .left 0 64, .steps 173, .right 1 48,
  .steps 12, .right 1 90, .steps 178, .left 0 90, .steps 11, .left 0 64,
  .steps 129, .right 1 48, .steps 12, .right 1 90, .steps 202, .left 0 90,
  .steps 11, .left 0 64, .steps 177, .right 1 48, .steps 12, .right 1 90,
  .steps 198, .left 0 90, .steps 11, .left 0 64, .steps 129, .right 1 48,
  .steps 12, .right 1 90, .steps 206, .left 0 90, .steps 11, .left 0 64,
  .steps 171, .right 1 48, .steps 12, .right 1 90, .steps 198, .left 0 90,
  .steps 11, .left 0 64, .steps 143, .right 1 48, .steps 12, .right 1 90,
  .steps 222, .left 0 90, .steps 11, .left 0 64, .steps 157, .right 1 48,
  .steps 12, .right 1 90, .steps 218, .left 0 90, .steps 11, .left 0 64,
  .steps 167, .right 1 48, .steps 12, .right 1 90, .steps 226, .left 0 90,
  .steps 11, .left 0 64, .steps 171, .right 1 48, .steps 12, .right 1 90,
  .steps 218, .left 0 90, .steps 11, .left 0 64, .steps 201, .right 1 48,
  .steps 12, .right 1 90, .steps 242, .left 0 90, .steps 11, .left 0 64,
  .steps 157, .right 1 48, .steps 12, .right 1 90, .steps 238, .left 0 90,
  .steps 11, .left 0 64, .steps 205, .right 1 48, .steps 12, .right 1 90,
  .steps 246, .left 0 90, .steps 11, .left 0 64, .steps 157, .right 1 48,
  .steps 12, .right 1 90, .steps 238, .left 0 90, .steps 11, .left 0 64,
  .steps 118], 10512, 11292⟩

theorem verified : Packed.check table cert = true := by decide +kernel

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  Packed.never table cert verified m hm

#print axioms never
end BB6Coverage.Agent16.Raw44Pump638
