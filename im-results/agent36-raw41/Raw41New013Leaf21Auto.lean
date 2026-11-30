import Agent46AutoPump

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent47Raw41.Raw41New013Leaf21Auto
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto

namespace Leaf21
-- 1RB0LC_1RC---_0RD0RE_1LD1RA_0LF0LE_1LC1RB
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

def cert : Cert := ⟨20,⟨0,
  (.periodic [false] [true,false,true,true] (.lit [true,false,true,true,true,false])),
  (.lit [])⟩,1,
  List.replicate 3 Action.step ++
    [.left [false,false,true,true] [] [true,false,true,true] [false,false,true,true]
      (.lit [true,false,true,true,true,false]) (.lit []) 30] ++
    List.replicate 55 Action.step ++
    [.right [true] [false,false,false,true,true,false,false,true,true]
      [false,false,true,true] [false,true,true,true] (.lit [false]) (.lit []) 10] ++
    List.replicate 21 Action.step,
  40,79⟩

#eval (run0 table cert.entry ⟨0,[],[]⟩).map (fun z => (z.q,z.l,z.r))
#eval let z := cert.family.eval 0; (z.q,z.l,z.r)
#eval (traceRun table (List.replicate 3 Action.step) cert.family).map (fun r => (r.a,r.b,r.z.q,r.z.l,r.z.r))
#eval (traceRun table cert.ops cert.family).map (fun r => (r.a,r.b,decide (r.z.norm = (cert.family.grow cert.increment).norm)))
#eval check table cert

theorem checked : check table cert = true := by decide +kernel

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  check_never table cert checked m hm

#print axioms never
end Leaf21
end BB6.Agent47Raw41.Raw41New013Leaf21Auto
