import Agent46AutoPump

open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto

namespace BB6.Agent36Raw41Child049

namespace Leaf147
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 1⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨true, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, false => some (some ⟨false, false, 1⟩)
  | 4, true => some (some ⟨true, true, 5⟩)
  | 5, true => some (some ⟨true, true, 0⟩)
  | _, _ => none
def cert : Cert := ⟨1, ⟨1, (.periodic [false] [true, true, true, true, true, true, true, true] (.lit [true])), (.lit [])⟩, 1, List.replicate 10 Action.step ++ [.left [true, true, true] [] [true, true, true, true, true, true, true, true] [true, true, true, true, true, true, true, true] (.lit [true]) (.lit [false]) 8] ++ List.replicate 5 Action.step ++ [.right [true] [true, true, true] [true, true, true, true, true, true, true, true] [true, true, true, true, true, true, true, true] (.lit [true]) (.lit [false]) 12] ++ List.replicate 22 Action.step, 20, 37⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf147

namespace Leaf148
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 1⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨true, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, false => some (some ⟨false, false, 1⟩)
  | 4, true => some (some ⟨true, true, 5⟩)
  | 5, true => some (some ⟨true, true, 3⟩)
  | _, _ => none
def cert : Cert := ⟨1, ⟨1, (.periodic [false] [true, true, true, true, true] (.lit [true])), (.lit [])⟩, 1, List.replicate 10 Action.step ++ [.left [true, true, true] [] [true, true, true, true, true] [true, true, true, true, true] (.lit [true]) (.lit [false]) 5] ++ List.replicate 5 Action.step ++ [.right [true] [true, true, true] [true, true, true, true, true] [true, true, true, true, true] (.lit [true]) (.lit [false]) 7] ++ List.replicate 5 Action.step, 12, 20⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf148

namespace Leaf192
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 1⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨true, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, false => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨true, true, 5⟩)
  | 5, true => some (some ⟨true, true, 3⟩)
  | _, _ => none
def cert : Cert := ⟨1, ⟨1, (.periodic [false] [true, true, true, true, true, true, true, true, true, true] (.lit [true])), (.lit [])⟩, 1, List.replicate 10 Action.step ++ [.left [true, true, true] [] [true, true, true, true, true, true, true, true, true, true] [true, true, true, true, true, true, true, true, true, true] (.lit [true]) (.lit [true]) 10] ++ List.replicate 5 Action.step ++ [.right [true] [true, true, true] [true, true, true, true, true, true, true, true, true, true] [true, true, true, true, true, true, true, true, true, true] (.lit [true]) (.lit [true]) 14] ++ List.replicate 24 Action.step, 24, 39⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf192

end BB6.Agent36Raw41Child049
