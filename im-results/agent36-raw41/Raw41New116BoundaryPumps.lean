import Agent46AutoPump

open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto

namespace BB6.Agent36Raw41Child116

namespace Leaf148
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, false, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 3⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 5⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, true => some (some ⟨true, false, 2⟩)
  | 5, false => some (some ⟨false, true, 5⟩)
  | 5, true => some (some ⟨true, false, 0⟩)
  | _, _ => none
def cert : Cert := ⟨1, ⟨1, (.periodic [false] [true, true, true, true] (.lit [true])), (.lit [])⟩, 1, List.replicate 5 Action.step ++ [.left [true, true] [] [true, true, true, true] [true, true, true, true] (.lit [true]) (.lit [true]) 4] ++ List.replicate 5 Action.step ++ [.right [false] [true, true, true] [true, true, true, true] [true, true, true, true] (.lit []) (.lit [true]) 12] ++ List.replicate 13 Action.step, 16, 23⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf148

namespace Leaf149
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, false, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨true, true, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 5⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, true => some (some ⟨true, false, 2⟩)
  | 5, false => some (some ⟨false, true, 5⟩)
  | 5, true => some (some ⟨true, false, 0⟩)
  | _, _ => none
def cert : Cert := ⟨1, ⟨1, (.periodic [false] [true, true, true, true] (.lit [true])), (.lit [])⟩, 1, List.replicate 5 Action.step ++ [.left [true, true] [] [true, true, true, true] [true, true, true, true] (.lit [true]) (.lit [true]) 4] ++ List.replicate 6 Action.step ++ [.right [true] [true, true] [true, true, true, true] [true, true, true, true] (.lit [true]) (.lit [true]) 4] ++ List.replicate 4 Action.step, 8, 15⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf149

namespace Leaf150
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, false, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 3⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 5⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, true => some (some ⟨true, false, 2⟩)
  | 5, false => some (some ⟨true, false, 0⟩)
  | 5, true => some (some ⟨false, true, 2⟩)
  | _, _ => none
def cert : Cert := ⟨10, ⟨0, (.lit []), (.periodic [true] [true, true, true, true] (.lit [true, true, true, true]))⟩, 1, List.replicate 1 Action.step ++ [.right [true, true] [] [true, true, true, true] [true, true, true, true] (.lit []) (.lit [true, true, true, true]) 12] ++ List.replicate 20 Action.step ++ [.left [true, true, true, true, true, true, true, true] [] [true, true, true, true] [true, true, true, true] (.lit []) (.lit [true]) 6] ++ List.replicate 12 Action.step, 18, 33⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf150

namespace Leaf151
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, false, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 3⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 5⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, true => some (some ⟨true, false, 2⟩)
  | 5, false => some (some ⟨true, false, 0⟩)
  | 5, true => some (some ⟨true, false, 0⟩)
  | _, _ => none
def cert : Cert := ⟨10, ⟨0, (.lit []), (.periodic [true] [true, true, true, true] (.lit [true, true, true, true]))⟩, 1, List.replicate 1 Action.step ++ [.right [true, true] [] [true, true, true, true] [true, true, true, true] (.lit []) (.lit [true, true, true, true]) 12] ++ List.replicate 20 Action.step ++ [.left [true, true, true, true, true, true, true, true] [] [true, true, true, true] [true, true, true, true] (.lit []) (.lit [true]) 4] ++ List.replicate 8 Action.step, 16, 29⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf151

namespace Leaf162
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, false, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 3⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 5⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, true => some (some ⟨true, false, 2⟩)
  | 5, false => some (some ⟨true, true, 1⟩)
  | 5, true => some (some ⟨true, false, 0⟩)
  | _, _ => none
def cert : Cert := ⟨1, ⟨1, (.periodic [false] [true, true, true, true] (.lit [true])), (.lit [])⟩, 1, List.replicate 5 Action.step ++ [.left [true, true] [] [true, true, true, true] [true, true, true, true] (.lit [true]) (.lit [true]) 4] ++ List.replicate 4 Action.step ++ [.right [true, true] [true, true] [true, true, true, true] [true, true, true, true] (.lit []) (.lit [true]) 12] ++ List.replicate 12 Action.step, 16, 21⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf162

namespace Leaf178
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, false, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 3⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 5⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, true => some (some ⟨true, false, 2⟩)
  | 5, false => some (some ⟨true, true, 2⟩)
  | 5, true => some (some ⟨true, false, 0⟩)
  | _, _ => none
def cert : Cert := ⟨11, ⟨5, (.lit [true]), (.periodic [] [true, true, true, true] (.lit [true, true, true, true]))⟩, 1, List.replicate 2 Action.step ++ [.right [true, true] [] [true, true, true, true] [true, true, true, true] (.lit []) (.lit [true, true, true, true]) 12] ++ List.replicate 20 Action.step ++ [.left [true, true, true, true, true, true, true, true] [] [true, true, true, true] [true, true, true, true] (.lit []) (.lit [true]) 4] ++ List.replicate 7 Action.step, 16, 29⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf178

end BB6.Agent36Raw41Child116
