import Agent46AutoPump

open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto

namespace BB6.Agent36Raw41Child054

namespace Leaf0
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 2⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 4⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 0⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, true => some (some ⟨false, false, 5⟩)
  | 5, false => some (some ⟨false, false, 1⟩)
  | 5, true => some (some ⟨true, false, 2⟩)
  | _, _ => none
def cert : Cert := ⟨17, ⟨1, (.lit []), (.periodic [false, false] [false, true, false, false] (.lit [false, true, false, false]))⟩, 1, List.replicate 12 Action.step ++ [.right [true] [false, false] [false, true, false, false] [false, true, true, true] (.lit [false]) (.lit [false, true, false, false]) 4] ++ List.replicate 8 Action.step ++ [.left [false, false, true, true, true, false, true, true, true] [] [false, true, true, true] [false, true, false, false] (.lit [false]) (.lit []) 24] ++ List.replicate 40 Action.step, 28, 60⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf0

namespace Leaf63
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 2⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨true, true, 4⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 0⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, false => some (some ⟨true, true, 3⟩)
  | 4, true => some (some ⟨false, false, 5⟩)
  | 5, true => some (some ⟨true, false, 4⟩)
  | _, _ => none
def cert : Cert := ⟨10, ⟨4, (.periodic [false] [true, true, true, true] (.lit [true, true, true, true])), (.lit [])⟩, 1, List.replicate 13 Action.step ++ [.left [true, true, true, true] [] [true, true, true, true] [true, false, true, false] (.lit [true, true, true, true]) (.lit []) 4] ++ List.replicate 9 Action.step ++ [.right [true] [false, true, false, true, false, true, false] [true, false, true, false] [true, true, true, true] (.lit [true]) (.lit []) 4] ++ List.replicate 7 Action.step, 8, 29⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf63

end BB6.Agent36Raw41Child054
