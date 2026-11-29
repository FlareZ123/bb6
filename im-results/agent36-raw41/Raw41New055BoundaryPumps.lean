import Agent46AutoPump

open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto

namespace BB6.Agent36Raw41Child055

namespace Leaf5
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 2⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 4⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 1⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, false => some (some ⟨true, false, 2⟩)
  | 4, true => some (some ⟨true, false, 5⟩)
  | 5, true => some (some ⟨true, false, 2⟩)
  | _, _ => none
def cert : Cert := ⟨13, ⟨2, (.lit []), (.periodic [true] [false, true, true, false, true, true] (.lit [true, false, true]))⟩, 1, List.replicate 1 Action.step ++ [.right [true, false] [] [false, true, true, false, true, true] [false, true, false, false, true, false] (.lit []) (.lit [true, false, true]) 18] ++ List.replicate 17 Action.step ++ [.left [true, false, false, true, false] [] [false, true, false, false, true, false] [true, false, true, true, false, true] (.lit []) (.lit [true, true, false, true]) 10] ++ List.replicate 10 Action.step, 28, 28⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf5

namespace Leaf6
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 2⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 4⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨true, false, 1⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 0⟩)
  | 4, false => some (some ⟨true, true, 0⟩)
  | 4, true => some (some ⟨true, false, 5⟩)
  | 5, true => some (some ⟨true, false, 2⟩)
  | _, _ => none
def cert : Cert := ⟨12, ⟨5, (.lit [true]), (.periodic [] [true, false, true, true, false, true] (.lit [true, false, true]))⟩, 1, List.replicate 2 Action.step ++ [.right [true] [] [true, false, true, true, false, true] [false, false, true, false, false, true] (.lit [false]) (.lit [true, false, true]) 6] ++ List.replicate 14 Action.step ++ [.left [true, true, true, true, false, false, true] [] [false, false, true, false, false, true] [true, true, false, true, true, false] (.lit [false]) (.lit [true]) 18] ++ List.replicate 20 Action.step, 24, 36⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (cert.a*n+cert.b) (cert.family.eval n) = some (cert.family.eval (cert.increment+n)) := check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms growth
#print axioms never
end Leaf6

end BB6.Agent36Raw41Child055
