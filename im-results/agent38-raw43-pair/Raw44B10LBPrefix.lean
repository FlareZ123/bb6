import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent38Raw44B10LBPrefix
open BB6Coverage BB6Coverage.Agent31Pump

namespace Leaf13
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, true, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, false, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨false, true, 5⟩)
  | 5, false => some (some ⟨true, true, 0⟩)
  | 5, true => some (some ⟨false, false, 5⟩)
  | _, _ => none
abbrev P : List Bool := [false, true, true, true, true, true, true, true, true, true, false, false, false, true, true]
abbrev U : List Bool := [true, false, false, false]
abbrev S : List Bool := [true, true, true, true, true, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 162 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 208 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 162 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 208 (fun _ => 162) entry (by intro; decide) growth m hm
#print axioms never
end Leaf13

namespace Leaf62
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, true, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 0⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨false, true, 5⟩)
  | 5, false => some (some ⟨true, false, 0⟩)
  | 5, true => some (some ⟨false, true, 1⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false]
abbrev U : List Bool := [false, true, true, true, false, false, true, true, true, false]
abbrev S : List Bool := [false, true, true, true, false, false, true, true, true, false]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 472 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 459 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 472 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 459 (fun _ => 472) entry (by intro; decide) growth m hm
#print axioms never
end Leaf62

namespace Leaf67
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, true, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 0⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, false => some (some ⟨true, true, 5⟩)
  | 4, true => some (some ⟨true, false, 5⟩)
  | 5, true => some (some ⟨false, false, 3⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, true, true, true, false, false, false]
abbrev U : List Bool := [false, true, true, false, true, true, true, false, true]
abbrev S : List Bool := [true, true, true, true, false, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 189 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 161 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 189 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 161 (fun _ => 189) entry (by intro; decide) growth m hm
#print axioms never
end Leaf67

namespace Leaf145
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, false, 0⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨false, true, 5⟩)
  | 5, false => some (some ⟨false, false, 2⟩)
  | 5, true => some (some ⟨true, true, 0⟩)
  | _, _ => none
abbrev P : List Bool := [true, false, false, true, true, true, false, true, true, true, false, false]
abbrev U : List Bool := [true, true, true, false, false, true, true, true, true, true]
abbrev S : List Bool := [true, true, true, true, true, true, true, true, true]
def family (n : Nat) : Z0 := ⟨5, P ++ rep U n ++ S, []⟩
theorem localRule (R : List Bool) : run0 table 198 ⟨5, P ++ R, []⟩ = some ⟨5, P ++ U ++ R, []⟩ := by rfl
theorem entry : run0 table 416 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 198 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 416 (fun _ => 198) entry (by intro; decide) growth m hm
#print axioms never
end Leaf145

namespace Leaf147
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, false, 0⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨false, true, 5⟩)
  | 5, false => some (some ⟨true, false, 3⟩)
  | 5, true => some (some ⟨true, true, 0⟩)
  | _, _ => none
abbrev P : List Bool := [true, false, false, true, true, true, false, true, true, true, false, false]
abbrev U : List Bool := [true, true, true, false, false, true, true, true, true, true]
abbrev S : List Bool := [true, true, true, true, true, true, true, true, true]
def family (n : Nat) : Z0 := ⟨5, P ++ rep U n ++ S, []⟩
theorem localRule (R : List Bool) : run0 table 194 ⟨5, P ++ R, []⟩ = some ⟨5, P ++ U ++ R, []⟩ := by rfl
theorem entry : run0 table 408 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 194 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 408 (fun _ => 194) entry (by intro; decide) growth m hm
#print axioms never
end Leaf147

namespace Leaf157
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, false => some (some ⟨false, true, 5⟩)
  | 4, true => some (some ⟨true, false, 4⟩)
  | 5, false => some (some ⟨true, true, 0⟩)
  | 5, true => some (some ⟨false, false, 0⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
abbrev U : List Bool := [false, true, true, true]
abbrev S : List Bool := [false, false, false, false, false, false, false, false, false, false, true, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 174 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 438 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 174 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 438 (fun _ => 174) entry (by intro; decide) growth m hm
#print axioms never
end Leaf157

namespace Leaf158
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, false => some (some ⟨false, true, 5⟩)
  | 4, true => some (some ⟨true, false, 4⟩)
  | 5, false => some (some ⟨true, true, 0⟩)
  | 5, true => some (some ⟨false, false, 1⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
abbrev U : List Bool := [false, true, true, true]
abbrev S : List Bool := [false, false, false, false, true, true, true, false, false, true, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 186 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 500 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 186 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 500 (fun _ => 186) entry (by intro; decide) growth m hm
#print axioms never
end Leaf158

namespace Leaf168
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 3⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, false => some (some ⟨false, true, 5⟩)
  | 4, true => some (some ⟨true, false, 5⟩)
  | 5, false => some (some ⟨true, true, 0⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
abbrev U : List Bool := [false, true, true, true]
abbrev S : List Bool := [false, false, false, false, true, true, true, false, false, true, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 162 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 436 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 162 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 436 (fun _ => 162) entry (by intro; decide) growth m hm
#print axioms never
end Leaf168

namespace Leaf169
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, true, 2⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, false => some (some ⟨false, true, 5⟩)
  | 4, true => some (some ⟨true, false, 5⟩)
  | 5, false => some (some ⟨true, true, 0⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
abbrev U : List Bool := [false, true, true, true]
abbrev S : List Bool := [false, false, false, false, false, false, false, false, false, false, true, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 150 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 376 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 150 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 376 (fun _ => 150) entry (by intro; decide) growth m hm
#print axioms never
end Leaf169

namespace Leaf189
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 5⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨true, true, 0⟩)
  | 5, false => some (some ⟨true, true, 3⟩)
  | 5, true => some (some ⟨false, false, 2⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]
abbrev U : List Bool := [true, true, true, true, true, false]
abbrev S : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 348 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 1768 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 348 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1768 (fun _ => 348) entry (by intro; decide) growth m hm
#print axioms never
end Leaf189

namespace Leaf190
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 5⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨true, true, 0⟩)
  | 5, false => some (some ⟨true, true, 3⟩)
  | 5, true => some (some ⟨false, false, 5⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
abbrev U : List Bool := [true, true, true, true, true, true]
abbrev S : List Bool := [false, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 282 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 736 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 282 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 736 (fun _ => 282) entry (by intro; decide) growth m hm
#print axioms never
end Leaf190

namespace Leaf193
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 5⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨true, true, 0⟩)
  | 5, false => some (some ⟨true, true, 3⟩)
  | 5, true => some (some ⟨true, false, 3⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]
abbrev U : List Bool := [true, true, true, true, true, false]
abbrev S : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 306 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 1552 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 306 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1552 (fun _ => 306) entry (by intro; decide) growth m hm
#print axioms never
end Leaf193

namespace Leaf205
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, true, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, false => some (some ⟨true, false, 5⟩)
  | 4, true => some (some ⟨true, true, 0⟩)
  | 5, true => some (some ⟨false, false, 0⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, true, true, false, false, false, false, false, true, true, true, false, false, false, false]
abbrev U : List Bool := [false, false, true, true, true, false, false, false, false, true, true, true]
abbrev S : List Bool := [true, true, true, false, false, false, false, false, true, true, true, false, false, false, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 612 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 1308 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 612 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1308 (fun _ => 612) entry (by intro; decide) growth m hm
#print axioms never
end Leaf205

namespace Leaf211
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, true, 5⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨true, true, 0⟩)
  | 5, false => some (some ⟨false, true, 2⟩)
  | 5, true => some (some ⟨true, true, 0⟩)
  | _, _ => none
abbrev P : List Bool := [false, true, true, true, true, true, true, false, true, true]
abbrev U : List Bool := [true, false, false, false, false, false]
abbrev S : List Bool := [true, false, false, false, true, true, false, false, false, false, false, false, true, true, true, false, false, false, false, true, true, true, false, true, true, true, false, false, true, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 154 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 516 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 154 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 516 (fun _ => 154) entry (by intro; decide) growth m hm
#print axioms never
end Leaf211

namespace Leaf220
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, true, 5⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, true => some (some ⟨true, true, 0⟩)
  | 5, false => some (some ⟨true, true, 0⟩)
  | 5, true => some (some ⟨true, false, 3⟩)
  | _, _ => none
abbrev P : List Bool := [false, false, true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, false, false, true, true, true, false, false, false, true, true, true, false, false, true]
abbrev U : List Bool := [true, true, false, false, false]
abbrev S : List Bool := [true, true, false, false, false, false, false, true, true]
def family (n : Nat) : Z0 := ⟨1, [], P ++ rep U n ++ S⟩
theorem localRule (R : List Bool) : run0 table 217 ⟨1, [], P ++ R⟩ = some ⟨1, [], P ++ U ++ R⟩ := by rfl
theorem entry : run0 table 921 ⟨0, [], []⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 table 217 (family n) = some (family (n+1)) := by
  simpa only [family, rep, List.append_assoc] using localRule (rep U n ++ S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 921 (fun _ => 217) entry (by intro; decide) growth m hm
#print axioms never
end Leaf220

end BB6.Agent38Raw44B10LBPrefix
