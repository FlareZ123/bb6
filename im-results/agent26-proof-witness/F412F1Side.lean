import F412Partition
import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Side
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump
namespace Case0
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,4⟩) (0,true) (some ⟨false,true,3⟩)) (4,true) (some ⟨true,true,5⟩)) (5,false) (some ⟨false,true,0⟩)
def C (n : Nat) : Z0 := ⟨4,[true] ++ rep [false,true,true,false,true,false,true] n ++ [false,false,false,true,false,true,false,true,false,false,false,true,false,true],[false,true,false,true,false,true,true,false,true,false]⟩
theorem entry : run0 p 236 ⟨0,[],[]⟩ = some (C 0) := by decide
theorem insert (tail : List Bool) : run0 p 81 ⟨4,[true] ++ tail,[false,true,false,true,false,true,true,false,true,false]⟩ = some ⟨4,[true] ++ [false,true,true,false,true,false,true] ++ tail,[false,true,false,true,false,true,true,false,true,false]⟩ := by rfl
theorem growth (n : Nat) : run0 p 81 (C n) = some (C (n+1)) := by
  simpa only [C,rep,List.append_assoc] using insert (rep [false,true,true,false,true,false,true] n ++ [false,false,false,true,false,true,false,true,false,false,false,true,false,true])
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 236 (fun _ => 81) entry (by intro n; decide) growth m hm
#print axioms never
end Case0
namespace Case1
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,false,4⟩) (1,true) (some ⟨false,false,5⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨true,true,0⟩)
def C (n : Nat) : Z0 := ⟨2,[true,true,true,true,true,true,true,true,true,true],[] ++ rep [true,false,false] n ++ [false,false,false,false,true]⟩
theorem entry : run0 p 98 ⟨0,[],[]⟩ = some (C 0) := by decide
theorem insert (tail : List Bool) : run0 p 65 ⟨2,[true,true,true,true,true,true,true,true,true,true],[] ++ tail⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true],[] ++ [true,false,false] ++ tail⟩ := by rfl
theorem growth (n : Nat) : run0 p 65 (C n) = some (C (n+1)) := by
  simpa only [C,rep,List.append_assoc] using insert (rep [true,false,false] n ++ [false,false,false,false,true])
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 98 (fun _ => 65) entry (by intro n; decide) growth m hm
#print axioms never
end Case1
namespace Case2
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,2⟩) (0,true) (some ⟨false,true,4⟩)) (1,true) (some ⟨false,false,2⟩)) (5,false) (some ⟨true,true,0⟩)
def C (n : Nat) : Z0 := ⟨2,[true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true],[] ++ rep [false,true,false,true,false] n ++ [false,true,false,true,true,false]⟩
theorem entry : run0 p 235 ⟨0,[],[]⟩ = some (C 0) := by decide
theorem insert (tail : List Bool) : run0 p 281 ⟨2,[true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true],[] ++ tail⟩ = some ⟨2,[true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true],[] ++ [false,true,false,true,false] ++ tail⟩ := by rfl
theorem growth (n : Nat) : run0 p 281 (C n) = some (C (n+1)) := by
  simpa only [C,rep,List.append_assoc] using insert (rep [false,true,false,true,false] n ++ [false,true,false,true,true,false])
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 235 (fun _ => 281) entry (by intro n; decide) growth m hm
#print axioms never
end Case2
namespace Case3
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (0,true) (some ⟨true,true,0⟩)) (1,true) (some ⟨false,true,3⟩)) (5,false) (some ⟨false,true,0⟩)
def C (n : Nat) : Z0 := ⟨1,[true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,true,true] n ++ [true,true,true,true,true,true,true,true,true],[true,false,true,true,false,true]⟩
theorem entry : run0 p 141 ⟨0,[],[]⟩ = some (C 0) := by decide
theorem insert (tail : List Bool) : run0 p 91 ⟨1,[true,true,true,true,false] ++ tail,[true,false,true,true,false,true]⟩ = some ⟨1,[true,true,true,true,false] ++ [true,true,true,true,true,true,true,true,true] ++ tail,[true,false,true,true,false,true]⟩ := by rfl
theorem growth (n : Nat) : run0 p 91 (C n) = some (C (n+1)) := by
  simpa only [C,rep,List.append_assoc] using insert (rep [true,true,true,true,true,true,true,true,true] n ++ [true,true,true,true,true,true,true,true,true])
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 141 (fun _ => 91) entry (by intro n; decide) growth m hm
#print axioms never
end Case3
namespace Case4
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (0,true) (some ⟨true,true,4⟩)) (1,true) (some ⟨false,false,0⟩)) (5,false) (some ⟨true,true,0⟩)
def C (n : Nat) : Z0 := ⟨2,[true,true,true,true,true,true,true,true,true],[] ++ rep [true,false,false] n ++ [false,false,false,false,true]⟩
theorem entry : run0 p 69 ⟨0,[],[]⟩ = some (C 0) := by decide
theorem insert (tail : List Bool) : run0 p 51 ⟨2,[true,true,true,true,true,true,true,true,true],[] ++ tail⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true],[] ++ [true,false,false] ++ tail⟩ := by rfl
theorem growth (n : Nat) : run0 p 51 (C n) = some (C (n+1)) := by
  simpa only [C,rep,List.append_assoc] using insert (rep [true,false,false] n ++ [false,false,false,false,true])
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 69 (fun _ => 51) entry (by intro n; decide) growth m hm
#print axioms never
end Case4
end BB6.Agent26F412F1Side
