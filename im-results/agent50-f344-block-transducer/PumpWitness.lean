import PumpTail
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller

-- Head is at the last bit of the leading zero block. Its other three
-- zeroes are implicit in the empty right stack.
def pumpWindow : List Bool := false :: bits [2,5,9,9,8,6,6,1,9,8,6,6,5,8,6,5,9,6,6,5,9,9,6,5,9,3,0,12,3,3,0,12,3,3,8,6,1,9]
def pumpWord : List Bool := bits [8,6,5,8,6,6,6,5,9,8,6,5,8,6,1,9,6,6,1,8,6,6,1,8,6,1,8,6,6,4,6,1,8,6,7,2,12,12,11,2,6,1,9,12,3,0,12,3,0,12,12,3,0,12,3,0,12,3,0,12,14,5,8,6,1,8,6,1,8,6,1,8,6,1,9,9,6,5,8,6,4,6,1,9,1,9,6,1,8,3,0,6,1,9,6,1,8,6,6,5,6,6,5,9,8,6,5,9,6,1,8,6,1,8,6,1,9,8,6,1,9,12,3,3,2,12,12,11,3,2,12,11,0,12,1,8,6,4,6,1,8,6,1,9,8,6,6,6,1,9,6,6,1,8,6,5,9,6,1,8,6,5,8,6,5,6,6,6,5,8,6,1,9,9,6,1,9,6,1,9,8,6,1,9,9,6,5,9,8,6,1,9,6,1,9,6,1,9,9,9,6,6,1,9,6,1,8,6,5,9,8,6,1,9,8,6,1,8,6,1,9,9,1,8,6,1,9,12,11,3,2,12,9,8,6,7,0,12,3,0,12,3,3,0,12,3,0,12,3,0,12,3,3,9,6,1,8,6,1,8,6,1,8,6,1,8,6,6,5,9,6,1,9,1,8,6,4,6,5,8,6,0,12,1,8,6,5,8,6,1,9,9,5,9,9,6,6,1,9,6,5,8,6,1,8,6,1,8,6,6,1,8,6,7,0,12,12,11,3,2,12,12,11,2,12,3,0,6,1,9,1,8,6,1,8,6,6,1,9,9,8,6,5,9,8,6,1,9,6,5,8,6,1,9,6,1,9,5,9,9,9,6,1,8,6,6,5,8,6,5,8,6,6,1,8,6,6,5,9,6,6,1,8,6,5]
def pumpPeriod : Nat := 22213032

theorem window_length : pumpWindow.length = 153 := by decide
theorem word_length : pumpWord.length = 1540 := by decide

/-- Concrete pumping reduction: only the finite replay and entry remain.
    The exact guarded replay is independently verified by pump_local.cpp,
    but its Lean proof is not supplied here. -/
theorem concrete_pump_reduction (L : List Bool) (entry : Nat)
    (first : run0 table entry ⟨0,[],[]⟩ = some ⟨B,pumpWindow++L,[]⟩)
    (cert : guardLeft table pumpPeriod ⟨B,pumpWindow,[]⟩ =
      some ⟨B,pumpWindow++pumpWord,[]⟩)
    (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_guarded_pump table B pumpWindow pumpWord L entry pumpPeriod
    (by decide) first cert m hm

#print axioms concrete_pump_reduction
end BB6.Agent50F344Finite
