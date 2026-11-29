import F1OneLEBase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1.Frontier
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot

def p4 : PartialMachine := FAR.fromCodes [7,9,0,24,14,24,18,24,23,24,24,24]
def slot : Slot := ⟨5,true⟩
def child (mv : Move) : PartialMachine := refine p4 slot (some mv)
def Selected (chosen : List Move) : Prop := ∀ mv ∈ chosen, ∀ m, compatible (child mv) m → WeightedBound 7014 m

def frontier (chosen : List Move) (safe : Selected chosen) : Cut :=
 .split 6 slot (fun mv => if h : mv ∈ chosen then .bounded (child mv) 7014 (safe mv h) else .unresolved)

def chosen3 : List Move := [⟨false,false,2⟩,⟨false,false,3⟩,⟨true,false,4⟩]
def chosen9 : List Move := chosen3 ++ [⟨false,true,3⟩,⟨true,false,3⟩,⟨true,true,4⟩,⟨false,true,5⟩,⟨false,false,5⟩,⟨false,false,4⟩]

theorem check3 (safe : Selected chosen3) : check 7014 p4 6 (frontier chosen3 safe) = true := by rfl
theorem count3 (safe : Selected chosen3) : (residuals p4 6 (frontier chosen3 safe)).length = 21 := by rfl
theorem check9 (safe : Selected chosen9) : check 7014 p4 6 (frontier chosen9 safe) = true := by rfl
theorem count9 (safe : Selected chosen9) : (residuals p4 6 (frontier chosen9 safe)).length = 15 := by rfl

theorem sound_of_selected (chosen : List Move) (safe : Selected chosen)
 (hc : check 7014 p4 6 (frontier chosen safe) = true) :
 ∀ m, compatible p4 m → WeightedBound 7014 m ∨
   ∃ e ∈ residuals p4 6 (frontier chosen safe), TNFQuotientCompatible e.2 m := by
 intro m hm
 exact sound 7014 p4 6 (frontier chosen safe) (by decide) (support6 _) (by decide) (fromCodes_nohalt _) hc m (compatible_quotient_of_compatible _ _ hm)

def sound3 (safe : Selected chosen3) := sound_of_selected chosen3 safe (check3 safe)
def sound9 (safe : Selected chosen9) := sound_of_selected chosen9 safe (check9 safe)
#print axioms sound3
#print axioms count3
#print axioms sound9
#print axioms count9
end BB6.Agent50F344F1.Frontier
