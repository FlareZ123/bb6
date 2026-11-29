import F1FrontierCore
import F1OneLE
import F1ZeroLC
import F1ZeroLD
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1.Frontier
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot

theorem lc_eq : child ⟨false,false,2⟩ = ZeroLC.F1ZeroLC.table := by
 apply BB6.Agent31ThreeHole.tableOK_sound
 decide

theorem ld_eq : child ⟨false,false,3⟩ = ZeroLD.F1ZeroLD.table := by
 apply BB6.Agent31ThreeHole.tableOK_sound
 decide

theorem le_eq : child ⟨true,false,4⟩ = F1OneLE.table := by
 apply BB6.Agent31ThreeHole.tableOK_sound
 decide

theorem selected3 : Selected chosen3 := by
 intro mv h m hm
 simp [chosen3] at h
 rcases h with h|h|h <;> subst mv
 · exact ZeroLC.F1ZeroLC.closed m (by rwa [lc_eq] at hm)
 · exact ZeroLD.F1ZeroLD.closed m (by rwa [ld_eq] at hm)
 · exact F1OneLE.closed m (by rwa [le_eq] at hm)

def localFrontier : Cut := frontier chosen3 selected3
theorem localCount : (residuals p4 6 localFrontier).length = 21 := count3 selected3
theorem localSound : ∀ m, compatible p4 m → WeightedBound 7014 m ∨
 ∃ e ∈ residuals p4 6 localFrontier, TNFQuotientCompatible e.2 m := sound3 selected3
#print axioms selected3
#print axioms localCount
#print axioms localSound
end BB6.Agent50F344F1.Frontier
