import H1142RightCrossing

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

def coreWord : List Pair := decodePairs "ADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDEBCBCEBEDDBCCBDDBCCEBECBCEBCCDEDCACDEBCEBDBCCEBBEACACDEDCACDE".toList

def rightCapRows : List Row := [
  row false false "EBECBCEBCCDEBCBCEBEDDBCCBDDBCCEBBEACACDEDCACDEDCACDEBCEBDBCCEBCCCDDDEDDBCCACDECDDCDEADEDDBCCCDDDEDDBCC",
  row true true "CCDEDCACDEBCEBDBCCEBBEACACDEDCACDEADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDEBCBCEBEDDBCCBDDBCCEBECBCEB"]

def rightPumpRows : List Row := [
  row true true "ECBCEBCCDEBCBCEBEDDBCCBDDBCCEBBEACACDEDCACDEDCACDEBCEBDBCCEBCCCDDDEDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEB",
  row false false "DCACDEBCEBDBCCEBBEACACDEDCACDEADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDEBCBCEBEDDBCCBDDBCCEBECBCEBCCDE",
  row true true "CCCDDDEDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEBECBCEBCCDEBCBCEBEDDBCCBDDBCCEBBEACACDEDCACDEDCACDEBCEBDBCCEB",
  row false false "BCBCEBEDDBCCBDDBCCEBECBCEBCCDEDCACDEBCEBDBCCEBBEACACDEDCACDEADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDE",
  row true true "BEACACDEDCACDEDCACDEBCEBDBCCEBCCCDDDEDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEBECBCEBCCDEBCBCEBEDDBCCBDDBCCEB",
  row false false "ADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDEBCBCEBEDDBCCBDDBCCEBECBCEBCCDEDCACDEBCEBDBCCEBBEACACDEDCACDE"]

theorem rightCap_checked : rightChainCheck 200 coreWord rightCapRows (rightFuture 51 0 2) = true := by decide +kernel
theorem rightPump_checked : rightChainCheck 200 coreWord rightPumpRows coreWord = true := by decide +kernel

def rightCorridor : Nat → List Bool → List Bool
  | 0,u => u
  | k+1,u => [false,true,false,true,false,true] ++ rightCorridor k u

def rightShape (k : Nat) (u : List Bool) : List Bool := true::false::rightCorridor k u

theorem right_core_pump (k : Nat) {u v : List Bool} (h : RScript coreWord u v) :
    RScript coreWord (rightCorridor k u) (rightCorridor k v) := by
  induction k with
  | zero => exact h
  | succ k ih => exact rightChain_sound 200 rightPumpRows coreWord coreWord rightPump_checked ih

theorem right_core_lift (k : Nat) {u v : List Bool} (h : RScript coreWord u v) :
    RScript (rightFuture 51 0 2) (rightShape k u) (rightShape k v) :=
  rightChain_sound 200 rightCapRows coreWord (rightFuture 51 0 2) rightCap_checked (right_core_pump k h)

theorem rightEnd_round : rightEnd 51 0 2 = 2 := by decide +kernel

theorem core_round (j k : Nat) (l : List Bool) {u v : List Bool} (h : RScript coreWord u v) :
    ∃ n, 102 ≤ n ∧ run0 p n
      (cfg 2 (true::leftShape j (List.replicate 6 false ++ l)) (false::rightCorridor k u)) =
      some (cfg 2 (true::leftShape (j+1) l) (false::rightCorridor k v)) := by
  have hl := left_round_growth j l
  have hr := right_core_lift k h
  have hl' : Script (future 51 0) (leftShape j (List.replicate 6 false ++ l)) (leftShape (j+1) l) := by
    simpa only [future_round] using hl
  obtain ⟨n,hn,he⟩ := interleave_scripts_endpoint 51 0 2 hl' hr
  exact ⟨n,hn,by simpa only [rightEnd_round,rightShape,List.headD_cons,List.tail_cons] using he⟩

#print axioms right_core_pump
#print axioms right_core_lift
#print axioms core_round
end BB6.Agent6H1142.Interaction
