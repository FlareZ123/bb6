import Nov26SourceCore
import FirstHolePath
import BusyBeaver.BB6.NonHalt.M_1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA

namespace BB6.Agent16Pending170
open BB6Coverage BB6.ConjectureBridge BB6.Agent10Nov26
open BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent8TNFPath
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Exact 29-Nov community group 170, annotation #53. -/
def machine : Machine := literal [
  some ⟨true,true,1⟩, some ⟨false,true,0⟩,
  some ⟨false,true,2⟩, some ⟨false,false,4⟩,
  some ⟨true,false,3⟩, some ⟨true,true,5⟩,
  some ⟨true,false,1⟩, some ⟨true,true,3⟩,
  some ⟨true,false,3⟩, some ⟨true,false,4⟩,
  none, some ⟨true,true,0⟩]

theorem exact_source :
    toAgent8 BusyBeaver.M_1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA.machine = machine := by
  funext slot
  rcases slot with ⟨q,b⟩
  fin_cases q <;> cases b <;> rfl

theorem never : NeverHalts machine := by
  rw [← exact_source]
  exact source_never
    BusyBeaver.M_1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA.machine
    BusyBeaver.M_1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA.is_not_halt

/-- First queries after A0@0, ending at D1@38, no query of sole hole F0. -/
def path : List (Nat × Slot) :=
  [(1,(1,false)),(2,(2,false)),(3,(3,false)),(4,(1,true)),
   (5,(4,false)),(8,(2,true)),(9,(5,true)),(12,(4,true)),
   (20,(0,true)),(38,(3,true))]

theorem reachable : FirstHolePath (forgetHaltRows machine) 6 :=
  checked_from_root machine path (by decide +kernel)

def certificate (B : Nat) : WeightedTNFCertificate B (forgetHaltRows machine) 6 :=
  forgetHaltRows_nonhaltCertificate B machine (by rfl) never

theorem weighted_cover (B : Nat) : Cover (WeightedBound B) (forgetHaltRows machine) :=
  (certificate B).toCover

#print axioms exact_source
#print axioms never
#print axioms reachable
#print axioms weighted_cover
end BB6.Agent16Pending170
