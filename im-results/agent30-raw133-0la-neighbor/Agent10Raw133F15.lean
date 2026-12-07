import Agent10Raw133F15Base
import Raw133A10F15Branch00
import Raw133A10F15Branch01
import Raw133A10F15Branch02
import Raw133A10F15Branch03
import Raw133A10F15Branch04
import Raw133A10F15Branch05
import Raw133A10F15Branch06
import Raw133A10F15Branch07
import Raw133A10F15Branch08
import Raw133A10F15Branch09
import Raw133A10F15Branch10
import Raw133A10F15Branch11
import Raw133A10F15Branch12
import Raw133A10F15Branch13
import Raw133A10F15Branch14
import Raw133A10F15Branch15
import Raw133A10F15Branch16
import Raw133A10F15Branch17
import Raw133A10F15Branch18
import Raw133A10F15Branch19
import Raw133A10F15Branch20
import Raw133A10F15Branch21
import Raw133A10F15Branch22
import Raw133A10F15Branch23

namespace BB6.Agent10Raw133F15
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def remainingTables : List PartialMachine := BB6.Agent10Raw133F15X07.targetTables ++ BB6.Agent10Raw133F15X09.targetTables ++ BB6.Agent10Raw133F15X10.targetTables

theorem children (hs : ∀ t ∈ remainingTables, Cover (WeightedBound 1000000) t) (mv : Move) : Cover (WeightedBound 1000000) (child mv) := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · rw [show child ⟨false,false,0⟩ = BB6.Agent10Raw133F15X00.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X00.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,0⟩ = BB6.Agent10Raw133F15X06.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X06.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,0⟩ = BB6.Agent10Raw133F15X12.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X12.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,0⟩ = BB6.Agent10Raw133F15X18.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X18.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,1⟩ = BB6.Agent10Raw133F15X01.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X01.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,1⟩ = BB6.Agent10Raw133F15X07.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    apply BB6.Agent10Raw133F15X07.child_cover_of_residuals _ (by decide +kernel)
    intro t ht
    exact hs t (by simp [remainingTables,ht])
  · rw [show child ⟨true,false,1⟩ = BB6.Agent10Raw133F15X13.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X13.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,1⟩ = BB6.Agent10Raw133F15X19.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X19.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,2⟩ = BB6.Agent10Raw133F15X02.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X02.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,2⟩ = BB6.Agent10Raw133F15X08.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X08.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,2⟩ = BB6.Agent10Raw133F15X14.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X14.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,2⟩ = BB6.Agent10Raw133F15X20.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X20.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,3⟩ = BB6.Agent10Raw133F15X03.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X03.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,3⟩ = BB6.Agent10Raw133F15X09.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    apply BB6.Agent10Raw133F15X09.child_cover_of_residuals _ (by decide +kernel)
    intro t ht
    exact hs t (by simp [remainingTables,ht])
  · rw [show child ⟨true,false,3⟩ = BB6.Agent10Raw133F15X15.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X15.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,3⟩ = BB6.Agent10Raw133F15X21.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X21.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,4⟩ = BB6.Agent10Raw133F15X04.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X04.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,4⟩ = BB6.Agent10Raw133F15X10.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    apply BB6.Agent10Raw133F15X10.child_cover_of_residuals _ (by decide +kernel)
    intro t ht
    exact hs t (by simp [remainingTables,ht])
  · rw [show child ⟨true,false,4⟩ = BB6.Agent10Raw133F15X16.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X16.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,4⟩ = BB6.Agent10Raw133F15X22.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X22.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,5⟩ = BB6.Agent10Raw133F15X05.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X05.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,5⟩ = BB6.Agent10Raw133F15X11.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X11.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,5⟩ = BB6.Agent10Raw133F15X17.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X17.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,5⟩ = BB6.Agent10Raw133F15X23.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F15X23.child_cover _ (by decide +kernel)

theorem cover_of_remaining (hs : ∀ t ∈ remainingTables, Cover (WeightedBound 1000000) t) : Cover (WeightedBound 1000000) parent :=
  parent_cover_of_children (children hs)

theorem remaining_count : remainingTables.length = 5 := by decide +kernel
#print axioms children
#print axioms cover_of_remaining
#print axioms remaining_count
end BB6.Agent10Raw133F15
