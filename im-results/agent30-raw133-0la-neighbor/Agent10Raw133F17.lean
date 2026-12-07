import Agent10Raw133F17Base
import Raw133A10F17Branch00
import Raw133A10F17Branch01
import Raw133A10F17Branch02
import Raw133A10F17Branch03
import Raw133A10F17Branch04
import Raw133A10F17Branch05
import Raw133A10F17Branch06
import Raw133A10F17Branch07
import Raw133A10F17Branch08
import Raw133A10F17Branch09
import Raw133A10F17Branch10
import Raw133A10F17Branch11
import Raw133A10F17Branch12
import Raw133A10F17Branch13
import Raw133A10F17Branch14
import Raw133A10F17Branch15
import Raw133A10F17Branch16
import Raw133A10F17Branch17
import Raw133A10F17Branch18
import Raw133A10F17Branch19
import Raw133A10F17Branch20
import Raw133A10F17Branch21
import Raw133A10F17Branch22
import Raw133A10F17Branch23

namespace BB6.Agent10Raw133F17
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def remainingTables : List PartialMachine := Agent10Raw133F17X00.targetTables ++ Agent10Raw133F17X04.targetTables ++ Agent10Raw133F17X08.targetTables ++ Agent10Raw133F17X16.targetTables

theorem children (hs : ∀ t ∈ remainingTables, Cover (WeightedBound 1000000) t) (mv : Move) : Cover (WeightedBound 1000000) (child mv) := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · rw [show child ⟨false,false,0⟩ = BB6.Agent10Raw133F17X00.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    apply BB6.Agent10Raw133F17X00.child_cover_of_residuals _ (by decide +kernel)
    intro t ht
    exact hs t (by simp [remainingTables,ht])
  · rw [show child ⟨false,true,0⟩ = BB6.Agent10Raw133F17X06.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X06.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,0⟩ = BB6.Agent10Raw133F17X12.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X12.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,0⟩ = BB6.Agent10Raw133F17X18.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X18.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,1⟩ = BB6.Agent10Raw133F17X01.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X01.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,1⟩ = BB6.Agent10Raw133F17X07.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X07.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,1⟩ = BB6.Agent10Raw133F17X13.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X13.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,1⟩ = BB6.Agent10Raw133F17X19.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X19.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,2⟩ = BB6.Agent10Raw133F17X02.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X02.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,2⟩ = BB6.Agent10Raw133F17X08.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    apply BB6.Agent10Raw133F17X08.child_cover_of_residuals _ (by decide +kernel)
    intro t ht
    exact hs t (by simp [remainingTables,ht])
  · rw [show child ⟨true,false,2⟩ = BB6.Agent10Raw133F17X14.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X14.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,2⟩ = BB6.Agent10Raw133F17X20.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X20.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,3⟩ = BB6.Agent10Raw133F17X03.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X03.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,3⟩ = BB6.Agent10Raw133F17X09.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X09.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,3⟩ = BB6.Agent10Raw133F17X15.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X15.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,3⟩ = BB6.Agent10Raw133F17X21.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X21.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,4⟩ = BB6.Agent10Raw133F17X04.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    apply BB6.Agent10Raw133F17X04.child_cover_of_residuals _ (by decide +kernel)
    intro t ht
    exact hs t (by simp [remainingTables,ht])
  · rw [show child ⟨false,true,4⟩ = BB6.Agent10Raw133F17X10.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X10.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,4⟩ = BB6.Agent10Raw133F17X16.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    apply BB6.Agent10Raw133F17X16.child_cover_of_residuals _ (by decide +kernel)
    intro t ht
    exact hs t (by simp [remainingTables,ht])
  · rw [show child ⟨true,true,4⟩ = BB6.Agent10Raw133F17X22.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X22.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,5⟩ = BB6.Agent10Raw133F17X05.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X05.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,5⟩ = BB6.Agent10Raw133F17X11.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X11.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,5⟩ = BB6.Agent10Raw133F17X17.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X17.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,5⟩ = BB6.Agent10Raw133F17X23.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F17X23.child_cover _ (by decide +kernel)

theorem cover_of_remaining (hs : ∀ t ∈ remainingTables, Cover (WeightedBound 1000000) t) : Cover (WeightedBound 1000000) parent :=
  parent_cover_of_children (children hs)

theorem remaining_count : remainingTables.length = 8 := by decide +kernel

#print axioms children
#print axioms cover_of_remaining
#print axioms remaining_count
end BB6.Agent10Raw133F17
