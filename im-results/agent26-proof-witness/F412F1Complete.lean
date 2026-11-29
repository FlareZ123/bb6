import F412TreeF10LA
import F412TreeF10LE
import F412TreeF10RB
import F412TreeF10RC
import F412TreeF10RE
import F412TreeF10RF
import F412TreeF11LE
import F412TreeF11RA
import F412TreeF11RC
import F412TreeF11RD
import F412TreeF11RE
import F412TreeF11RF

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412F1Complete
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft

theorem cover0LA (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF10LA.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF10LA.parent_sound B (by omega) m hm

theorem cover0LE (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF10LE.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF10LE.parent_sound B (by omega) m hm

theorem cover0RB (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF10RB.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF10RB.parent_sound B (by omega) m hm

theorem cover0RC (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF10RC.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF10RC.parent_sound B (by omega) m hm

theorem cover0RE (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF10RE.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF10RE.parent_sound B (by omega) m hm

theorem cover0RF (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF10RF.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF10RF.parent_sound B (by omega) m hm

theorem cover1LE (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11LE.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF11LE.parent_sound B (by omega) m hm

theorem cover1RA (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11RA.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF11RA.parent_sound B (by omega) m hm

theorem cover1RC (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11RC.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF11RC.parent_sound B (by omega) m hm

theorem cover1RD (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11RD.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF11RD.parent_sound B (by omega) m hm

theorem cover1RE (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11RE.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF11RE.parent_sound B (by omega) m hm

theorem cover1RF (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11RF.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF11RF.parent_sound B (by omega) m hm

def moves : List Move := [⟨false,false,0⟩,⟨false,false,4⟩,⟨false,true,1⟩,⟨false,true,2⟩,⟨false,true,4⟩,⟨false,true,5⟩,⟨true,false,4⟩,⟨true,true,0⟩,⟨true,true,2⟩,⟨true,true,3⟩,⟨true,true,4⟩,⟨true,true,5⟩]

theorem moves_length : moves.length = 12 := by decide

theorem moves_nodup : moves.Nodup := by decide

/-- All twelve previously unresolved F1 sibling parents. -/
theorem sibling_cover (B : Nat) (hB : 24908 ≤ B) (mv : Move)
    (hmv : mv ∈ moves) (m : Machine)
    (hm : compatible (fChild (5 : Fin 9) mv) m) : WeightedBound B m := by
  have hs : mv = ⟨false,false,0⟩ ∨ mv = ⟨false,false,4⟩ ∨ mv = ⟨false,true,1⟩ ∨ mv = ⟨false,true,2⟩ ∨ mv = ⟨false,true,4⟩ ∨ mv = ⟨false,true,5⟩ ∨ mv = ⟨true,false,4⟩ ∨ mv = ⟨true,true,0⟩ ∨ mv = ⟨true,true,2⟩ ∨ mv = ⟨true,true,3⟩ ∨ mv = ⟨true,true,4⟩ ∨ mv = ⟨true,true,5⟩ := by simpa [moves] using hmv
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h
  · subst mv
    exact cover0LA B hB m hm
  · subst mv
    exact cover0LE B hB m hm
  · subst mv
    exact cover0RB B hB m hm
  · subst mv
    exact cover0RC B hB m hm
  · subst mv
    exact cover0RE B hB m hm
  · subst mv
    exact cover0RF B hB m hm
  · subst mv
    exact cover1LE B hB m hm
  · subst mv
    exact cover1RA B hB m hm
  · subst mv
    exact cover1RC B hB m hm
  · subst mv
    exact cover1RD B hB m hm
  · subst mv
    exact cover1RE B hB m hm
  · subst mv
    exact cover1RF B hB m hm

#print axioms sibling_cover
end BB6.Agent26F412F1Complete
