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
import F412ResidualClosed

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412F1Complete
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412F1Registry

structure BoundLeaf where
  table : PartialMachine
  sound : ∀ B : Nat, 24908 ≤ B → ∀ m, compatible table m → WeightedBound B m

/-- Source-accepted residual roots, with all exact table rows retained. -/
def residualLeaves : List BoundLeaf := [
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_0.p, BB6.Agent26F412ResidualClosed.Case1RA_0.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_1.p, BB6.Agent26F412ResidualClosed.Case1RA_1.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_2.p, BB6.Agent26F412ResidualClosed.Case1RA_2.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_3.p, BB6.Agent26F412ResidualClosed.Case1RA_3.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_4.p, BB6.Agent26F412ResidualClosed.Case1RA_4.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_5.p, BB6.Agent26F412ResidualClosed.Case1RA_5.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_6.p, BB6.Agent26F412ResidualClosed.Case1RA_6.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_7.p, BB6.Agent26F412ResidualClosed.Case1RA_7.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_8.p, BB6.Agent26F412ResidualClosed.Case1RA_8.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_9.p, BB6.Agent26F412ResidualClosed.Case1RA_9.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_10.p, BB6.Agent26F412ResidualClosed.Case1RA_10.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_11.p, BB6.Agent26F412ResidualClosed.Case1RA_11.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_12.p, BB6.Agent26F412ResidualClosed.Case1RA_12.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_13.p, BB6.Agent26F412ResidualClosed.Case1RA_13.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_14.p, BB6.Agent26F412ResidualClosed.Case1RA_14.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_15.p, BB6.Agent26F412ResidualClosed.Case1RA_15.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_16.p, BB6.Agent26F412ResidualClosed.Case1RA_16.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_17.p, BB6.Agent26F412ResidualClosed.Case1RA_17.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_18.p, BB6.Agent26F412ResidualClosed.Case1RA_18.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_19.p, BB6.Agent26F412ResidualClosed.Case1RA_19.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_20.p, BB6.Agent26F412ResidualClosed.Case1RA_20.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_21.p, BB6.Agent26F412ResidualClosed.Case1RA_21.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_22.p, BB6.Agent26F412ResidualClosed.Case1RA_22.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_23.p, BB6.Agent26F412ResidualClosed.Case1RA_23.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_24.p, BB6.Agent26F412ResidualClosed.Case1RA_24.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_25.p, BB6.Agent26F412ResidualClosed.Case1RA_25.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_26.p, BB6.Agent26F412ResidualClosed.Case1RA_26.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_27.p, BB6.Agent26F412ResidualClosed.Case1RA_27.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_28.p, BB6.Agent26F412ResidualClosed.Case1RA_28.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_29.p, BB6.Agent26F412ResidualClosed.Case1RA_29.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_30.p, BB6.Agent26F412ResidualClosed.Case1RA_30.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_31.p, BB6.Agent26F412ResidualClosed.Case1RA_31.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_32.p, BB6.Agent26F412ResidualClosed.Case1RA_32.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_33.p, BB6.Agent26F412ResidualClosed.Case1RA_33.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_34.p, BB6.Agent26F412ResidualClosed.Case1RA_34.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_35.p, BB6.Agent26F412ResidualClosed.Case1RA_35.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_36.p, BB6.Agent26F412ResidualClosed.Case1RA_36.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_37.p, BB6.Agent26F412ResidualClosed.Case1RA_37.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_38.p, BB6.Agent26F412ResidualClosed.Case1RA_38.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RA_39.p, BB6.Agent26F412ResidualClosed.Case1RA_39.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_0.p, BB6.Agent26F412ResidualClosed.Case1RE_0.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_1.p, BB6.Agent26F412ResidualClosed.Case1RE_1.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_2.p, BB6.Agent26F412ResidualClosed.Case1RE_2.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_3.p, BB6.Agent26F412ResidualClosed.Case1RE_3.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_4.p, BB6.Agent26F412ResidualClosed.Case1RE_4.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_5.p, BB6.Agent26F412ResidualClosed.Case1RE_5.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_6.p, BB6.Agent26F412ResidualClosed.Case1RE_6.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_7.p, BB6.Agent26F412ResidualClosed.Case1RE_7.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_8.p, BB6.Agent26F412ResidualClosed.Case1RE_8.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_9.p, BB6.Agent26F412ResidualClosed.Case1RE_9.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_10.p, BB6.Agent26F412ResidualClosed.Case1RE_10.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_11.p, BB6.Agent26F412ResidualClosed.Case1RE_11.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_12.p, BB6.Agent26F412ResidualClosed.Case1RE_12.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_13.p, BB6.Agent26F412ResidualClosed.Case1RE_13.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_14.p, BB6.Agent26F412ResidualClosed.Case1RE_14.bound⟩,
  ⟨BB6.Agent26F412ResidualClosed.Case1RE_15.p, BB6.Agent26F412ResidualClosed.Case1RE_15.bound⟩
]

def closedTables : List PartialMachine := allTables ++ residualLeaves.map BoundLeaf.table

theorem closedTables_sound (B : Nat) (hB : 24908 ≤ B) (p : PartialMachine)
    (hp : p ∈ closedTables) (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  rcases List.mem_append.mp hp with h | h
  · exact allTables_sound B hB p h m hm
  · obtain ⟨leaf, _, rfl⟩ := List.mem_map.mp h
    exact leaf.sound B hB m hm

def closed (p : PartialMachine) : Bool :=
  closedTables.any (BB6.Agent26F412Tree.tableEq p)

theorem closed_sound (B : Nat) (hB : 24908 ≤ B) (p : PartialMachine)
    (hp : closed p = true) (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp hp
  have hpq : p = q := BB6.Agent26F412Tree.tableEq_sound he
  subst p
  exact closedTables_sound B hB q hq m hm

/-- Close an existing accepted disposition without recomputing its tree. -/
theorem consume (B : Nat) (hB : 24908 ≤ B) (xs : List PartialMachine)
    (hc : xs.all closed = true) (m : Machine)
    (h : WeightedBound B m ∨ ∃ p ∈ xs, compatible p m) : WeightedBound B m := by
  rcases h with h | ⟨p,hp,hm⟩
  · exact h
  · exact closed_sound B hB p (List.all_eq_true.mp hc p hp) m hm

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

theorem checked1RA : BB6.Agent26F412TreeF11RA.openTables.all closed = true := by decide

theorem cover1RA (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11RA.parent m) : WeightedBound B m :=
  consume B hB BB6.Agent26F412TreeF11RA.openTables checked1RA m
    (BB6.Agent26F412TreeF11RA.parent_disposition B (by omega) m hm)

theorem cover1RC (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11RC.parent m) : WeightedBound B m :=
  BB6.Agent26F412TreeF11RC.parent_sound B (by omega) m hm

theorem checked1RD : BB6.Agent26F412TreeF11RD.openTables.all closed = true := by decide

theorem cover1RD (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11RD.parent m) : WeightedBound B m :=
  consume B hB BB6.Agent26F412TreeF11RD.openTables checked1RD m
    (BB6.Agent26F412TreeF11RD.parent_disposition B (by omega) m hm)

theorem checked1RE : BB6.Agent26F412TreeF11RE.openTables.all closed = true := by decide

theorem cover1RE (B : Nat) (hB : 24908 ≤ B) (m : Machine)
    (hm : compatible BB6.Agent26F412TreeF11RE.parent m) : WeightedBound B m :=
  consume B hB BB6.Agent26F412TreeF11RE.openTables checked1RE m
    (BB6.Agent26F412TreeF11RE.parent_disposition B (by omega) m hm)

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
