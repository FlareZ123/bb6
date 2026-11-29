import MixedListCut
import Raw19_0LaBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent17Raw19LaLaAssembly
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent1MixedListCut BB6.Agent3PackedCycle
open BB6.Agent31ThreeHole BB6.Agent46CanonicalCut BB6.Agent1Raw19_0La

def codes : List Nat := [7,2,11,24,8,0,24,24,24,24,24,24]
def branch (i : Nat) : List Nat := codes.set 3 i

def Bound (i : Nat) : Prop := ∀ m, compatible (FAR.fromCodes (branch i)) m → WeightedBound 30000 m

def tree (h0LD : Bound 12) (h0RD : Bound 13) (h1LD : Bound 14) (h1RD : Bound 15) : Tree := .split 6 (1,true) [
(⟨false,false,0⟩,.state 7),
(⟨false,true,0⟩,.state 7),
(⟨true,false,0⟩,.state 7),
(⟨true,true,0⟩,.state 7),
(⟨false,false,1⟩,.state 7),
(⟨false,true,1⟩,.state 7),
(⟨true,false,1⟩,.state 7),
(⟨true,true,1⟩,.state 7),
(⟨false,false,2⟩,.state 7),
(⟨false,true,2⟩,.state 7),
(⟨true,false,2⟩,.state 7),
(⟨true,true,2⟩,.state 7),
(⟨false,false,3⟩,.bounded (branch 12) 30000 h0LD),
(⟨false,true,3⟩,.bounded (branch 13) 30000 h0RD),
(⟨true,false,3⟩,.bounded (branch 14) 30000 h1LD),
(⟨true,true,3⟩,.bounded (branch 15) 30000 h1RD)]

theorem easy_0LA : Bound 0 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 0) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0LA

theorem easy_0RA : Bound 1 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 1) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0RA

theorem easy_1LA : Bound 2 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 2) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1LA

theorem easy_1RA : Bound 3 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 3) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1RA

theorem easy_0LB : Bound 4 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 4) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0LB

theorem easy_0RB : Bound 5 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 5) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0RB

theorem easy_1LB : Bound 6 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 6) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1LB

theorem easy_1RB : Bound 7 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 7) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1RB

theorem easy_0LC : Bound 8 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 8) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0LC

theorem easy_0RC : Bound 9 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 9) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0RC

theorem easy_1LC : Bound 10 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 10) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1LC

theorem easy_1RC : Bound 11 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 11) 3 0 startH
    (.state 7)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1RC

theorem parent_eq : child ⟨true,false,0⟩ = FAR.fromCodes codes := by
  exact tableOK_sound _ _ (by decide)

theorem cover (h0LD : Bound 12) (h0RD : Bound 13) (h1LD : Bound 14) (h1RD : Bound 15) :
    ∀ m, compatible (child ⟨true,false,0⟩) m → WeightedBound 30000 m := by
  rw [parent_eq]
  exact BB6.Agent1MixedListCut.cover 30000 7 codes 3 0 startH (tree h0LD h0RD h1LD h1RD)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by rfl)

#print axioms cover
end BB6.Agent17Raw19LaLaAssembly
