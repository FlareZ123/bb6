import MixedListCut
import Raw19_0LaBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent17Raw19LaR1dAssembly
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent1MixedListCut BB6.Agent3PackedCycle
open BB6.Agent31ThreeHole BB6.Agent46CanonicalCut BB6.Agent1Raw19_0La

def codes : List Nat := [7,15,11,24,8,0,24,24,24,24,24,24]
def branch (i : Nat) : List Nat := codes.set 6 i

def Bound (i : Nat) : Prop := ∀ m, compatible (FAR.fromCodes (branch i)) m → WeightedBound 30000 m

def tree (h1LA : Bound 2) (h0LB : Bound 4) (h1LB : Bound 6) (h0LD : Bound 12) (h1LD : Bound 14) (h0LE : Bound 16) (h0RE : Bound 17) (h1LE : Bound 18) (h1RE : Bound 19) : Tree := .split 5 (3,false) [
(⟨false,false,0⟩,.closed (.cycle 4 2 true (0))),
(⟨false,true,0⟩,.closed (.cycle 0 6 true (0))),
(⟨true,false,0⟩,.bounded (branch 2) 30000 h1LA),
(⟨true,true,0⟩,.closed (.cycle 0 6 true (0))),
(⟨false,false,1⟩,.bounded (branch 4) 30000 h0LB),
(⟨false,true,1⟩,.closed (.cycle 0 9 true (0))),
(⟨true,false,1⟩,.bounded (branch 6) 30000 h1LB),
(⟨true,true,1⟩,.closed (.cycle 4 5 true (0))),
(⟨false,false,2⟩,.closed (.cycle 2 7 true (2))),
(⟨false,true,2⟩,.closed (.cycle 2 9 true (2))),
(⟨true,false,2⟩,.closed (.cycle 3 9 true (1))),
(⟨true,true,2⟩,.closed (.cycle 2 4 true (2))),
(⟨false,false,3⟩,.bounded (branch 12) 30000 h0LD),
(⟨false,true,3⟩,.closed (.cycle 5 1 true (1))),
(⟨true,false,3⟩,.bounded (branch 14) 30000 h1LD),
(⟨true,true,3⟩,.closed (.cycle 5 1 true (1))),
(⟨false,false,4⟩,.bounded (branch 16) 30000 h0LE),
(⟨false,true,4⟩,.bounded (branch 17) 30000 h0RE),
(⟨true,false,4⟩,.bounded (branch 18) 30000 h1LE),
(⟨true,true,4⟩,.bounded (branch 19) 30000 h1RE)]

theorem easy_0LA : Bound 0 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 0) 4 0 startH
    (.closed (.cycle 4 2 true (0)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0LA

theorem easy_0RA : Bound 1 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 1) 4 0 startH
    (.closed (.cycle 0 6 true (0)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0RA

theorem easy_1RA : Bound 3 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 3) 4 0 startH
    (.closed (.cycle 0 6 true (0)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1RA

theorem easy_0RB : Bound 5 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 5) 4 0 startH
    (.closed (.cycle 0 9 true (0)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0RB

theorem easy_1RB : Bound 7 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 7) 4 0 startH
    (.closed (.cycle 4 5 true (0)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1RB

theorem easy_0LC : Bound 8 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 8) 4 0 startH
    (.closed (.cycle 2 7 true (2)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0LC

theorem easy_0RC : Bound 9 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 9) 4 0 startH
    (.closed (.cycle 2 9 true (2)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0RC

theorem easy_1LC : Bound 10 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 10) 4 0 startH
    (.closed (.cycle 3 9 true (1)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1LC

theorem easy_1RC : Bound 11 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 11) 4 0 startH
    (.closed (.cycle 2 4 true (2)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1RC

theorem easy_0RD : Bound 13 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 13) 4 0 startH
    (.closed (.cycle 5 1 true (1)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0RD

theorem easy_1RD : Bound 15 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 15) 4 0 startH
    (.closed (.cycle 5 1 true (1)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1RD

theorem parent_eq : child ⟨true,true,3⟩ = FAR.fromCodes codes := by
  exact tableOK_sound _ _ (by decide)

theorem cover (h1LA : Bound 2) (h0LB : Bound 4) (h1LB : Bound 6) (h0LD : Bound 12) (h1LD : Bound 14) (h0LE : Bound 16) (h0RE : Bound 17) (h1LE : Bound 18) (h1RE : Bound 19) :
    ∀ m, compatible (child ⟨true,true,3⟩) m → WeightedBound 30000 m := by
  rw [parent_eq]
  exact BB6.Agent1MixedListCut.cover 30000 7 codes 4 0 startH (tree h1LA h0LB h1LB h0LD h1LD h0LE h0RE h1LE h1RE)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by rfl)

#print axioms cover
end BB6.Agent17Raw19LaR1dAssembly
