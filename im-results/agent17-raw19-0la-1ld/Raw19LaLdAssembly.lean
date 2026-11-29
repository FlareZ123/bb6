import MixedListCut
import Raw19_0LaBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent17Raw19LaLdAssembly
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent1MixedListCut BB6.Agent3PackedCycle
open BB6.Agent31ThreeHole BB6.Agent46CanonicalCut BB6.Agent1Raw19_0La

def codes : List Nat := [7,14,11,24,8,0,24,24,24,24,24,24]
def branch (i : Nat) : List Nat := codes.set 6 i

def Bound (i : Nat) : Prop := ∀ m, compatible (FAR.fromCodes (branch i)) m → WeightedBound 30000 m

def tree (h0LA : Bound 0) (h1LA : Bound 2) (h1RA : Bound 3) (h0RB : Bound 5) (h1RB : Bound 7) (h0RD : Bound 13) (h1RD : Bound 15) (h0LE : Bound 16) (h0RE : Bound 17) (h1LE : Bound 18) (h1RE : Bound 19) : Tree := .split 5 (3,false) [
(⟨false,false,0⟩,.bounded (branch 0) 30000 h0LA),
(⟨false,true,0⟩,.closed (.cycle 4 2 false (0))),
(⟨true,false,0⟩,.bounded (branch 2) 30000 h1LA),
(⟨true,true,0⟩,.bounded (branch 3) 30000 h1RA),
(⟨false,false,1⟩,.closed (.cycle 2 9 false (2))),
(⟨false,true,1⟩,.bounded (branch 5) 30000 h0RB),
(⟨true,false,1⟩,.closed (.cycle 3 4 false (1))),
(⟨true,true,1⟩,.bounded (branch 7) 30000 h1RB),
(⟨false,false,2⟩,.closed (.cycle 6 1 false (-2))),
(⟨false,true,2⟩,.closed (.cycle 2 7 false (2))),
(⟨true,false,2⟩,.closed (.cycle 6 1 false (-2))),
(⟨true,true,2⟩,.closed (.cycle 3 3 false (1))),
(⟨false,false,3⟩,.closed (.cycle 5 1 false (-1))),
(⟨false,true,3⟩,.bounded (branch 13) 30000 h0RD),
(⟨true,false,3⟩,.closed (.cycle 5 1 false (-1))),
(⟨true,true,3⟩,.bounded (branch 15) 30000 h1RD),
(⟨false,false,4⟩,.bounded (branch 16) 30000 h0LE),
(⟨false,true,4⟩,.bounded (branch 17) 30000 h0RE),
(⟨true,false,4⟩,.bounded (branch 18) 30000 h1LE),
(⟨true,true,4⟩,.bounded (branch 19) 30000 h1RE)]

theorem easy_0RA : Bound 1 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 1) 4 0 startH
    (.closed (.cycle 4 2 false (0)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0RA

theorem easy_0LB : Bound 4 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 4) 4 0 startH
    (.closed (.cycle 2 9 false (2)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0LB

theorem easy_1LB : Bound 6 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 6) 4 0 startH
    (.closed (.cycle 3 4 false (1)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1LB

theorem easy_0LC : Bound 8 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 8) 4 0 startH
    (.closed (.cycle 6 1 false (-2)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0LC

theorem easy_0RC : Bound 9 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 9) 4 0 startH
    (.closed (.cycle 2 7 false (2)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0RC

theorem easy_1LC : Bound 10 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 10) 4 0 startH
    (.closed (.cycle 6 1 false (-2)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1LC

theorem easy_1RC : Bound 11 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 11) 4 0 startH
    (.closed (.cycle 3 3 false (1)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1RC

theorem easy_0LD : Bound 12 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 12) 4 0 startH
    (.closed (.cycle 5 1 false (-1)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_0LD

theorem easy_1LD : Bound 14 :=
  BB6.Agent1MixedListCut.cover 30000 0 (branch 14) 4 0 startH
    (.closed (.cycle 5 1 false (-1)))
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
#print axioms easy_1LD

theorem parent_eq : child ⟨true,false,3⟩ = FAR.fromCodes codes := by
  exact tableOK_sound _ _ (by decide)

theorem cover (h0LA : Bound 0) (h1LA : Bound 2) (h1RA : Bound 3) (h0RB : Bound 5) (h1RB : Bound 7) (h0RD : Bound 13) (h1RD : Bound 15) (h0LE : Bound 16) (h0RE : Bound 17) (h1LE : Bound 18) (h1RE : Bound 19) :
    ∀ m, compatible (child ⟨true,false,3⟩) m → WeightedBound 30000 m := by
  rw [parent_eq]
  exact BB6.Agent1MixedListCut.cover 30000 7 codes 4 0 startH (tree h0LA h1LA h1RA h0RB h1RB h0RD h1RD h0LE h0RE h1LE h1RE)
    (by decide) (by decide) (by decide) (by decide) (by rfl) (by rfl)

#print axioms cover
end BB6.Agent17Raw19LaLdAssembly
