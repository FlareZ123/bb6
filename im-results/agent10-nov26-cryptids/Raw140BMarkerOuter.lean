import Raw140DoubleOnes
import Raw140BMarkerRoot
import Raw140BMarkerLowReturn

namespace Raw140BMarkerOuter
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer
open Raw140Double (Reach)
open Raw140BMarkerLowReturn
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

/-- Drain the spare 5s and use the odd blank-boundary rule. -/
theorem finishDrain (k a b : Nat) (h : (a+k)%2=1) :
    Reach base (Raw140DoubleOnes.K k a b 0 .t542 [])
      (boundary 0 true (U 3 (2*(a+k)+2) ++ [S 2])
        (U 1 b ++ S 5::(Raw140ERExit.trip115 (Raw140DoubleOnes.iterate k 0 .t542).1 ++
          Raw140ERSuffix.tailWord (Raw140DoubleOnes.iterate k 0 .t542).2))) := by
  have h0 := Raw140DoubleOnes.drain k a b 0 .t542 []
  let j := (a+k)/2
  let Y := U 1 b ++ S 5::(Raw140ERExit.trip115 (Raw140DoubleOnes.iterate k 0 .t542).1 ++
          Raw140ERSuffix.tailWord (Raw140DoubleOnes.iterate k 0 .t542).2)
  have hj : 2*j+1=a+k := by unfold j; omega
  have hj' : 4*j+4=2*(a+k)+2 := by unfold j; omega
  have h1 := Raw140BMarkerBlankExit.oddBlank j Y
  rw [hj,hj'] at h1
  have h0' : Reach base (Raw140DoubleOnes.K k a b 0 .t542 [])
      (boundary 4 false [] (U 1 (a+k) ++ S 5::Y)) := by
    simpa only [Raw140DoubleOnes.K,Raw140DoubleOnes.T,Y,show U 5 0=[] by rfl,List.nil_append] using h0
  exact Reach.trans h0' h1

/-- The ordinary 215 path reaches the next A section for every odd total. -/
theorem outer215 (a b k : Nat) (h : (a+k)%2=0) :
    Reach base (ER a b (U 5 (k+2)) [S 2,S 1,S 5])
      (boundary 0 true (U 3 (2*(a+k)+8) ++ [S 2])
        (U 1 (b+2) ++ S 5::(Raw140ERExit.trip115 (Raw140DoubleOnes.iterate k 0 .t542).1 ++
          Raw140ERSuffix.tailWord (Raw140DoubleOnes.iterate k 0 .t542).2))) := by
  have h0 := normalize215 a b (U 5 k)
  have h1 := finishDrain k (a+3) (b+2) (by omega)
  have h0' : Reach base (ER a b (U 5 (k+2)) [S 2,S 1,S 5]) (Raw140DoubleOnes.K k (a+3) (b+2) 0 .t542 []) := by
    simpa only [EL,Raw140DoubleOnes.K,Raw140DoubleOnes.T,Raw140ERExit.trip115,Raw140ERSuffix.tailWord,List.nil_append,List.append_nil,U,List.replicate_succ,List.cons_append] using h0
  simpa only [show 2*(a+3+k)+2=2*(a+k)+8 by omega] using Reach.trans h0' h1

/-- The ordinary 42 path reaches the next A section for every odd total. -/
theorem outer42 (a b k : Nat) (h : (a+k)%2=1) :
    Reach base (ER a b (U 5 (k+5)) [S 4,S 2])
      (boundary 0 true (U 3 (2*(a+k)+14) ++ [S 2])
        (U 1 (b+2) ++ S 5::(Raw140ERExit.trip115 (Raw140DoubleOnes.iterate k 0 .t542).1 ++
          Raw140ERSuffix.tailWord (Raw140DoubleOnes.iterate k 0 .t542).2))) := by
  have h0 := normalize42 a b (U 5 k)
  have h1 := finishDrain k (a+6) (b+2) (by omega)
  have h0' : Reach base (ER a b (U 5 (k+5)) [S 4,S 2]) (Raw140DoubleOnes.K k (a+6) (b+2) 0 .t542 []) := by
    simpa only [EL,Raw140DoubleOnes.K,Raw140DoubleOnes.T,Raw140ERExit.trip115,Raw140ERSuffix.tailWord,List.nil_append,List.append_nil,U,List.replicate_succ,List.cons_append] using h0
  simpa only [show 2*(a+6+k)+2=2*(a+k)+14 by omega] using Reach.trans h0' h1

-- This composes the symbolic result with the authentic root; no long primitive simulation.
def firstA : Prim := boundary 0 true (U 3 68 ++ [S 2])
  (U 1 4 ++ S 5::(Raw140ERExit.trip115 (Raw140DoubleOnes.iterate 23 0 .t542).1 ++
    Raw140ERSuffix.tailWord (Raw140DoubleOnes.iterate 23 0 .t542).2))

private theorem rootToA : Reach base Raw140BMarkerRoot.drainStart.prim firstA := by
  exact finishDrain 23 10 4 (by decide)

theorem firstA43 : Reach M43 primBlank firstA :=
  Reach.trans ⟨_,Raw140BMarkerRoot.drainStart43⟩ (Reach.ext (fill_extends _ _) rootToA)

theorem firstA74 : Reach M74 primBlank firstA :=
  Reach.trans ⟨_,Raw140BMarkerRoot.drainStart74⟩ (Reach.ext (fill_extends _ _) rootToA)

#print axioms finishDrain
#print axioms outer215
#print axioms outer42
#print axioms firstA43
#print axioms firstA74
end Raw140BMarkerOuter
