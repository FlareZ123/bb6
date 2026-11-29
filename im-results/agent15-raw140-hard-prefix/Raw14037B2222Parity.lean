import Raw14037B2222ExitBridge

namespace Raw14037B2222Parity
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
open Raw14037B2222Exit Raw14037B2222ExitBridge Raw14042Counter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

/-- The 01 marker enters the shared B sweeps, retaining the suffix. -/
theorem oneMarker (a : Nat) (Y : List Sym) :
    Reach base (boundary 3 false [] (U 4 a ++ S 0::S 1::Y))
      (boundary 1 true [S 5] (U 2 (a+3) ++ Y)) := by
  have h0 := openZero a (S 1) Y (by rfl)
  have h1 := stepR base 4 4 false (S 1) (S 5) 7 (U 3 (a+1) ++ [S 2]) Y (by rfl)
  have h2 := eToC (a+1) (S 5::Y)
  have h3 := stepR base 2 1 false (S 5) (S 2) 5 (U 6 (a+2) ++ [S 4]) Y (by rfl)
  have h4 := bToB (a+2) (S 2::Y)
  simp only [U,List.replicate_succ,List.cons_append,Bool.false_eq_true,ite_false,ite_true,rep_cons] at h0 h1 h2 h3 h4
  exact ⟨_,join (join (join (join h0 h1) h2) h3) h4⟩

theorem markerFive (a : Nat) (Y : List Sym) :
    Reach base (boundary 3 false [] (U 4 a ++ S 0::S 1::S 5::Y))
      (boundary 3 false [] (U 4 (a+5) ++ Y)) := by
  have h0 := oneMarker a (S 5::Y)
  have h1 := bToD (a+3) (S 5) (S 4) Y (by rfl)
  have h1' : Reach base (boundary 1 true [S 5] (U 2 (a+3) ++ S 5::Y))
      (boundary 3 false [] (U 4 (a+5) ++ Y)) := by
    exact ⟨_,by simpa only [U,List.replicate_succ,List.cons_append,rep_cons] using h1⟩
  exact Reach.trans h0 h1'

theorem markerTwo (a : Nat) (Y : List Sym) :
    Reach base (boundary 3 false [] (U 4 a ++ S 0::S 1::S 2::S 3::Y))
      (boundary 3 false [] (U 4 (a+5) ++ S 2::Y)) := by
  have h0 := oneMarker a (S 2::S 3::Y)
  have h1 := bToD (a+4) (S 3) (S 2) Y (by rfl)
  have h0' : Reach base
      (boundary 3 false [] (U 4 a ++ S 0::S 1::S 2::S 3::Y))
      (boundary 1 true [S 5] (U 2 (a+4) ++ S 3::Y)) := by
    simpa only [U,List.replicate_succ,List.cons_append,rep_cons] using h0
  exact Reach.trans h0' ⟨_,h1⟩

/-- Same-parity odd banks, complementing evenBanks. -/
theorem oddBanks (p m : Nat) (Y : List Sym) :
    Reach base (boundary 4 false [] (U 1 (2*p+3) ++ S 5::(U 2 (2*m+1) ++ Y)))
      (boundary 3 false [] (U 4 (8+4*p+4*m) ++ S 2::Y)) := by
  let R := S 1::S 5::(U 2 (2*m+1) ++ Y)
  have h0 : Reach base (boundary 4 false [] (U 1 (2*p+3) ++ S 5::(U 2 (2*m+1) ++ Y)))
      (boundary 3 false [] (U 4 3 ++ S 0::(U 1 (2*p) ++ R))) := by
    exact ⟨48,by simpa only [R,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,rep_cons] using depleted (U 1 (2*p) ++ R)⟩
  have h1 := onesMany p 3 R
  have h2 := markerFive (3+4*p) (U 2 (2*m+1) ++ Y)
  have h3 := twosMany m (3+4*p+5) Y
  simpa only [R,show 3+4*p+5+4*m=8+4*p+4*m by omega] using
    Reach.trans h0 (Reach.trans h1 (Reach.trans h2 h3))

/-- Odd leftover left-five parity produces 23 rather than 5. -/
theorem oddLeftEvenPairs (p m : Nat) (Y : List Sym) :
    Reach base (boundary 4 false [] (U 1 (2*p+3) ++ S 2::S 3::(U 2 (2*m) ++ Y)))
      (boundary 3 false [] (U 4 (8+4*p+4*m) ++ S 2::Y)) := by
  let R := S 1::S 2::S 3::(U 2 (2*m) ++ Y)
  have h0 : Reach base (boundary 4 false [] (U 1 (2*p+3) ++ S 2::S 3::(U 2 (2*m) ++ Y)))
      (boundary 3 false [] (U 4 3 ++ S 0::(U 1 (2*p) ++ R))) := by
    exact ⟨48,by simpa only [R,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,rep_cons] using depleted (U 1 (2*p) ++ R)⟩
  have h1 := onesMany p 3 R
  have h2 := markerTwo (3+4*p) (U 2 (2*m) ++ Y)
  have h2' : Reach base (boundary 3 false [] (U 4 (3+4*p) ++ S 0::R))
      (boundary 3 false [] (U 4 (3+4*p+5) ++ U 2 (2*m+1) ++ Y)) := by
    simpa only [R,U,List.replicate_succ,List.cons_append] using h2
  have h3 := twosMany m (3+4*p+5) Y
  simpa only [show 3+4*p+5+4*m=8+4*p+4*m by omega] using
    Reach.trans h0 (Reach.trans h1 (Reach.trans h2' h3))

#print axioms oneMarker
#print axioms markerFive
#print axioms markerTwo
#print axioms oddBanks
#print axioms oddLeftEvenPairs
end Raw14037B2222Parity
