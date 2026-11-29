import Raw14037GBank
import Raw14037TwoBank
import Raw14037B2222Exit
import Raw14037BRight

namespace Raw14037G542Return
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double
open Raw14037TwoBank Raw14037B2222Exit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
attribute [local irreducible] boundary run

abbrev Z (n : Nat) (s : Tail) := word (trips n) ++ tailWord s

/-- Odd 2-bank followed by 46: direct normalization to the ordinary E bank. -/
theorem odd46 (b m : Nat) (Y : List Sym) :
    Reach base (boundary 1 false [] (U 2 (2*b+1) ++ S 4::S 6::(U 4 (2*m) ++ Y)))
      (boundary 1 true (U 5 (4*b+4*m+6)) Y) := by
  let R := U 4 (2*m) ++ Y
  let X := U 6 (4*b+1) ++ [S 4]
  have h0 := oddBank b (S 4::S 6::R)
  have h1 := stepR base 3 1 false (S 4) (S 5) 1 X (S 6::R) (by rfl)
  have h2 := bToB (4*b+1) (S 5::S 6::R)
  have h3 := bToD (4*b+1) (S 5) (S 4) (S 6::R) (by rfl)
  have h4 := eEven m (4*b+3) Y
  have h3' : Reach base (boundary 1 true [S 5] (U 2 (4*b+1) ++ S 5::S 6::R))
      (E (4*b+3) (2*m) Y) := by
    refine ⟨_,?_⟩
    simpa only [R,E,U,List.replicate_succ,List.cons_append,List.append_assoc,rep_cons,
      show 4*b+1+1+1=4*b+3 by omega] using h3
  have h := Reach.trans (Reach.trans (Reach.trans ⟨_,h0⟩ ⟨_,h1⟩) ⟨_,h2⟩) h3'
  simpa only [R,show 4*b+3+4*m+3=4*b+4*m+6 by omega] using Reach.trans h h4

/-- Odd 2-bank followed by 5 and an odd four-bank. The eight local exits do
    not inspect either variable bank. -/
theorem odd5 (b m : Nat) (Y : List Sym) :
    Reach base (boundary 1 false [] (U 2 (2*b+1) ++ S 5::(U 4 (2*m+1) ++ Y)))
      (boundary 1 true (U 5 (4*b+4*m+6)) Y) := by
  let R := U 4 (2*m) ++ Y
  let X := U 6 (4*b) ++ [S 4]
  have h0 := oddBank b (S 5::S 4::R)
  have h1 := Raw140Framed.execute_sound base true true 8 20
    ⟨3,true,[S 6],[S 5,S 4]⟩ ⟨1,false,[],[S 5,S 4,S 6]⟩ X R (by decide +kernel)
  have h2 := bToB (4*b) (S 5::S 4::S 6::R)
  have h3 := bToD (4*b) (S 5) (S 4) (S 4::S 6::R) (by rfl)
  have h4 := eEven m (4*b+3) Y
  have h3' : Reach base (boundary 1 true [S 5] (U 2 (4*b) ++ S 5::S 4::S 6::R))
      (E (4*b+3) (2*m) Y) := by
    refine ⟨_,?_⟩
    simpa only [R,E,U,List.replicate_succ,List.cons_append,List.append_assoc,rep_cons] using h3
  have h01 : Reach base
      (boundary 1 false [] (U 2 (2*b+1) ++ S 5::S 4::R))
      (boundary 1 false X (S 5::S 4::S 6::R)) := by
    exact Reach.trans ⟨_,by simpa only [U,List.replicate_succ,List.cons_append,X] using h0⟩ ⟨_,h1⟩
  have h := Reach.trans (Reach.trans h01 ⟨_,h2⟩) h3'
  simpa only [R,U,List.replicate_succ,List.cons_append,show 4*b+3+4*m+3=4*b+4*m+6 by omega] using Reach.trans h h4

/-- Even 2-bank followed by 5 and an even four-bank. -/
theorem even5 (b m : Nat) (Y : List Sym) :
    Reach base (boundary 1 false [] (U 2 (2*b+2) ++ S 5::(U 4 (2*m+2) ++ Y)))
      (boundary 1 true (U 5 (4*b+4*m+10)) Y) := by
  let R := U 4 (2*m) ++ Y
  let A := 4*b+4
  let X := U 6 A ++ [S 4]
  have h0 := evenBank b (S 5::S 4::S 4::R)
  have h1 := convert1 (4*b+2) (S 5::S 4::S 4::R)
  have h2 := stepR base 2 1 false (S 5) (S 2) 5 X (S 4::S 4::R) (by rfl)
  have h3 := bToB A (S 2::S 4::S 4::R)
  have h4 := sweepR base 1 (S 2) (S 5) 3 (A+1) [S 5] (S 4::S 4::R) (by rfl)
  have h4' : Reach base (boundary 1 true [S 5] (U 2 A ++ S 2::S 4::S 4::R))
      (boundary 1 true (U 5 (A+2)) (S 4::S 4::R)) := by
    refine ⟨_,?_⟩
    simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,rep_cons] using h4
  have h5 := eTwo (U 5 (A+1)) R
  have h6 := sweepL base 3 (S 5) (S 4) 3 (A+3) [] (S 6::R) (by rfl)
  have h56 : Reach base (boundary 1 true (U 5 (A+2)) (S 4::S 4::R))
      (E (A+3) (2*m) Y) := by
    exact Reach.trans ⟨_,by simpa only [U,List.replicate_succ] using h5⟩
      ⟨_,by simpa only [R,E,List.append_nil,List.append_assoc] using h6⟩
  have h7 := eEven m (A+3) Y
  have h01 : Reach base (boundary 1 false [] (U 2 (2*b+2) ++ S 5::S 4::S 4::R))
      (boundary 2 true X (S 5::S 4::S 4::R)) := by
    exact Reach.trans ⟨_,h0⟩ ⟨_,by simpa only [X,A,show 4*b+2+2=4*b+4 by omega] using h1⟩
  have h := Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans h01 ⟨_,h2⟩) ⟨_,h3⟩) h4') h56) h7
  simpa only [A,R,U,List.replicate_succ,List.cons_append,show 4*b+4+3+4*m+3=4*b+4*m+10 by omega] using h

/-- A source-level G542 return for the odd/odd bank case reached by Raw37. -/
theorem returnOdd46 (v j b m : Nat)
    (hb : v+6+j+4=2*b+1) (hm : 8+j+1=2*m) :
    Reach base (Raw14037Counter.G v (U 3 (2*j+13) ++ [S 2]) [S 5,S 4,S 2])
      (Raw14037BRight.B (4*b+4*m+6)
        ((turn j .s62).1+carry (turn j .s62).2) (rho (turn j .s62).2)) := by
  let t := turn j .s62
  have h0 := Raw14037GBank.seed542 v (U 3 (2*j) ++ [S 3,S 2])
  have h1 := Raw14037GBank.iterate j (v+6) 8 0 .s62 [S 3,S 2]
  have h2 := Raw14037GBank.lastOdd (v+6+j) (8+j) t.1 t.2
  have h3 := odd46 b m (Z (t.1+carry t.2) (rho t.2))
  rw [hb,hm] at h2
  have h0' : Reach base (Raw14037Counter.G v (U 3 (2*j+13) ++ [S 2]) [S 5,S 4,S 2])
      (Raw14037GBank.P (v+6) 8 0 .s62 (U 3 (2*j) ++ [S 3,S 2])) := by
    simpa only [List.append_assoc,rep_cons,U,List.replicate_succ,List.cons_append,merge,
      show 12+2*j+1=2*j+13 by omega] using h0
  have h := Reach.trans (Reach.trans h0' (by simpa only [t,Nat.zero_add] using h1)) h2
  simpa only [Raw14037BRight.B,Z,t,List.append_assoc] using Reach.trans h h3

#print axioms odd46
#print axioms odd5
#print axioms even5
#print axioms returnOdd46
end Raw14037G542Return
