import Raw14037DEntry
import Raw14037TwoBank
import Raw14037DPhase
import Raw140VariantTransfer

namespace Raw14037BExceptionReturn
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double
open Raw14042Counter Raw140VariantTransfer
set_option maxHeartbeats 0
set_option maxRecDepth 100000
attribute [local irreducible] boundary run

abbrev Cword (n : Nat) (s : CTail) := T n ++ cword s

/-- The terminal C-counter scan works with an arbitrary unexamined left frame. -/
theorem scanReturn (m n : Nat) (s : CTail) (X : List Sym) :
    Reach base (boundary 4 true (S 2::X) (S 3::(U 2 m ++ Cword n s)))
      (boundary 1 false X (U 2 (m+2) ++ Cword (n+ccarry s) (next s))) := by
  have h0 := scanTwo m X (Cword n s)
  have h1 := scanTrip n (U 6 m ++ X) (cword s)
  have h2 := prep s (Raw14042Counter.B n ++ U 6 m ++ X)
  have h3 := backAll n m X s
  simp only [Cword,List.append_assoc] at h0 h1 h2 h3
  have h := Reach.trans (Reach.trans (Reach.trans h0 h1) h2) h3
  simpa only [Cword,List.append_assoc,U,List.replicate_succ,List.cons_append,rep_cons] using h

theorem seedThree (X Y : List Sym) :
    run base 10 (boundary 1 false (S 3::X) (S 2::S 3::Y)) =
      some (boundary 4 true (S 2::S 7::X) (S 3::Y)) := by
  exact Raw140Framed.execute_sound base true true 4 10
    ⟨1,false,[S 3],[S 2,S 3]⟩ ⟨4,true,[S 2,S 7],[S 3]⟩ X Y (by decide +kernel)

theorem lastSeven (m : Nat) (X Y : List Sym) :
    run base 11 (boundary 1 false (S 7::X) (U 2 (m+2) ++ Y)) =
      some (boundary 1 false X (S 2::S 3::(U 2 (m+1) ++ Y))) := by
  simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc] using
    Raw140Framed.execute_sound base true true 3 11
      ⟨1,false,[S 7],[S 2]⟩ ⟨1,false,[],[S 2,S 3]⟩ X (U 2 (m+1) ++ Y) (by decide +kernel)

/-- One C-tail increment for every initial three, ending at the remaining five-bank. -/
theorem threes (p k : Nat) :
    Reach base (boundary 1 false (U 3 (p+1) ++ U 5 k)
      (S 2::S 3::(U 2 7 ++ cword .c31)))
      (boundary 1 false (U 5 k)
        (S 2::S 3::(U 2 (p+8) ++
          Cword ((Raw14042Counter.turn p .c31).1+ccarry (Raw14042Counter.turn p .c31).2)
            (next (Raw14042Counter.turn p .c31).2)))) := by
  let t := Raw14042Counter.turn p .c31
  let X := U 5 k
  have h0 := seedThree (U 3 p ++ X) (U 2 7 ++ cword .c31)
  have h1 := counterIter p 7 0 X .c31
  have h2 := scanReturn (7+p) t.1 t.2 (S 7::X)
  have h3 := lastSeven (7+p) X (Cword (t.1+ccarry t.2) (next t.2))
  have h01 : Reach base (boundary 1 false (U 3 (p+1) ++ X)
      (S 2::S 3::(U 2 7 ++ cword .c31)))
      (counterCfg (7+p) t.1 X t.2) := by
    exact Reach.trans
      ⟨_,by simpa only [counterCfg,T,List.nil_append,List.append_assoc,U,List.replicate_succ,List.cons_append] using h0⟩
      (by simpa only [t,Nat.zero_add] using h1)
  have h := Reach.trans (Reach.trans h01 h2) ⟨_,h3⟩
  simpa only [X,t,show 7+p+1=p+8 by omega] using h

/-- The remaining five-bank is recycled through one final C-tail rotation. -/
theorem fives (k m n : Nat) (s : CTail) :
    Reach base (boundary 1 false (U 5 (k+1)) (S 2::S 3::(U 2 m ++ Cword n s)))
      (boundary 1 true (U 5 (m+k+5)) (Cword (n+ccarry s) (next s))) := by
  let R := U 2 m ++ Cword n s
  let Y := Cword (n+ccarry s) (next s)
  let X := U 6 (k+2) ++ [S 4]
  have h0 := stepL base 1 3 false (S 5) (S 2) 3 (U 5 k) (S 2::S 3::R) (by rfl)
  have h1 := convert1 k (S 2::S 3::R)
  have h2 := Raw140Framed.execute_sound base true true 3 9
    ⟨2,true,[],[S 2,S 3]⟩ ⟨4,true,[S 2],[S 3]⟩ X R (by decide +kernel)
  have h3 := scanReturn m n s X
  have h4 := sweepL base 1 (S 6) (S 2) 3 (k+2) [S 4] (U 2 (m+2) ++ Y) (by rfl)
  have h5 := stepL base 1 1 true (S 4) (S 5) 5 [] (U 2 (m+k+4) ++ Y) (by rfl)
  have h6 := sweepR base 1 (S 2) (S 5) 3 (m+k+4) [S 5] Y (by rfl)
  have h01 : Reach base (boundary 1 false (U 5 (k+1)) (S 2::S 3::R))
      (boundary 2 true X (S 2::S 3::R)) := by
    exact Reach.trans ⟨_,by simpa only [U,List.replicate_succ] using h0⟩ ⟨_,h1⟩
  have h4' : Reach base (boundary 1 false X (U 2 (m+2) ++ Y))
      (boundary 1 false [S 4] (U 2 (m+k+4) ++ Y)) := by
    exact ⟨_,by simpa only [X,merge,show k+2+(m+2)=m+k+4 by omega] using h4⟩
  have h56 : Reach base (boundary 1 false [S 4] (U 2 (m+k+4) ++ Y))
      (boundary 1 true (U 5 (m+k+5)) Y) := by
    exact Reach.trans ⟨_,h5⟩ ⟨_,by simpa only [U,List.replicate_succ,rep_cons,List.cons_append] using h6⟩
  exact Reach.trans (Reach.trans (Reach.trans (Reach.trans h01 ⟨_,h2⟩) h3) h4') h56

/-- Strip two C-triplets to enter the already certified D-phase normalizer. -/
theorem toH (p n : Nat) (s : CTail) :
    Reach M37 (boundary 1 true (U 5 p) (Cword (n+2) s))
      (Raw14037DPhase.H 2 n s (U 6 (p+6) ++ [S 4])) := by
  let Y := Cword n s
  let R := S 3::S 2::S 2::Y
  have h0 := stepR base 1 3 false (S 3) (S 2) 1 (U 5 p) (S 2::S 2::R) (by rfl)
  have h1 := Raw14037TwoBank.cycle p R
  have h2 := Raw14037DEntry.normalize37 (p+4) Y
  have h01 : Reach base (boundary 1 true (U 5 p) (Cword (n+2) s))
      (boundary 3 false (U 5 (p+4)) (S 2::R)) := by
    exact Reach.trans ⟨_,by simpa only [R,Y,Cword,T,List.cons_append,List.append_assoc] using h0⟩ ⟨_,h1⟩
  have h : Reach M37 _ _ := Reach.trans (Reach.ext (M := M37) (fill_extends _ _) h01) ⟨_,h2⟩
  simpa only [Raw14037DPhase.H,R,Y,Cword,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
    show p+4+2=p+6 by omega] using h

#print axioms scanReturn
#print axioms threes
#print axioms fives
#print axioms toH
end Raw14037BExceptionReturn
