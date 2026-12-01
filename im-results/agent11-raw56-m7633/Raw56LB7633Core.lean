import SweepPumping

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent11Raw56.LB7633
open BB6Coverage BB6Coverage.Agent31Pump

-- Literal 1RB1RA_1RC0LE_0RD1RF_1LD1LE_0RA0LB_---0RB.
def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none

abbrev W := List Bool
abbrev o (n : Nat) : W := rep [true] n
abbrev z (n : Nat) : W := rep [false] n
abbrev B (L R : W) : Z0 := ⟨1,false::L,R⟩

-- Blank first entry, followed by the four z=1 cases.
theorem entry : run0 p 1 ⟨0,[],[]⟩ = some (B [true] []) := rfl

theorem hole (L R : W) : run0 p 2 (B L (true::false::R)) =
    some ⟨5,false::true::true::L,R⟩ := rfl

theorem hole_undefined (L R : W) : run0 p 3 (B L (true::false::R)) = none := rfl

theorem short2 (L R : W) : run0 p 3 (B L (true::true::false::R)) =
    some (B (false::true::true::L) R) := rfl

theorem short3 (L R : W) : run0 p 6 (B L (true::true::true::false::R)) =
    some (B (true::false::true::true::L) R) := rfl

theorem short4 (L R : W) : run0 p 8 (B L (true::true::true::true::R)) =
    some (B (true::true::L) (false::false::R)) := rfl

-- z=2 enters the A scan; z>=3 enters the alternating left erasure.
theorem doubleZero (L R : W) : run0 p 4 (B L (false::true::R)) =
    some ⟨0,true::false::true::L,R⟩ := rfl

theorem tripleZero (L R : W) : run0 p 5 (B L (false::false::R)) =
    some ⟨4,L,true::true::true::R⟩ := rfl

theorem Ezero (L R : W) : run0 p 1 ⟨4,false::L,true::R⟩ =
    some ⟨0,true::false::L,R⟩ := rfl

theorem EzeroBlank (R : W) : run0 p 1 ⟨4,[],true::R⟩ =
    some ⟨0,true::false::[],R⟩ := rfl

theorem Eturn (L R : W) : run0 p 2 ⟨4,false::L,false::false::R⟩ =
    some (B (true::false::L) R) := rfl

theorem EturnBlank (R : W) : run0 p 2 ⟨4,[],false::false::R⟩ =
    some (B [true,false] R) := rfl

-- Run arithmetic: concatenation of identical blocks.
theorem rep_add (P : W) (m n : Nat) : rep P (m+n) = rep P m ++ rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.succ_add,rep,rep,ih,List.append_assoc]

theorem rep_double (b : Bool) (n : Nat) : rep [b,b] n = rep [b] (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 2*(n+1)=2+2*n by omega,rep_add]
    rfl

-- Both B and E erase two ones with the state restored.
theorem erasePairs (q : Fin 6) (hq : q = 1 ∨ q = 4) (n : Nat) (L R : W) :
    run0 p (2*n) ⟨q,o (2*n) ++ L,R⟩ = some ⟨q,L,z (2*n) ++ R⟩ := by
  have h : ∀ L R : W, run0 p 2 ⟨q,[true,true]++L,R⟩ =
      some ⟨q,L,[false,false]++R⟩ := by
    rcases hq with h|h <;> subst q <;> intros <;> rfl
  simpa only [List.nil_append,rep_double] using
    sweepL p q [] [] [true,true] [false,false] 2 h n L R

theorem eraseEOdd (n : Nat) (L R : W) :
    run0 p (2*n+1) ⟨4,o (2*n+1) ++ L,R⟩ = some ⟨1,L,z (2*n+1) ++ R⟩ := by
  have h := erasePairs 4 (Or.inr rfl) n (true::L) R
  have h' : run0 p 1 ⟨4,true::L,z (2*n) ++ R⟩ = some ⟨1,L,false::(z (2*n) ++ R)⟩ := rfl
  have g := join0 h h'
  have hO : o (2*n+1) ++ L = o (2*n) ++ true::L := by
    unfold o
    rw [rep_add,List.append_assoc]
    rfl
  rw [hO]
  exact g

theorem advanceA (n : Nat) (b : Bool) (L R : W) :
    run0 p (n+2) ⟨0,true::L,o n ++ false::b::R⟩ =
      some ⟨1,b::(o (n+2) ++ L),R⟩ := by
  have h : run0 p n ⟨0,true::L,o n ++ false::b::R⟩ =
      some ⟨0,true::(o n ++ L),false::b::R⟩ := by
    simpa only [List.nil_append,List.cons_append,Nat.one_mul] using
      sweepR p 0 [true] [] [true] [true] 1 (by intro L R; rfl) n L (false::b::R)
  have h' : run0 p 2 ⟨0,true::(o n ++ L),false::b::R⟩ =
      some ⟨1,b::true::true::(o n ++ L),R⟩ := rfl
  have g := join0 h h'
  exact g

theorem eraseBOdd (n : Nat) (L R : W) :
    run0 p (2*n+1) ⟨1,o (2*n+1) ++ L,R⟩ = some ⟨4,L,z (2*n+1) ++ R⟩ := by
  have h := erasePairs 1 (Or.inl rfl) n (true::L) R
  have h' : run0 p 1 ⟨1,true::L,z (2*n) ++ R⟩ = some ⟨4,L,false::(z (2*n) ++ R)⟩ := rfl
  have g := join0 h h'
  have hO : o (2*n+1) ++ L = o (2*n) ++ true::L := by
    unfold o
    rw [rep_add,List.append_assoc]
    rfl
  rw [hO]
  exact g

-- The two alternating-erasure returns from a triple of zeros.
theorem tripleOdd (n : Nat) (L R : W) :
    run0 p (2*n+6) (B (o (2*n+1) ++ false::L) (false::false::R)) =
      some (B L (z (2*n+1) ++ true::true::true::R)) := by
  have g := join0 (tripleZero (o (2*n+1) ++ false::L) R)
    (eraseEOdd n (false::L) (true::true::true::R))
  rw [show 5+(2*n+1)=2*n+6 by omega] at g
  exact g

theorem tripleEven (n : Nat) (L R : W) :
    run0 p (2*n+9) (B (o (2*n+2) ++ false::L) (false::false::R)) =
      some (B (true::false::L) (z (2*n) ++ true::true::true::R)) := by
  have g := join0 (tripleZero (o (2*n+2) ++ false::L) R)
    (erasePairs 4 (Or.inr rfl) (n+1) (false::L) (true::true::true::R))
  rw [show 2*(n+1)=2*n+2 by omega] at g
  have g' := join0 g (Eturn L (z (2*n) ++ true::true::true::R))
  rw [show 5+(2*n+2)+2=2*n+9 by omega] at g'
  exact g'

theorem tripleWithZero (L R : W) :
    run0 p 6 (B (false::L) (false::false::R)) =
      some ⟨0,true::false::L,true::true::R⟩ := rfl

-- Complete A scan; a following one forces a left erasure of the new run.
theorem finishAZero (n : Nat) (L R : W) :
    run0 p (n+2) ⟨0,true::false::L,o n ++ false::false::R⟩ =
      some (B (o (n+2) ++ false::L) R) := advanceA n false (false::L) R

theorem finishAEven (n : Nat) (L R : W) :
    run0 p (4*n+7) ⟨0,true::false::L,o (2*n+1) ++ false::true::R⟩ =
      some (B L (z (2*n+4) ++ R)) := by
  have h := advanceA (2*n+1) true (false::L) R
  have h' := erasePairs 1 (Or.inl rfl) (n+2) (false::L) R
  rw [show 2*(n+2)=2*n+4 by omega] at h'
  have g := join0 h h'
  rw [show (2*n+1+2)+(2*n+4)=4*n+7 by omega] at g
  exact g

theorem finishAOdd (n : Nat) (L R : W) :
    run0 p (4*n+7) ⟨0,true::false::L,o (2*n) ++ false::true::R⟩ =
      some (B (true::false::L) (z (2*n+1) ++ R)) := by
  have h := advanceA (2*n) true (false::L) R
  have h' := eraseBOdd (n+1) (false::L) R
  rw [show 2*(n+1)+1=2*n+3 by omega] at h'
  have g := join0 h h'
  have g' := join0 g (Eturn L (z (2*n+1) ++ R))
  rw [show (2*n+2)+(2*n+3)+2=4*n+7 by omega] at g'
  exact g'

#print axioms hole_undefined
#print axioms tripleOdd
#print axioms tripleEven
#print axioms finishAZero
#print axioms finishAEven
#print axioms finishAOdd
end BB6.Agent11Raw56.LB7633
