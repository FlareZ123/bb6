import SweepPumping

namespace BB6.Agent26F126GapDrain
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact November 29 representative 174 (zero-based), historical family F126. -/
def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true  => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true  => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,true,0⟩)
  | 3,true  => some (some ⟨false,false,4⟩)
  | 4,false => some none
  | 4,true  => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | 5,true  => some (some ⟨false,false,0⟩)
  | _,_ => none

def pair := [true,true]
def zp := [false,false]
def one3 := [true,true,true]
def one4 := [true,true,true,true]
def one5 := [true,true,true,true,true]
def one6 := [true,true,true,true,true,true]
def one10 := [true,true,true,true,true,true,true,true,true,true]
def zero4 := [false,false,false,false]

def rightBlank (w : List Bool) : Z0 := ⟨0,false::w,[]⟩

private theorem pair_three (k : Nat) : rep pair k ++ one3 = one3 ++ rep pair k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,List.append_assoc,ih]
    rfl

private theorem leftA (L R : List Bool) :
    run0 p 8 ⟨0,[]++pair++L,[false,true,false]++R⟩ =
      some ⟨0,[]++L,[false,true,false]++pair++R⟩ := by rfl

private theorem leftF (L R : List Bool) :
    run0 p 8 ⟨5,[]++pair++L,[true,false]++R⟩ =
      some ⟨5,[]++L,[true,false]++pair++R⟩ := by rfl

private theorem rightA (L R : List Bool) :
    run0 p 2 ⟨0,one10++L,[]++pair++R⟩ =
      some ⟨0,one10++pair++L,[]++R⟩ := by rfl

private theorem rightB (L R : List Bool) :
    run0 p 2 ⟨1,[true]++L,[]++pair++R⟩ =
      some ⟨1,[true]++zp++L,[]++R⟩ := by rfl

/-- Even unary suffix: consume four preceding zeros, add six ones.
    The remainder of the tape is arbitrary and untouched. -/
theorem even_gap (k : Nat) (tail : List Bool) :
    run0 p (10*k+28) (rightBlank (one4++rep pair k++zero4++tail)) =
      some (rightBlank (one10++rep pair k++tail)) := by
  have h0 : run0 p 9 (rightBlank (one4++rep pair k++zero4++tail)) =
      some ⟨0,rep pair k++zero4++tail,[false,true,false]++one3⟩ := by rfl
  have h1 : run0 p (8*k) ⟨0,rep pair k++zero4++tail,[false,true,false]++one3⟩ =
      some ⟨0,zero4++tail,[false,true,false]++one3++rep pair k⟩ := by
    have H := sweepL p 0 [] [false,true,false] pair pair 8 leftA k (zero4++tail) one3
    simp only [List.append_assoc,List.nil_append] at H
    rw [pair_three k] at H
    simpa only [List.append_assoc,List.nil_append] using H
  have h2 : run0 p 14 ⟨0,zero4++tail,[false,true,false]++one3++rep pair k⟩ =
      some ⟨0,one6++tail,one4++rep pair k⟩ := by rfl
  have h3 : run0 p 4 ⟨0,one6++tail,one4++rep pair k⟩ =
      some ⟨0,one10++tail,rep pair k⟩ := by rfl
  have h4 : run0 p (2*k) ⟨0,one10++tail,rep pair k⟩ =
      some ⟨0,one10++rep pair k++tail,[]⟩ := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using
      sweepR p 0 one10 [] pair pair 2 rightA k tail []
  have h5 : run0 p 1 ⟨0,one10++rep pair k++tail,[]⟩ =
      some (rightBlank (one10++rep pair k++tail)) := by rfl
  have H := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5
  simpa only [show 9+8*k+14+4+2*k+1=10*k+28 by omega] using H

/-- Odd unary suffix: consume four preceding zeros, introduce a gap of
    length 2*k+1 and a six-one block, with a three-one right tip. -/
theorem odd_gap (k : Nat) (tail : List Bool) :
    run0 p (10*k+25) (rightBlank (one3++rep pair k++zero4++tail)) =
      some (rightBlank (one3++[false]++rep zp k++one6++tail)) := by
  have h0 : run0 p 8 (rightBlank (one3++rep pair k++zero4++tail)) =
      some ⟨5,rep pair k++zero4++tail,[true,false]++one3⟩ := by rfl
  have h1 : run0 p (8*k) ⟨5,rep pair k++zero4++tail,[true,false]++one3⟩ =
      some ⟨5,zero4++tail,[true,false]++one3++rep pair k⟩ := by
    have H := sweepL p 5 [] [true,false] pair pair 8 leftF k (zero4++tail) one3
    simp only [List.append_assoc,List.nil_append] at H
    rw [pair_three k] at H
    simpa only [List.append_assoc,List.nil_append] using H
  have h2 : run0 p 8 ⟨5,zero4++tail,[true,false]++one3++rep pair k⟩ =
      some ⟨0,[false]++one5++tail,one3++rep pair k⟩ := by rfl
  have h3 : run0 p 3 ⟨0,[false]++one5++tail,one3++rep pair k⟩ =
      some ⟨1,[true]++zp++one6++tail,rep pair k⟩ := by rfl
  have h4 : run0 p (2*k) ⟨1,[true]++zp++one6++tail,rep pair k⟩ =
      some ⟨1,[true]++zp++rep zp k++one6++tail,[]⟩ := by
    have H := sweepR p 1 [true] [] pair zp 2 rightB k (zp++one6++tail) []
    simp only [List.nil_append,List.append_nil,List.append_assoc] at H ⊢
    rw [← List.append_assoc (rep zp k) zp,rep_snoc] at H
    exact H
  have h5 : run0 p 6 ⟨1,[true]++zp++rep zp k++one6++tail,[]⟩ =
      some (rightBlank (one3++[false]++rep zp k++one6++tail)) := by rfl
  have H := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5
  simpa only [show 8+8*k+8+3+2*k+6=10*k+25 by omega] using H

#print axioms even_gap
#print axioms odd_gap
end BB6.Agent26F126GapDrain
