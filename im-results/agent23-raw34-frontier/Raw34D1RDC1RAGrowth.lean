import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent23Raw34C1RA
open BB6Coverage BB6Coverage.Agent31Pump
namespace M1
/-- 1RB0RE_1RC1LE_0RD0RA_1LC1RD_1LA1LF_0LB---. -/
def p : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | _,_ => none

def O : List Bool := [false,true,true]
def I : List Bool := [true,false,true]
def J : List Bool := [true,true,false]
def T : List Bool := [false,true]
def family (n : Nat) : Z0 := ⟨3,rep O (n+3)++T,[]⟩

theorem first : run0 p 56 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem prefix8 (L : List Bool) :
    run0 p 8 ⟨3,O++L,[]⟩ = some ⟨1,[true]++L,O⟩ := by rfl

theorem leftOne (L R : List Bool) :
    run0 p 5 ⟨1,I++L,O++R⟩ = some ⟨1,L,O++O++R⟩ := by rfl

theorem turn4 (R : List Bool) :
    run0 p 4 ⟨1,[],O++[false]++R⟩ = some ⟨3,O++T,R⟩ := by rfl

theorem rightOne (L R : List Bool) :
    run0 p 9 ⟨3,O++L,J++R⟩ = some ⟨3,O++O++L,R⟩ := by rfl

theorem finish9 (L : List Bool) :
    run0 p 9 ⟨3,O++L,[true,true]⟩ = some ⟨3,O++O++L,[]⟩ := by rfl

theorem rotateT (k : Nat) : rep O k ++ T = T ++ rep I k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,List.append_assoc,ih]
    rw [← List.append_assoc O T,show O++T=T++I by rfl,List.append_assoc]

theorem rotateJ (k : Nat) : rep O (k+1) = [false]++rep J k++[true,true] := by
  have h := rotate false [true,true] k
  change [false]++rep J k = rep O k++[false] at h
  rw [h,List.append_assoc]
  change O++rep O k = rep O k++O
  exact (rep_snoc O k).symm

theorem growth (n : Nat) : run0 p (14*n+54) (family n) = some (family (n+1)) := by
  have h1' : run0 p 8 (family n) = some ⟨1,rep I (n+3),O⟩ := by
    unfold family
    rw [show rep O (n+3)++T = O++(rep O (n+2)++T) by rfl,rotateT]
    exact prefix8 (T++rep I (n+2))
  have h2 := sweepL p 1 [] O I O 5 (by intro L R; simpa using leftOne L R) (n+3) [] []
  have h2' : run0 p (5*(n+3)) ⟨1,rep I (n+3),O⟩ = some ⟨1,[],rep O (n+4)⟩ := by
    simpa only [rep,List.nil_append,List.append_nil] using h2
  have h3 := turn4 (rep J (n+2)++[true,true])
  have h3' : run0 p 4 ⟨1,[],rep O (n+4)⟩ = some ⟨3,O++T,rep J (n+2)++[true,true]⟩ := by
    have h : rep O (n+4) = O++[false]++(rep J (n+2)++[true,true]) := by
      change O++rep O (n+3) = _
      rw [rotateJ (n+2)]; simp only [List.append_assoc]
    rw [h]; exact h3
  have h4 := sweepR p 3 O [] J O 9 (by intro L R; simpa using rightOne L R) (n+2) T [true,true]
  have h4' : run0 p (9*(n+2)) ⟨3,O++T,rep J (n+2)++[true,true]⟩ = some (⟨3,O++rep O (n+2)++T,[true,true]⟩ : Z0) := by
    simpa only [List.nil_append] using h4
  have h5 := finish9 (rep O (n+2)++T)
  have h5' : run0 p 9 ⟨3,O++rep O (n+2)++T,[true,true]⟩ = some (family (n+1)) := by
    simpa only [family,rep,List.append_assoc] using h5
  have h := join0 (join0 (join0 (join0 h1' h2') h3') h4') h5'
  rw [show 8+5*(n+3)+4+9*(n+2)+9=14*n+54 by omega] at h
  exact h
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 56 (fun n => 14*n+54) first (by intro n; omega) growth m hm

#print axioms never
end M1

namespace M33
/-- 1RB0RE_1RC---_0RD0RA_1LC1RD_1LE1LF_0LC0LA. -/
def p : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def U : List Bool := [true,true,true]
def T : List Bool := [true,false,true,true]
def family (n : Nat) : Z0 := ⟨3,[false]++rep U (n+1)++T,[]⟩

theorem first : run0 p 28 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem prefix8 (L : List Bool) :
    run0 p 8 ⟨3,[false]++U++L,[]⟩ = some ⟨0,L,[false,true,true,true,true]⟩ := by rfl

theorem leftOne (L R : List Bool) :
    run0 p 5 ⟨0,U++L,[false]++R⟩ = some ⟨0,L,[false]++U++R⟩ := by rfl

theorem turn15 (R : List Bool) :
    run0 p 15 ⟨0,T,[false]++R⟩ = some ⟨3,T,[true,true]++R⟩ := by rfl

theorem rightOne (L R : List Bool) :
    run0 p 1 ⟨3,[true]++L,[true]++R⟩ = some ⟨3,[true]++[true]++L,R⟩ := by rfl

theorem triple (k : Nat) : rep U k = rep [true] (3*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,ih,show 3*(k+1)=3*k+3 by omega]
    rfl

theorem repAdd (P : List Bool) (n m : Nat) : rep P (n+m) = rep P n ++ rep P m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [show n+1+m=(n+m)+1 by omega,rep,ih,rep,List.append_assoc]

theorem rightWord (n : Nat) : [true,true]++(rep U n++[true,true,true,true]) = rep [true] (3*n+6) := by
  rw [triple,show 3*n+6=2+(3*n+4) by omega,repAdd,repAdd]
  rfl

theorem growth (n : Nat) : run0 p (8*n+30) (family n) = some (family (n+1)) := by
  have h1 : run0 p 8 (family n) = some ⟨0,rep U n++T,[false,true,true,true,true]⟩ := by
    simpa only [family,rep,List.append_assoc] using prefix8 (rep U n++T)
  have h2 := sweepL p 0 [] [false] U U 5 (by intro L R; simpa using leftOne L R) n T [true,true,true,true]
  have h2' : run0 p (5*n) ⟨0,rep U n++T,[false,true,true,true,true]⟩ = some ⟨0,T,[false]++(rep U n++[true,true,true,true])⟩ := by
    simpa only [List.nil_append,List.append_assoc,List.cons_append] using h2
  have h3 := turn15 (rep U n++[true,true,true,true])
  rw [rightWord] at h3
  have h4 := sweepR p 3 [true] [] [true] [true] 1 (by intro L R; simpa using rightOne L R) (3*n+6) [false,true,true] []
  have h4' : run0 p (3*n+6) ⟨3,T,rep [true] (3*n+6)⟩ = some ⟨3,[true]++rep [true] (3*n+6)++[false,true,true],[]⟩ := by
    simpa only [Nat.one_mul,List.nil_append,List.append_nil,T,List.cons_append] using h4
  have h5 : run0 p 1 ⟨3,[true]++rep [true] (3*n+6)++[false,true,true],[]⟩ = some (family (n+1)) := by
    unfold family
    rw [triple,show 3*(n+1+1)=3*n+6 by omega]
    have h := rep_snoc [true] (3*n+6)
    change some (⟨3,[false]++([true]++(rep [true] (3*n+6)++[false,true,true])),[]⟩ : Z0) = _
    rw [← List.append_assoc [true],← h]
    simp only [List.append_assoc,T,List.cons_append,List.nil_append]
  have h := join0 (join0 (join0 (join0 h1 h2') h3) h4') h5
  rw [show 8+5*n+15+(3*n+6)+1=8*n+30 by omega] at h
  exact h
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 28 (fun n => 8*n+30) first (by intro n; omega) growth m hm

#print axioms never
end M33
#print axioms M1.growth
#print axioms M33.growth
end BB6.Agent23Raw34C1RA
