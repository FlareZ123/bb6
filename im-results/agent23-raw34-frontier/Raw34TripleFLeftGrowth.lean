import SweepPumping

namespace BB6Coverage.Agent23TripleFLeft
open BB6Coverage Agent31Pump

/-- Raw34 D1=1RD, C1=0RB, B1=0RE, final non-FAR leaf.
    F0 remains genuinely unassigned. -/
def p : PartialMachine := fun (q,s) =>
  match q.val,s with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def T : List Bool := [true,true,true]
def family (n : Nat) : Z0 :=
  ⟨5,[true],[false,true] ++ rep T (n+1)⟩
def mid (n m : Nat) : Z0 :=
  ⟨5,[true,true] ++ rep T n ++ [false,true,true],
      [false] ++ rep T (m+1)⟩

theorem first : run0 p 14 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem rightOne (L R : List Bool) :
    run0 p 3 ⟨3,[true]++L,T++R⟩ =
      some ⟨3,[true]++T++L,R⟩ := by rfl

theorem startPhase (n : Nat) :
    run0 p (3*n+15) (family n) = some (mid n 0) := by
  have h1 : run0 p 4 (family n) =
      some ⟨3,[true,false,true,true],rep T (n+1)⟩ := by rfl
  have e : rep T (n+1) = rep T n ++ T := (rep_snoc T n).symm
  rw [e] at h1
  have h2 := sweepR p 3 [true] [] T T 3 rightOne n [false,true,true] T
  have h3 : run0 p 3 ⟨3,[true]++rep T n++[false,true,true],T⟩ =
      some ⟨3,[true,true,true,true]++rep T n++[false,true,true],[]⟩ := by rfl
  have h4 : run0 p 8 ⟨3,[true,true,true,true]++rep T n++[false,true,true],[]⟩ =
      some (mid n 0) := by rfl
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 4+3*n+3+8=3*n+15 by omega] at H
  exact H

theorem midStep (n m : Nat) :
    run0 p 9 (mid (n+1) m) = some (mid n (m+1)) := by rfl

theorem midSweep (n m : Nat) :
    run0 p (9*n) (mid n m) = some (mid 0 (m+n)) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    have H := join0 (midStep n m) (ih (m+1))
    rw [show 9+9*n=9*(n+1) by omega,show m+1+n=m+(n+1) by omega] at H
    exact H

theorem finish (n : Nat) :
    run0 p 10 (mid 0 n) = some (family (n+1)) := by rfl

theorem growth (n : Nat) :
    run0 p (12*n+25) (family n) = some (family (n+1)) := by
  have h2 : run0 p (9*n) (mid n 0) = some (mid 0 n) := by
    simpa using midSweep n 0
  have H := join0 (join0 (startPhase n) h2) (finish n)
  rw [show (3*n+15)+9*n+10=12*n+25 by omega] at H
  exact H

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 14 (fun n => 12*n+25) first (by omega) growth m hm

#print axioms growth
#print axioms never
end BB6Coverage.Agent23TripleFLeft
