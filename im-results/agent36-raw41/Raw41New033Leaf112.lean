import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child033Leaf112
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none

def C (l r : List Bool) : Z0 := ⟨2,l,r⟩
def D (l r : List Bool) : Z0 := ⟨3,l,r⟩
def O (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n

theorem enter (L R : List Bool) :
    run0 table 6 (C (false::L) ([true,true,false,true]++R)) =
      some (C ([true,true,true,false,false]++L) R) := by rfl

theorem rightOne (L R : List Bool) :
    run0 table 1 (C (true::L) (true::R)) = some (C (true::false::L) R) := by rfl

theorem rightSweep (n : Nat) (L : List Bool) :
    run0 table n (C (true::L) (O n)) = some (C (true::(Z n++L)) []) := by
  simpa only [C,O,Z,List.append_nil,List.nil_append,List.cons_append,Nat.one_mul] using
    sweepR table 2 [true] [] [true] [false] 1 rightOne n L []

theorem rightTurn (L : List Bool) :
    run0 table 2 (C (true::L) []) = some (D (false::false::false::L) []) := by rfl

theorem leftOne (L R : List Bool) :
    run0 table 1 (D (false::false::L) R) = some (D (false::L) (true::R)) := by rfl

theorem leftSweep (n : Nat) (L : List Bool) :
    run0 table n (D (false::(Z n++L)) []) = some (D (false::L) (O n)) := by
  simpa only [D,O,Z,List.append_nil,List.nil_append,List.cons_append,Nat.one_mul] using
    sweepL table 3 [false] [] [false] [true] 1 leftOne n L []

theorem leftLast (L R : List Bool) :
    run0 table 1 (D (false::L) R) = some (D L (true::R)) := by rfl

theorem turn (L R : List Bool) :
    run0 table 8 (D ([true,true,false,false]++L) (true::true::R)) =
      some (C (false::false::L) ([true,true,false,true]++R)) := by rfl

theorem stepFamily (n : Nat) (L : List Bool) :
    run0 table (2*n+19) (C (false::L) ([true,true,false]++O (n+1))) =
      some (C (false::false::L) ([true,true,false]++O (n+2))) := by
  have h1 := enter L (O n)
  have h2 := rightSweep n ([true,true,false,false]++L)
  have h3 := rightTurn (Z n++([true,true,false,false]++L))
  have h4 := leftSweep (n+2) ([true,true,false,false]++L)
  have h5 := leftLast ([true,true,false,false]++L) (O (n+2))
  have h6 := turn L (O (n+1))
  have h34 := join0 h3 (by simpa only [Z,rep,List.cons_append,List.nil_append] using h4)
  have h345 := join0 h34 h5
  have h3456 := join0 h345 h6
  have h := join0 (join0 h1 h2) h3456
  simpa only [O,rep,List.cons_append,List.nil_append,List.append_assoc,
    show 6+n+(2+(n+2)+1+8)=2*n+19 by omega] using h

def family (n : Nat) : Z0 := C (Z (n+2)) ([true,true,false]++O (n+2))
def cost (n : Nat) : Nat := 2*n+21

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h := stepFamily (n+1) (Z (n+1))
  simpa only [family,cost,Z,O,rep,List.cons_append,List.nil_append,
    show n+1+2=n+1+1+1 by omega,show 2*(n+1)+19=2*n+21 by omega] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 32 cost _ _ growth m hm
  · rfl
  · intro n; unfold cost; omega

#print axioms growth
#print axioms never
end BB6.Agent36Raw41Child033Leaf112
