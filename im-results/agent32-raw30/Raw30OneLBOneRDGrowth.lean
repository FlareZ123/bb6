import SweepPumping

namespace BB6.Agent32Raw30OneLBOneRDGrowth
open BB6Coverage BB6Coverage.Agent31Pump

def P (n : Nat) := rep [true,true] n
def O (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n

theorem pair_rep (b : Bool) (k : Nat) :
    rep [b,b] k = rep [b] (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega]
    change b::b::rep [b,b] k = b::b::rep [b] (2*k)
    rw [ih]

theorem z_shift (n : Nat) (L : List Bool) :
    Z n ++ false::L = Z (n+1) ++ L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::(Z n ++ false::L) = false::(Z (n+1) ++ L)
    rw [ih]

namespace Single
-- 1RB---1RC1RD0RD1LB1LB0RE1LE0LF0LA0LB
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨0,[],false::false::P (2*n+2)⟩

theorem entry : run0 table 20 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem first (R : List Bool) :
    run0 table 6 ⟨0,[],false::false::true::true::R⟩ =
      some ⟨0,[false,true,true],false::false::R⟩ := by rfl

theorem forward (n : Nat) :
    run0 table (6+6*(2*n+1)) (family n) =
      some ⟨0,false::P (2*n+2),[false,false]⟩ := by
  have H := sweepR table 0 [false] [false,false] [true,true] [true,true] 6
    (by intro L R; rfl) (2*n+1) [true,true] []
  simp only [List.nil_append,List.append_nil] at H
  have J := join0 (first (P (2*n+1))) H
  unfold family
  change run0 table (6+6*(2*n+1)) ⟨0,[],false::false::P (2*n+2)⟩ =
    some ⟨0,false::([true,true]++P (2*n+1)),[false,false]⟩
  rw [List.append_assoc,rep_snoc] at J
  exact J

theorem turn (L : List Bool) :
    run0 table 11 ⟨0,false::L,[false,false]⟩ =
      some ⟨5,true::true::L,[false,true,true]⟩ := by rfl

theorem backward (n : Nat) :
    run0 table (8*(2*n+3)) ⟨5,P (2*n+3),[false,true,true]⟩ =
      some ⟨5,[],false::P (2*n+4)⟩ := by
  have H := sweepL table 5 [] [false] [true,true] [true,true] 8
    (by intro L R; rfl) (2*n+3) [] [true,true]
  simp only [List.nil_append,List.append_nil] at H
  rw [List.append_assoc,rep_snoc] at H
  exact H

theorem exit (R : List Bool) :
    run0 table 1 ⟨5,[],false::R⟩ = some ⟨0,[],false::false::R⟩ := by rfl

theorem growth (n : Nat) :
    run0 table (28*n+48) (family n) = some (family (n+1)) := by
  have H := join0 (forward n) (turn (P (2*n+2)))
  have J := join0 H (backward n)
  have K := join0 J (exit (P (2*n+4)))
  unfold family
  rw [show 2*(n+1)+2=2*n+4 by omega]
  simpa only [family,show 6+6*(2*n+1)+11+8*(2*n+3)+1=28*n+48 by omega] using K

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 20 (fun n => 28*n+48) entry
    (by intro n; omega) growth m hm

#print axioms never
end Single

namespace Pair
-- 1RB---1RC1RD0RD1LB1LB0RE1LF1LC1LE{0LA,1LA}
def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨v,false,0⟩)
  | _,_ => none

def family (v : Bool) (n : Nat) : Z0 :=
  ⟨0,[],v::true::true::O (4*n+3)⟩

def prepCost (v : Bool) : Nat := if v then 3 else 5

def cost (v : Bool) (n : Nat) : Nat := 32*n+55+prepCost v

theorem entry (v : Bool) :
    run0 (table v) 29 ⟨0,[],[]⟩ = some (family v 0) := by cases v <;> rfl

theorem prep (v : Bool) (R : List Bool) :
    run0 (table v) (prepCost v) ⟨0,[],v::true::true::R⟩ =
      some ⟨4,[true,false,true,true],R⟩ := by cases v <;> rfl

theorem rightDrain (v : Bool) (k : Nat) (L : List Bool) :
    run0 (table v) (3*k+3) ⟨4,true::false::L,O k⟩ =
      some ⟨4,Z (k+3)++L,[]⟩ := by
  have H := sweepR (table v) 4 [true,false] [] [true] [false] 3
    (by intro L R; cases v <;> rfl) k L []
  simp only [List.nil_append,List.append_nil] at H
  have term (X : List Bool) :
      run0 (table v) 3 ⟨4,true::false::X,[]⟩ = some ⟨4,false::false::false::X,[]⟩ := by
    cases v <;> rfl
  exact join0 H (term (Z k++L))

theorem leftDrain (v : Bool) (k : Nat) (L R : List Bool) :
    run0 (table v) (2*k) ⟨4,Z (2*k)++L,R⟩ =
      some ⟨4,L,O (2*k)++R⟩ := by
  have H := sweepL (table v) 4 [] [] [false,false] [true,true] 2
    (by intro L R; cases v <;> rfl) k L R
  simp only [List.nil_append,pair_rep] at H
  exact H

theorem prep2 (v : Bool) (R : List Bool) :
    run0 (table v) 6 ⟨4,[true,true],R⟩ =
      some ⟨4,[true,false,true],R⟩ := by cases v <;> rfl

theorem exit (v : Bool) (R : List Bool) :
    run0 (table v) 2 ⟨4,[false,true],R⟩ =
      some ⟨0,[],v::true::R⟩ := by cases v <;> rfl

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (cost v n) (family v n) = some (family v (n+1)) := by
  have H := rightDrain v (4*n+3) [true,true]
  rw [show 4*n+3+3=2*(2*n+3) by omega] at H
  have J := join0 (prep v (O (4*n+3))) H
  have K := leftDrain v (2*n+3) [true,true] []
  simp only [List.append_nil] at K
  have A := join0 J K
  have B := join0 A (prep2 v (O (2*(2*n+3))))
  have C := rightDrain v (2*(2*n+3)) [true]
  rw [show 2*(2*n+3)+3=2*(2*n+4)+1 by omega] at C
  rw [← z_shift] at C
  have D := join0 B C
  have E := leftDrain v (2*n+4) [false,true] []
  simp only [List.append_nil] at E
  have F := join0 D E
  have G := join0 F (exit v (O (2*(2*n+4))))
  unfold family cost
  rw [show 4*(n+1)+3=4*n+7 by omega]
  have hc : prepCost v+(3*(4*n+3)+3)+2*(2*n+3)+6+
      (3*(2*(2*n+3))+3)+2*(2*n+4)+2 = 32*n+55+prepCost v := by omega
  rw [hc,show 2*(2*n+4)=4*n+8 by omega] at G
  exact G

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (family v) 29 (cost v) (entry v)
    (by intro n; unfold cost; omega) (growth v) m hm

#print axioms never
end Pair
end BB6.Agent32Raw30OneLBOneRDGrowth
