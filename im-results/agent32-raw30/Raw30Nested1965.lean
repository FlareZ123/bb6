import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30Nested1965
open BB6Coverage BB6Coverage.Agent31Pump
-- Literal table 1RB---1RC1LE0RD0LB1LB0RF1LC0LF1RA1RD
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,true,3⟩)
  | _,_ => none
def P (a : Nat) := rep [false,true,false,true,false,true,false,true] a
def O (a : Nat) := rep [true,true,true,true,true,true,true,true] a
def V (a : Nat) := rep [true,false,true,false,true,false,true,false] a
def J (b' : Nat) := rep [false,true,false,true] b'
def U (k : Nat) := rep [true] k
theorem start6 (L : List Bool) :
    run0 table 6 ⟨0, [false,true,false,true] ++ L, []⟩ =
      some ⟨1, [true,true,true,true,false,true] ++ L, [false]⟩ := rfl
theorem left32 (L R : List Bool) :
    run0 table 32 ⟨1, [true,true,true,true,false,true] ++ [false,true,false,true,false,true,false,true] ++ L, R⟩ =
      some ⟨1, [true,true,true,true,false,true] ++ L, [true,true,true,true,true,true,true,true] ++ R⟩ := rfl
theorem innerMid (Z R : List Bool) :
    run0 table 34 ⟨1, [true,true,true,true,false,true] ++ [false,false,true,true,false,true,false,true,false,true] ++ Z, R⟩ =
      some ⟨3, [true,false,true,true,false,true] ++ Z, [true,true,true,true,true,true,true,true,true,true] ++ R⟩ := rfl
theorem innerSweep (L R : List Bool) :
    run0 table 8 ⟨3, [true] ++ L, [true,true,true,true,true,true,true,true,true,true] ++ [true,true,true,true,true,true,true,true] ++ R⟩ =
      some ⟨3, [true] ++ [true,false,true,false,true,false,true,false] ++ L, [true,true,true,true,true,true,true,true,true,true] ++ R⟩ := rfl
theorem innerEnd (L : List Bool) :
    run0 table 12 ⟨3, [true] ++ L, [true,true,true,true,true,true,true,true,true,true,false]⟩ =
      some ⟨0, [false,true,false,true,false,true,false,true,false,true,false,true,false] ++ L, []⟩ := rfl
theorem innerReturn (a : Nat) (Z : List Bool) :
    run0 table (40*a+52) ⟨0,[false,true,false,true] ++ P a ++ [false,false,true,true,false,true,false,true,false,true] ++ Z,[]⟩ =
      some ⟨0,[false,true,false,true,false,true,false,true,false,true,false,true,false] ++ V a ++ [false,true,true,false,true] ++ Z,[]⟩ := by
  have h := start6 (P a ++ [false,false,true,true,false,true,false,true,false,true] ++ Z)
  have g := sweepL table 1 [true,true,true,true,false,true] [] [false,true,false,true,false,true,false,true] [true,true,true,true,true,true,true,true] 32 left32 a ([false,false,true,true,false,true,false,true,false,true]++Z) [false]
  have g' : run0 table (32*a) ⟨1,[true,true,true,true,false,true] ++ P a ++ [false,false,true,true,false,true,false,true,false,true] ++ Z,[false]⟩ =
      some ⟨1,[true,true,true,true,false,true] ++ [false,false,true,true,false,true,false,true,false,true] ++ Z,O a ++ [false]⟩ := by
    simpa only [P,O,List.nil_append,List.append_assoc] using g
  have h' : run0 table 6 ⟨0,[false,true,false,true] ++ P a ++ [false,false,true,true,false,true,false,true,false,true] ++ Z,[]⟩ =
      some ⟨1,[true,true,true,true,false,true] ++ P a ++ [false,false,true,true,false,true,false,true,false,true] ++ Z,[false]⟩ := by simpa only [List.append_assoc] using h
  have hg := join0 h' g'
  have j := innerMid Z (O a ++ [false])
  have j' : run0 table 34 ⟨1,[true,true,true,true,false,true] ++ [false,false,true,true,false,true,false,true,false,true] ++ Z,O a ++ [false]⟩ =
      some ⟨3,[true,false,true,true,false,true] ++ Z,[true,true,true,true,true,true,true,true,true,true] ++ O a ++ [false]⟩ := by
    simpa only [List.append_assoc] using j
  have hgj := join0 hg j'
  have k := sweepR table 3 [true] [true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true] [true,false,true,false,true,false,true,false] 8 innerSweep a ([false,true,true,false,true]++Z) [false]
  have k' : run0 table (8*a) ⟨3,[true,false,true,true,false,true] ++ Z,[true,true,true,true,true,true,true,true,true,true] ++ O a ++ [false]⟩ =
      some ⟨3,[true] ++ V a ++ [false,true,true,false,true] ++ Z,[true,true,true,true,true,true,true,true,true,true,false]⟩ := by
    simpa only [O,V,List.append_assoc,List.cons_append,List.nil_append] using k
  have l := innerEnd (V a ++ [false,true,true,false,true] ++ Z)
  have l' : run0 table 12 ⟨3,[true] ++ V a ++ [false,true,true,false,true] ++ Z,[true,true,true,true,true,true,true,true,true,true,false]⟩ =
      some ⟨0,[false,true,false,true,false,true,false,true,false,true,false,true,false] ++ V a ++ [false,true,true,false,true] ++ Z,[]⟩ := by simpa only [List.append_assoc] using l
  have H := join0 (join0 hgj k') l'
  rw [show 6+32*a+34+8*a+12=40*a+52 by omega] at H
  exact H
theorem lastMid (Z R : List Bool) :
    run0 table 34 ⟨1, [true,true,true,true,false,true] ++ [false,false,true,true,false,true,false,false] ++ Z, R⟩ =
      some ⟨3, [true,false,true,false] ++ Z, [true,true,true,true,true,true,true,true,true,true] ++ R⟩ := rfl
theorem lastSweep (L R : List Bool) :
    run0 table 8 ⟨3, [true] ++ L, [true,true,true,true,true,true,true,true,true,true] ++ [true,true,true,true,true,true,true,true] ++ R⟩ =
      some ⟨3, [true] ++ [true,false,true,false,true,false,true,false] ++ L, [true,true,true,true,true,true,true,true,true,true] ++ R⟩ := rfl
theorem lastEnd (L : List Bool) :
    run0 table 12 ⟨3, [true] ++ L, [true,true,true,true,true,true,true,true,true,true,false]⟩ =
      some ⟨0, [false,true,false,true,false,true,false,true,false,true,false,true,false] ++ L, []⟩ := rfl
theorem lastReturn (a : Nat) (Z : List Bool) :
    run0 table (40*a+52) ⟨0,[false,true,false,true] ++ P a ++ [false,false,true,true,false,true,false,false] ++ Z,[]⟩ =
      some ⟨0,[false,true,false,true,false,true,false,true,false,true,false,true,false] ++ V a ++ [false,true,false] ++ Z,[]⟩ := by
  have h := start6 (P a ++ [false,false,true,true,false,true,false,false] ++ Z)
  have g := sweepL table 1 [true,true,true,true,false,true] [] [false,true,false,true,false,true,false,true] [true,true,true,true,true,true,true,true] 32 left32 a ([false,false,true,true,false,true,false,false]++Z) [false]
  have g' : run0 table (32*a) ⟨1,[true,true,true,true,false,true] ++ P a ++ [false,false,true,true,false,true,false,false] ++ Z,[false]⟩ =
      some ⟨1,[true,true,true,true,false,true] ++ [false,false,true,true,false,true,false,false] ++ Z,O a ++ [false]⟩ := by
    simpa only [P,O,List.nil_append,List.append_assoc] using g
  have h' : run0 table 6 ⟨0,[false,true,false,true] ++ P a ++ [false,false,true,true,false,true,false,false] ++ Z,[]⟩ =
      some ⟨1,[true,true,true,true,false,true] ++ P a ++ [false,false,true,true,false,true,false,false] ++ Z,[false]⟩ := by simpa only [List.append_assoc] using h
  have hg := join0 h' g'
  have j := lastMid Z (O a ++ [false])
  have j' : run0 table 34 ⟨1,[true,true,true,true,false,true] ++ [false,false,true,true,false,true,false,false] ++ Z,O a ++ [false]⟩ =
      some ⟨3,[true,false,true,false] ++ Z,[true,true,true,true,true,true,true,true,true,true] ++ O a ++ [false]⟩ := by
    simpa only [List.append_assoc] using j
  have hgj := join0 hg j'
  have k := sweepR table 3 [true] [true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true] [true,false,true,false,true,false,true,false] 8 lastSweep a ([false,true,false]++Z) [false]
  have k' : run0 table (8*a) ⟨3,[true,false,true,false] ++ Z,[true,true,true,true,true,true,true,true,true,true] ++ O a ++ [false]⟩ =
      some ⟨3,[true] ++ V a ++ [false,true,false] ++ Z,[true,true,true,true,true,true,true,true,true,true,false]⟩ := by
    simpa only [O,V,List.append_assoc,List.cons_append,List.nil_append] using k
  have l := lastEnd (V a ++ [false,true,false] ++ Z)
  have l' : run0 table 12 ⟨3,[true] ++ V a ++ [false,true,false] ++ Z,[true,true,true,true,true,true,true,true,true,true,false]⟩ =
      some ⟨0,[false,true,false,true,false,true,false,true,false,true,false,true,false] ++ V a ++ [false,true,false] ++ Z,[]⟩ := by simpa only [List.append_assoc] using l
  have H := join0 (join0 hgj k') l'
  rw [show 6+32*a+34+8*a+12=40*a+52 by omega] at H
  exact H
theorem resetMid (Z R : List Bool) :
    run0 table 25 ⟨1, [true,true,true,true,false,true] ++ [false,false,true,false,true] ++ Z, R⟩ =
      some ⟨3, [true,false,true,true] ++ Z, [true,true,true,true,true,true,true] ++ R⟩ := rfl
theorem resetSweep (L R : List Bool) :
    run0 table 8 ⟨3, [true] ++ L, [true,true,true,true,true,true,true] ++ [true,true,true,true,true,true,true,true] ++ R⟩ =
      some ⟨3, [true] ++ [true,false,true,false,true,false,true,false] ++ L, [true,true,true,true,true,true,true] ++ R⟩ := rfl
theorem resetEnd (L : List Bool) :
    run0 table 18 ⟨3, [true] ++ L, [true,true,true,true,true,true,true,false]⟩ =
      some ⟨0, [false,true,false,true,false,false,true,true,false,true,false] ++ L, []⟩ := rfl
theorem resetReturn (a : Nat) (Z : List Bool) :
    run0 table (40*a+49) ⟨0,[false,true,false,true] ++ P a ++ [false,false,true,false,true] ++ Z,[]⟩ =
      some ⟨0,[false,true,false,true,false,false,true,true,false,true,false] ++ V a ++ [false,true,true] ++ Z,[]⟩ := by
  have h := start6 (P a ++ [false,false,true,false,true] ++ Z)
  have g := sweepL table 1 [true,true,true,true,false,true] [] [false,true,false,true,false,true,false,true] [true,true,true,true,true,true,true,true] 32 left32 a ([false,false,true,false,true]++Z) [false]
  have g' : run0 table (32*a) ⟨1,[true,true,true,true,false,true] ++ P a ++ [false,false,true,false,true] ++ Z,[false]⟩ =
      some ⟨1,[true,true,true,true,false,true] ++ [false,false,true,false,true] ++ Z,O a ++ [false]⟩ := by
    simpa only [P,O,List.nil_append,List.append_assoc] using g
  have h' : run0 table 6 ⟨0,[false,true,false,true] ++ P a ++ [false,false,true,false,true] ++ Z,[]⟩ =
      some ⟨1,[true,true,true,true,false,true] ++ P a ++ [false,false,true,false,true] ++ Z,[false]⟩ := by simpa only [List.append_assoc] using h
  have hg := join0 h' g'
  have j := resetMid Z (O a ++ [false])
  have j' : run0 table 25 ⟨1,[true,true,true,true,false,true] ++ [false,false,true,false,true] ++ Z,O a ++ [false]⟩ =
      some ⟨3,[true,false,true,true] ++ Z,[true,true,true,true,true,true,true] ++ O a ++ [false]⟩ := by
    simpa only [List.append_assoc] using j
  have hgj := join0 hg j'
  have k := sweepR table 3 [true] [true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true] [true,false,true,false,true,false,true,false] 8 resetSweep a ([false,true,true]++Z) [false]
  have k' : run0 table (8*a) ⟨3,[true,false,true,true] ++ Z,[true,true,true,true,true,true,true] ++ O a ++ [false]⟩ =
      some ⟨3,[true] ++ V a ++ [false,true,true] ++ Z,[true,true,true,true,true,true,true,false]⟩ := by
    simpa only [O,V,List.append_assoc,List.cons_append,List.nil_append] using k
  have l := resetEnd (V a ++ [false,true,true] ++ Z)
  have l' : run0 table 18 ⟨3,[true] ++ V a ++ [false,true,true] ++ Z,[true,true,true,true,true,true,true,false]⟩ =
      some ⟨0,[false,true,false,true,false,false,true,true,false,true,false] ++ V a ++ [false,true,true] ++ Z,[]⟩ := by simpa only [List.append_assoc] using l
  have H := join0 (join0 hgj k') l'
  rw [show 6+32*a+25+8*a+18=40*a+49 by omega] at H
  exact H

-- Two nested counters: the inner sweep consumes two alternating pairs
-- across the separator and generates four pairs on the other side.
def Q (a b k : Nat) : Z0 :=
  ⟨0,[false,true,false,true] ++ P a ++ [false,false,true,true,false,true] ++ J b ++ [false,false] ++ U k,[]⟩
def T (a k : Nat) : Z0 :=
  ⟨0,[false,true,false,true] ++ P a ++ [false,false,true,false] ++ U k,[]⟩
theorem Psucc (a : Nat) : P (a+1) = [false,true,false,true,false,true,false,true] ++ P a := rfl
theorem Jsucc (a : Nat) : J (a+1) = [false,true,false,true] ++ J a := rfl
theorem Usu (k : Nat) : U (k+1) = true :: U k := rfl
theorem shift (a : Nat) : [false] ++ V a = P a ++ [false] := by
  exact rotate false [true,false,true,false,true,false,true] a
theorem shiftTail (a : Nat) (L : List Bool) : false :: (V a ++ L) = P a ++ false :: L := by
  have h := congrArg (fun x => x ++ L) (shift a)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem inner (a b k : Nat) :
    run0 table (40*a+52) (Q a (b+1) k) = some (Q (a+1) b k) := by
  have h := innerReturn a (J b ++ [false,false] ++ U k)
  simp only [Q,Psucc,Jsucc,List.append_assoc,List.cons_append,List.nil_append] at h ⊢
  rw [shiftTail] at h
  exact h

theorem last (a k : Nat) :
    run0 table (40*a+52) (Q a 0 k) = some (T (a+1) k) := by
  have h := lastReturn a (U k)
  simp only [Q,T,Psucc,show J 0 = [] by rfl,List.append_assoc,List.cons_append,List.nil_append] at h ⊢
  rw [shiftTail] at h
  exact h

theorem P_J (a : Nat) : P a = J (2*a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 2*(a+1)=2*a+1+1 by omega, Psucc,Jsucc,Jsucc,ih]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem reset (a k : Nat) :
    run0 table (40*a+49) (T a (k+1)) = some (Q 0 (2*a) (k+2)) := by
  have h := resetReturn a (U k)
  simp only [Q,T,Usu,show P 0 = [] by rfl,List.append_assoc,List.cons_append,List.nil_append] at h ⊢
  rw [shiftTail] at h
  rw [P_J] at h ⊢
  exact h

def drainCost (a : Nat) : Nat → Nat
  | 0 => 40*a+52
  | b+1 => (40*a+52) + drainCost (a+1) b

theorem drain (a b k : Nat) :
    run0 table (drainCost a b) (Q a b k) = some (T (a+b+1) k) := by
  induction b generalizing a with
  | zero => simpa only [drainCost,Nat.add_zero] using last a k
  | succ b ih =>
    have h := join0 (inner a b k) (ih (a+1))
    rw [show a+1+b+1=a+(b+1)+1 by omega] at h
    exact h

def pair : Nat → Nat × Nat
  | 0 => (6,2)
  | n+1 => (2*((pair n).1+1),(pair n).2+1)

def family (n : Nat) : Z0 := Q 0 (pair n).1 ((pair n).2+1)
def cost (n : Nat) : Nat := drainCost 0 (pair n).1 + (40*((pair n).1+1)+49)

theorem entry : run0 table 662 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 662 cost entry _ _ m hm
  · intro n; unfold cost; omega
  · intro n
    have h := drain 0 (pair n).1 ((pair n).2+1)
    rw [Nat.zero_add] at h
    have g := reset ((pair n).1+1) (pair n).2
    simpa only [family,cost,pair,Nat.add_assoc] using join0 h g
#print axioms inner
#print axioms reset
#print axioms never
end BB6.Agent32Raw30Nested1965
