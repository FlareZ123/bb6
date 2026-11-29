import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent25Raw55RB.M1021
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

def ones (n : Nat) : List Bool := rep [true] n
theorem ones_add (n k : Nat) : ones (n+k) = ones n++ones k := by
  induction n with
  | zero => simp [ones,rep]
  | succ n ih => rw [show n+1+k=n+k+1 by omega]; simp only [ones,rep,List.cons_append,List.nil_append] at ih ⊢; rw [ih]

def stage (a b c : Nat) : Z0 := ⟨5,false::(ones (2*a)++false::ones b),ones c⟩
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩

theorem bOne (L R : List Bool) : run0 table 1 (B (true::L) R) = some (B L (true::R)) := by rfl
theorem bSweep (n : Nat) (L R : List Bool) : run0 table n (B (ones n++L) R) = some (B L (ones n++R)) := by
  simpa only [Nat.one_mul,B,ones,List.nil_append] using sweepL table 1 [] [] [true] [true] 1 bOne n L R

theorem fOne (L R : List Bool) : run0 table 1 (F (true::L) (true::R)) = some (F (true::true::L) R) := by rfl
theorem fSweep (n : Nat) (L R : List Bool) : run0 table n (F (true::L) (ones n++R)) = some (F (true::(ones n++L)) R) := by
  simpa only [Nat.one_mul,F,ones,List.nil_append,List.cons_append] using sweepR table 5 [true] [] [true] [true] 1 fOne n L R

theorem start (L R : List Bool) : run0 table 2 (F (false::true::L) R) = some (B L (false::true::R)) := by rfl
theorem turnShort (L R : List Bool) : run0 table 2 (B (false::L) (true::false::R)) = some (F (false::false::true::L) R) := by rfl
theorem turnLong (L R : List Bool) : run0 table 2 (B (false::L) (true::true::R)) = some (F (true::false::true::L) R) := by rfl
theorem endScan (L R : List Bool) : run0 table 1 (F (true::L) (false::R)) = some (F (false::true::L) R) := by rfl

theorem reduce (a b c : Nat) : run0 table (4*a+5) (stage (a+1) b c) = some (stage a (b+1) (c+1)) := by
  have h := start (ones (2*a+1)++false::ones b) (ones c)
  have g := bSweep (2*a+1) (false::ones b) (false::true::ones c)
  have H := join0 h g
  cases a with
  | zero =>
    have H0 := join0 H (turnShort (ones b) (true::ones c))
    exact H0
  | succ a =>
    have e : ones (2*(a+1)+1) = true::true::ones (2*a+1) := by rw [show 2*(a+1)+1=2*a+1+2 by omega]; rfl
    rw [e] at H
    have H1 := join0 H (turnLong (ones b) (ones (2*a+1)++false::true::ones c))
    have H2 := join0 H1 (fSweep (2*a+1) (false::true::ones b) (false::true::ones c))
    have H3 := join0 H2 (endScan (ones (2*a+1)++false::true::ones b) (true::ones c))
    rw [show 2+(2*(a+1)+1)+2+(2*a+1)+1=4*(a+1)+5 by omega] at H3
    simpa only [stage,F,show 2*(a+1)=2*a+1+1 by omega,show 2*(a+1+1)=2*a+4 by omega,ones,rep,List.cons_append,List.nil_append] using H3

def reduceCost : Nat → Nat
  | 0 => 0
  | n+1 => 4*n+5+reduceCost n

theorem reduceAll (a b c : Nat) : run0 table (reduceCost a) (stage a b c) = some (stage 0 (b+a) (c+a)) := by
  induction a generalizing b c with
  | zero => exact rfl
  | succ a ih =>
    have H := join0 (reduce a b c) (ih (b+1) (c+1))
    rw [show b+1+a=b+(a+1) by omega,show c+1+a=c+(a+1) by omega] at H
    exact H

theorem resetStart (L R : List Bool) : run0 table 2 (F (false::false::L) R) = some (B (true::true::L) R) := by rfl
theorem resetTurn (R : List Bool) : run0 table 2 (B [] (true::true::R)) = some (F [true,false,true] R) := by rfl
theorem resetEnd (L : List Bool) : run0 table 1 (F (true::L) []) = some (F (false::true::L) []) := by rfl
theorem reset (a : Nat) : run0 table (3*a+9) (stage 0 (a+1) a) = some (stage (a+1) 1 0) := by
  have h := resetStart (ones (a+1)) (ones a)
  have g := bSweep (a+3) [] (ones a)
  rw [List.append_nil,← ones_add] at g
  have H := join0 h g
  rw [show a+3+a=2*a+3 by omega] at H
  have H1 := join0 H (resetTurn (ones (2*a+1)))
  have g2 := fSweep (2*a+1) [false,true] []
  rw [List.append_nil] at g2
  have H2 := join0 H1 g2
  have H3 := join0 H2 (resetEnd (ones (2*a+1)++[false,true]))
  rw [show 2+(a+3)+2+(2*a+1)+1=3*a+9 by omega] at H3
  simpa only [stage,F,show 2*(a+1)=2*a+1+1 by omega,ones,rep,List.cons_append,List.nil_append] using H3

def family (n : Nat) : Z0 := stage (n+5) 1 0
def cost (n : Nat) : Nat := reduceCost (n+5)+3*(n+5)+9

theorem entry : run0 table 128 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h := reduceAll (n+5) 1 0
  rw [show 1+(n+5)=n+5+1 by omega,Nat.zero_add] at h
  have H := join0 h (reset (n+5))
  rw [show reduceCost (n+5)+(3*(n+5)+9)=cost n by unfold cost; omega,show n+5+1=n+1+5 by omega] at H
  exact H

theorem positive (n : Nat) : 0 < cost n := by unfold cost; omega
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 128 cost entry positive growth m hm
#print axioms growth
#print axioms never
end BB6Coverage.Agent25Raw55RB.M1021
