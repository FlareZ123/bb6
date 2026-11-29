import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55ZeroRCRecursion
open BB6Coverage BB6Coverage.Agent31Pump
inductive Kind where
  | k57
  | k183
  | k608
  | k958
  | k1339
  | k818
  | k819
  | k820
  | k821
  | k823
  | k824
  | k825
  | k826
  | k827
  | k828
  | k878
  | k888
  | k897
  | k746

def table (k : Kind) : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => match k with
    | .k57 | .k183 | .k608 | .k958 | .k1339 => none
    | .k818 => some (some ⟨false,false,1⟩)
    | .k819 => some (some ⟨false,true,0⟩)
    | .k820 => some (some ⟨false,true,1⟩)
    | .k821 | .k888 => some (some ⟨false,true,5⟩)
    | .k823 => some (some ⟨true,false,1⟩)
    | .k824 | .k746 => some (some ⟨true,false,5⟩)
    | .k825 => some (some ⟨true,true,0⟩)
    | .k826 => some (some ⟨true,true,1⟩)
    | .k827 => some (some ⟨true,true,2⟩)
    | .k828 => some (some ⟨true,true,3⟩)
    | .k878 => some (some ⟨false,false,0⟩)
    | .k897 => some (some ⟨true,true,5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => match k with
    | .k57 | .k183 | .k608 | .k958 | .k1339 | .k818 | .k819 | .k820 | .k821 | .k823 | .k824 | .k825 | .k826 | .k827 | .k828 | .k878 | .k888 | .k897 => some (some ⟨true,false,5⟩)
    | .k746 => some (some ⟨true,false,0⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => match k with
    | .k57 => some (some ⟨false,false,5⟩)
    | .k183 => some (some ⟨false,true,4⟩)
    | .k608 => some (some ⟨true,false,0⟩)
    | .k958 => some (some ⟨true,false,2⟩)
    | .k1339 => some (some ⟨true,false,5⟩)
    | .k818 | .k819 | .k820 | .k821 | .k823 | .k824 | .k825 | .k826 | .k827 | .k828 | .k878 | .k888 | .k897 | .k746 => some (some ⟨true,false,1⟩)
  | 3, false => some (some ⟨true,false,3⟩)
  | 3, true => some (some ⟨false,true,4⟩)
  | 4, false => match k with
    | .k57 => some (some ⟨true,false,1⟩)
    | .k183 | .k608 | .k958 | .k1339 => some (some ⟨false,false,5⟩)
    | .k818 | .k819 | .k820 | .k821 | .k823 | .k824 | .k825 | .k826 | .k827 | .k828 | .k878 | .k888 | .k897 | .k746 => none
  | 4, true => some (some ⟨false,true,2⟩)
  | 5, false => match k with
    | .k57 | .k183 | .k608 | .k958 | .k1339 | .k878 | .k888 | .k897 => some (some ⟨true,false,0⟩)
    | .k818 | .k819 | .k820 | .k821 | .k823 | .k824 | .k825 | .k826 | .k827 | .k828 => some (some ⟨false,false,0⟩)
    | .k746 => some (some ⟨false,false,1⟩)
  | 5, true => match k with
    | .k57 | .k183 | .k608 | .k958 | .k1339 | .k818 | .k819 | .k820 | .k821 | .k823 | .k824 | .k825 | .k826 | .k827 | .k828 | .k878 | .k888 | .k897 => some (some ⟨false,false,1⟩)
    | .k746 => some (some ⟨false,false,0⟩)
  | _, _ => none

def suffix : Kind → List Bool
  | .k57 => [false,true,false]
  | .k183 | .k608 | .k958 => [false,true,false,true,false]
  | .k1339 => [false,true,false,true,false,true,false,true,true,true,true,true]
  | .k818 | .k746 => [true,true,true]
  | .k819 | .k827 | .k888 => [true,true,true,true]
  | .k820 | .k828 | .k878 => [true,true]
  | .k821 | .k826 => [true]
  | .k823 => [true,false,true,true]
  | .k824 | .k825 | .k897 => [true,true,true,true,true,true,true]

def entry : Kind → Nat
  | .k57 | .k826 => 17
  | .k183 => 36
  | .k608 | .k827 | .k888 => 34
  | .k958 | .k819 => 38
  | .k1339 => 130
  | .k818 => 29
  | .k820 | .k823 => 22
  | .k821 => 19
  | .k824 => 47
  | .k825 => 51
  | .k828 => 26
  | .k878 => 18
  | .k897 => 45
  | .k746 => 21

def baseCost : Kind → Nat
  | .k57 => 36
  | .k183 | .k608 | .k958 | .k1339 => 16
  | .k818 | .k819 | .k820 | .k821 | .k823 | .k824 | .k825 | .k826 | .k827 | .k828 | .k878 | .k888 | .k897 | .k746 => 4

def middleCost : Kind → Nat
  | .k57 | .k183 | .k608 | .k958 | .k1339 | .k878 | .k888 | .k897 | .k746 => 8
  | .k818 | .k819 | .k820 | .k821 | .k823 | .k824 | .k825 | .k826 | .k827 | .k828 => 10

def lastCost : Kind → Nat
  | .k57 | .k183 | .k608 | .k958 | .k1339 | .k878 | .k888 | .k897 | .k746 => 5
  | .k818 | .k819 | .k820 | .k821 | .k823 | .k824 | .k825 | .k826 | .k827 | .k828 => 7

def finishCost : Kind → Nat
  | .k57 | .k183 | .k608 | .k958 | .k1339 | .k878 | .k888 | .k897 | .k746 => 10
  | .k818 | .k819 | .k820 | .k821 | .k823 | .k824 | .k825 | .k826 | .k827 | .k828 => 14

def block : List Bool := [false,true,true]
def packet (k : Kind) (n : Nat) : List Bool := rep block n ++ suffix k

def macroCost (k : Kind) : Nat → Nat
  | 0 => baseCost k
  | n+1 => 3 + macroCost k n + middleCost k + macroCost k n + lastCost k

/-- Exact recursively nested return, valid for any untouched left tail.
The fixed suffix is the authentic right boundary for each selected table. -/
theorem macroReturn (k : Kind) (n : Nat) (L : List Bool) :
    run0 (table k) (macroCost k n) ⟨4,true::L,packet k n⟩ =
    some ⟨1,true::L,packet k n⟩ := by
  induction n generalizing L with
  | zero => cases k <;> rfl
  | succ n ih =>
    let S := packet k n
    have a : run0 (table k) 3 ⟨4,true::L,block++S⟩ = some ⟨4,true::false::false::false::L,S⟩ := by cases k <;> rfl
    have b := ih (false::false::false::L)
    have c : run0 (table k) (middleCost k) ⟨1,true::false::false::false::L,S⟩ = some ⟨4,true::false::false::true::L,S⟩ := by cases k <;> rfl
    have d := ih (false::false::true::L)
    have e : run0 (table k) (lastCost k) ⟨1,true::false::false::true::L,S⟩ = some ⟨1,true::L,block++S⟩ := by cases k <;> rfl
    have h := join0 (join0 (join0 (join0 a b) c) d) e
    simpa only [macroCost,packet,rep,List.append_assoc,S] using h

def family (k : Kind) (n : Nat) : Z0 := ⟨1,[],block ++ packet k n⟩
def epochCost (k : Kind) (n : Nat) : Nat := 3 + macroCost k n + finishCost k

theorem first (k : Kind) : run0 (table k) (entry k) ⟨0,[],[]⟩ = some (family k 0) := by cases k <;> rfl

theorem growth (k : Kind) (n : Nat) : run0 (table k) (epochCost k n) (family k n) = some (family k (n+1)) := by
  let S := packet k n
  have a : run0 (table k) 3 ⟨1,[],block++S⟩ = some ⟨4,[true,false,false,true],S⟩ := by cases k <;> rfl
  have b := macroReturn k n [false,false,true]
  have c : run0 (table k) (finishCost k) ⟨1,[true,false,false,true],S⟩ = some ⟨1,[],block++block++S⟩ := by cases k <;> rfl
  have h := join0 (join0 a b) c
  simpa only [epochCost,family,packet,rep,List.append_assoc,S] using h

theorem positive (k : Kind) (n : Nat) : 0 < epochCost k n := by
  unfold epochCost
  omega

theorem never (k : Kind) (m : Machine) (hm : compatible (table k) m) : NeverHalts m :=
  never_of_growth (table k) (family k) (entry k) (epochCost k) (first k) (positive k) (growth k) m hm

#print axioms never
#print axioms macroReturn
#print axioms first
#print axioms growth
end BB6.Agent9Raw55ZeroRCRecursion
