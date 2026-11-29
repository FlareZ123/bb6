import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RB993
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none
def L0 : List Bool := [true,true,false,false,true,true,true,false]
def P : List Bool := [true,false,true,true,true,false,false,false,false,false,false,false,true,true,true]
def I : List Bool := [false,false,false,true,true,true]
def O : List Bool := [false,true,true,true,true,true]
def J : List Bool := [true,true,true,false,false,false]
def W : List Bool := [true,true,true,true,true,true]
def T : List Bool := [false,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,false]
def Z3 : List Bool := [false,false,false]

theorem front (R : List Bool) : run0 table 233 ⟨5,L0,P++R⟩ = some ⟨2,W++T,R⟩ := by rfl

theorem rightStep (L R : List Bool) :
    run0 table 28 ⟨2,W++L,I++R⟩ = some ⟨2,W++O++L,R⟩ := by rfl

theorem leftStep (L R : List Bool) :
    run0 table 12 ⟨0,W++O++L,R⟩ = some ⟨0,W++L,J++R⟩ := by rfl

theorem finish (R : List Bool) : run0 table 58 ⟨0,W++T,R⟩ = some ⟨5,L0,P++Z3++R⟩ := by rfl

inductive Phase where
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9

def suffix : Phase → List Bool
  | .p0 => [true,true,true,false,true,true]
  | .p1 => [false,false,false,false,false,false,false,false,true]
  | .p2 => [true,false,false,false,false,true]
  | .p3 => [false,false,true]
  | .p4 => [false,false,false,false,true,true,false,true,true,true]
  | .p5 => [true,true,true,false,true,true,true]
  | .p6 => [false,false,false,false,false,false,false,false,true,true]
  | .p7 => [true,false,false,false,false,true,true]
  | .p8 => [false,false,true,true]
  | .p9 => [false,false,false,false,true,true,false,true,true]

def midOut : Phase → List Bool
  | .p0 => [false,false,false,false,false,true]
  | .p1 => [true,true,true,true,false,false,false,false,true]
  | .p2 => [true,true,true,false,false,true]
  | .p3 => [false,true,true,false,true,true,true]
  | .p4 => [true,true,true,true,true,true,false,true,true,true]
  | .p5 => [false,false,false,false,false,true,true]
  | .p6 => [true,true,true,true,false,false,false,false,true,true]
  | .p7 => [true,true,true,false,false,true,true]
  | .p8 => [false,true,true,false,true,true]
  | .p9 => [true,true,true,true,true,true,false,true,true]

def midCost : Phase → Nat
  | .p0 => 18
  | .p1 => 28
  | .p2 => 8
  | .p3 => 54
  | .p4 => 28
  | .p5 => 18
  | .p6 => 28
  | .p7 => 8
  | .p8 => 34
  | .p9 => 28

def inc : Phase → Nat
  | .p0 => 0
  | .p1 => 1
  | .p2 => 1
  | .p3 => 0
  | .p4 => 1
  | .p5 => 0
  | .p6 => 1
  | .p7 => 1
  | .p8 => 0
  | .p9 => 1

def next : Phase → Phase
  | .p0 => .p1
  | .p1 => .p2
  | .p2 => .p3
  | .p3 => .p4
  | .p4 => .p5
  | .p5 => .p6
  | .p6 => .p7
  | .p7 => .p8
  | .p8 => .p9
  | .p9 => .p0

theorem middle (p : Phase) (L : List Bool) :
    run0 table (midCost p) ⟨2,W++L,suffix p⟩ = some ⟨0,W++L,midOut p⟩ := by cases p <;> rfl

theorem suffixEq (p : Phase) : Z3++midOut p = rep I (inc p)++suffix (next p) := by cases p <;> rfl

theorem rotate (k : Nat) : Z3++rep J k = rep I k++Z3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : Z3++J = I++Z3 := rfl
    change Z3++(J++rep J k) = (I++rep I k)++Z3
    rw [← List.append_assoc Z3 J,he,List.append_assoc I,ih,List.append_assoc]

theorem repAdd (a b : Nat) : rep I (a+b) = rep I a++rep I b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    simp only [rep,ih,List.append_assoc]

def C (k : Nat) (p : Phase) : Z0 := ⟨5,L0,P++rep I k++suffix p⟩

theorem growth (k : Nat) (p : Phase) :
    run0 table (233+28*k+midCost p+12*k+58) (C k p) = some (C (k+inc p) (next p)) := by
  have h1 := front (rep I k++suffix p)
  have h2 := sweepR table 2 W [] I O 28 (by intro L R; simpa only [List.nil_append] using rightStep L R) k T (suffix p)
  simp only [List.nil_append] at h2
  have h3 := middle p (rep O k++T)
  have h4 := sweepL table 0 W [] O J 12 (by intro L R; simpa only [List.nil_append] using leftStep L R) k T (midOut p)
  simp only [List.nil_append] at h4
  have h5 := finish (rep J k++midOut p)
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  have hrep := repAdd k (inc p)
  have he : P++Z3++(rep J k++midOut p) = P++rep I (k+inc p)++suffix (next p) := by
    rw [List.append_assoc P Z3,← List.append_assoc Z3,rotate,List.append_assoc (rep I k),suffixEq,hrep]
    simp only [List.append_assoc]
  rw [he] at h
  simpa only [C,List.append_assoc] using h

theorem entry : run0 table 2158 ⟨0,[],[]⟩ = some (C 2 .p0) := by rfl

theorem arbitrary (n : Nat) : ∃ t k p, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (C k p) := by
  induction n with
  | zero => exact ⟨2158,2,.p0,by omega,entry⟩
  | succ n ih =>
    obtain ⟨t,k,p,ht,h⟩ := ih
    exact ⟨_,k+inc p,next p,by omega,join0 h (growth k p)⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,p,ht,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (C k p) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms arbitrary
#print axioms never
end BB6.Agent19Raw40.E00RB993
