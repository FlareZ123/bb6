import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCOneRABinary
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

inductive V where | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8

/-- Nine transition tables with an identical binary-counter return map. -/
def table (v : V) : PartialMachine :=
  match v with
  | .v0 => fun s => match s.1.val,s.2 with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨false,true,4⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨true,false,2⟩)
    | 3,false => some (some ⟨true,false,1⟩)
    | 3,true => some (some ⟨true,true,0⟩)
    | 4,false => some (some ⟨true,false,5⟩)
    | 4,true => some (some ⟨false,true,4⟩)
    | 5,false => some (some ⟨false,false,5⟩)
    | 5,true => some (some ⟨true,true,0⟩)
    | _,_ => none
  | .v1 => fun s => match s.1.val,s.2 with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨false,true,4⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨true,false,2⟩)
    | 3,false => some (some ⟨true,false,1⟩)
    | 3,true => some (some ⟨true,true,0⟩)
    | 4,false => some (some ⟨true,false,5⟩)
    | 4,true => some (some ⟨false,true,4⟩)
    | 5,false => some (some ⟨false,false,5⟩)
    | 5,true => some (some ⟨true,false,2⟩)
    | _,_ => none
  | .v2 => fun s => match s.1.val,s.2 with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨false,true,4⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨true,false,2⟩)
    | 3,false => some (some ⟨true,false,1⟩)
    | 3,true => some (some ⟨true,true,0⟩)
    | 4,false => some (some ⟨true,false,5⟩)
    | 4,true => some (some ⟨true,true,4⟩)
    | 5,false => some (some ⟨true,true,1⟩)
    | 5,true => some (some ⟨false,false,5⟩)
    | _,_ => none
  | .v3 => fun s => match s.1.val,s.2 with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨false,true,4⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨true,false,2⟩)
    | 3,false => some (some ⟨true,false,1⟩)
    | 3,true => some (some ⟨true,true,0⟩)
    | 4,false => some (some ⟨true,false,5⟩)
    | 4,true => some (some ⟨true,true,4⟩)
    | 5,false => some (some ⟨false,false,2⟩)
    | 5,true => some (some ⟨false,false,5⟩)
    | _,_ => none
  | .v4 => fun s => match s.1.val,s.2 with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨false,true,4⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨true,false,2⟩)
    | 3,false => some (some ⟨true,false,1⟩)
    | 3,true => some (some ⟨true,true,0⟩)
    | 4,false => some (some ⟨true,false,5⟩)
    | 4,true => some (some ⟨true,true,4⟩)
    | 5,false => some (some ⟨false,false,3⟩)
    | 5,true => some (some ⟨false,false,5⟩)
    | _,_ => none
  | .v5 => fun s => match s.1.val,s.2 with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨true,true,4⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨true,false,2⟩)
    | 3,false => some (some ⟨true,false,1⟩)
    | 3,true => some (some ⟨true,true,0⟩)
    | 4,false => some (some ⟨true,false,5⟩)
    | 4,true => some (some ⟨false,true,4⟩)
    | 5,false => some (some ⟨false,false,5⟩)
    | 5,true => some (some ⟨true,true,1⟩)
    | _,_ => none
  | .v6 => fun s => match s.1.val,s.2 with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨true,true,4⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨true,false,2⟩)
    | 3,false => some (some ⟨true,false,1⟩)
    | 3,true => some (some ⟨true,true,0⟩)
    | 4,false => some (some ⟨true,false,5⟩)
    | 4,true => some (some ⟨false,true,4⟩)
    | 5,false => some (some ⟨false,false,5⟩)
    | 5,true => some (some ⟨false,false,2⟩)
    | _,_ => none
  | .v7 => fun s => match s.1.val,s.2 with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨true,true,4⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨true,false,2⟩)
    | 3,false => some (some ⟨true,false,1⟩)
    | 3,true => some (some ⟨true,true,0⟩)
    | 4,false => some (some ⟨true,false,5⟩)
    | 4,true => some (some ⟨false,true,4⟩)
    | 5,false => some (some ⟨false,false,5⟩)
    | 5,true => some (some ⟨false,false,3⟩)
    | _,_ => none
  | .v8 => fun s => match s.1.val,s.2 with
    | 0,false => some (some ⟨true,true,1⟩)
    | 0,true => some (some ⟨true,true,4⟩)
    | 1,false => some (some ⟨true,true,2⟩)
    | 1,true => some (some ⟨false,false,1⟩)
    | 2,false => some (some ⟨false,true,3⟩)
    | 2,true => some (some ⟨true,false,2⟩)
    | 3,false => some (some ⟨true,false,1⟩)
    | 3,true => some (some ⟨true,true,0⟩)
    | 4,true => some (some ⟨false,true,5⟩)
    | 5,false => some (some ⟨true,false,1⟩)
    | 5,true => some (some ⟨true,true,5⟩)
    | _,_ => none

def frame : V → List Bool
  | .v0 => [false,false,false,true,false,true,true,true,false]
  | .v1 => [false,false,false,true,false,true,true,true,false]
  | .v2 => [true,true,false,true,false,true,true,true,false]
  | .v3 => [true,true,false,true,false,true,true,true,false]
  | .v4 => [true,true,false,true,false,true,true,true,false]
  | .v5 => [false,false,true,true,false,true,true,true,false]
  | .v6 => [false,false,true,true,false,true,true,true,false]
  | .v7 => [false,false,true,true,false,true,true,true,false]
  | .v8 => [true,false,true,true,false,true,true,true,false]

def forwardQ : V → Fin 6
  | .v0 => 4
  | .v1 => 4
  | .v2 => 4
  | .v3 => 4
  | .v4 => 4
  | .v5 => 4
  | .v6 => 4
  | .v7 => 4
  | .v8 => 5

def backQ : V → Fin 6
  | .v0 => 5
  | .v1 => 5
  | .v2 => 5
  | .v3 => 5
  | .v4 => 5
  | .v5 => 5
  | .v6 => 5
  | .v7 => 5
  | .v8 => 1

def mark : V → Bool
  | .v0 => false
  | .v1 => false
  | .v2 => true
  | .v3 => true
  | .v4 => true
  | .v5 => false
  | .v6 => false
  | .v7 => false
  | .v8 => true

def finishCost : V → Nat
  | .v0 => 14
  | .v1 => 16
  | .v2 => 12
  | .v3 => 16
  | .v4 => 14
  | .v5 => 12
  | .v6 => 16
  | .v7 => 14
  | .v8 => 10

def entryTime : V → Nat
  | .v0 => 33
  | .v1 => 35
  | .v2 => 31
  | .v3 => 35
  | .v4 => 33
  | .v5 => 31
  | .v6 => 35
  | .v7 => 33
  | .v8 => 29

def C (R : List Bool) : Z0 :=
  ⟨2,[false,true,true,true,false],[true,true,true,true,true] ++ R⟩
def O (n : Nat) : List Bool := rep [true] n
def Z (n : Nat) : List Bool := rep [false] n

theorem prepare (v : V) (R : List Bool) :
    run0 (table v) 5 (C R) = some ⟨forwardQ v,true::frame v,R⟩ := by
  cases v <;> rfl

theorem forward (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) n ⟨forwardQ v,true::frame v,O n ++ R⟩ =
      some ⟨forwardQ v,true::(rep [mark v] n ++ frame v),R⟩ := by
  have h := sweepR (table v) (forwardQ v) [true] [] [true] [mark v] 1
    (by intro L R; cases v <;> rfl) n (frame v) R
  simpa only [O,List.cons_append,List.nil_append,Nat.one_mul] using h

theorem turnExplicit (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨forwardQ v,true::L,false::R⟩ =
      some ⟨backQ v,mark v::L,true::R⟩ := by cases v <;> rfl

theorem turnBlank (v : V) (L : List Bool) :
    run0 (table v) 2 ⟨forwardQ v,true::L,[]⟩ =
      some ⟨backQ v,mark v::L,[true]⟩ := by cases v <;> rfl

theorem backward (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (n+1)
      ⟨backQ v,mark v::(rep [mark v] n ++ frame v),R⟩ =
      some ⟨backQ v,frame v,false::(Z n ++ R)⟩ := by
  have h := sweepL (table v) (backQ v) [] [] [mark v] [false] 1
    (by intro L R; cases v <;> rfl) (n+1) (frame v) R
  simpa only [Z,rep,List.cons_append,List.nil_append,Nat.one_mul] using h

theorem finish (v : V) (R : List Bool) :
    run0 (table v) (finishCost v) ⟨backQ v,frame v,false::R⟩ =
      some (C R) := by cases v <;> rfl

def inc : List Bool → List Bool
  | [] => [true]
  | false::R => true::R
  | true::R => false::inc R

theorem splitSuffix (R : List Bool) :
    (∃ n W, R = O n ++ false::W ∧ inc R = Z n ++ true::W) ∨
    (∃ n, R = O n ∧ inc R = Z n ++ [true]) := by
  induction R with
  | nil => exact Or.inr ⟨0,rfl,rfl⟩
  | cons b R ih =>
    cases b with
    | false => exact Or.inl ⟨0,R,rfl,rfl⟩
    | true =>
      rcases ih with ⟨n,W,h1,h2⟩ | ⟨n,h1,h2⟩
      · exact Or.inl ⟨n+1,W,by simpa only [O,rep,List.cons_append,List.nil_append] using congrArg (List.cons true) h1,by simpa only [inc,Z,rep,List.cons_append,List.nil_append] using congrArg (List.cons false) h2⟩
      · exact Or.inr ⟨n+1,by simpa only [O,rep,List.cons_append,List.nil_append] using congrArg (List.cons true) h1,by simpa only [inc,Z,rep,List.cons_append,List.nil_append] using congrArg (List.cons false) h2⟩

theorem epoch (v : V) (R : List Bool) :
    ∃ k, 0 < k ∧ run0 (table v) k (C R) = some (C (inc R)) := by
  rcases splitSuffix R with ⟨n,W,h1,h2⟩ | ⟨n,h1,h2⟩
  · rw [h1,h2]
    have a := prepare v (O n ++ false::W)
    have b := forward v n (false::W)
    have c := turnExplicit v (rep [mark v] n ++ frame v) W
    have d := backward v n (true::W)
    have e := finish v (Z n ++ true::W)
    exact ⟨_,by omega,join0 (join0 (join0 (join0 a b) c) d) e⟩
  · rw [h1,h2]
    have a := prepare v (O n)
    have b := forward v n []
    rw [List.append_nil] at b
    have c := turnBlank v (rep [mark v] n ++ frame v)
    have d := backward v n [true]
    have e := finish v (Z n ++ [true])
    exact ⟨_,by omega,join0 (join0 (join0 (join0 a b) c) d) e⟩

theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (C []) := by
  cases v <;> rfl

theorem arbitrarilyLive (v : V) (k : Nat) :
    ∃ t, k ≤ t ∧ ∃ R, run0 (table v) t ⟨0,[],[]⟩ = some (C R) := by
  induction k with
  | zero => exact ⟨entryTime v,by omega,[],entry v⟩
  | succ k ih =>
    obtain ⟨t,ht,R,hr⟩ := ih
    obtain ⟨n,hn,hs⟩ := epoch v R
    exact ⟨t+n,by omega,inc R,join0 hr hs⟩

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,R,hr⟩ := arbitrarilyLive v n
  have hz : (zrun (table v) t start).map project = some (C R) :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

namespace B0
def table := BB6.Agent32Raw30OneLCOneRABinary.table V.v0
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRABinary.never V.v0 m hm
#print axioms never
end B0

namespace B1
def table := BB6.Agent32Raw30OneLCOneRABinary.table V.v1
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRABinary.never V.v1 m hm
#print axioms never
end B1

namespace B2
def table := BB6.Agent32Raw30OneLCOneRABinary.table V.v2
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRABinary.never V.v2 m hm
#print axioms never
end B2

namespace B3
def table := BB6.Agent32Raw30OneLCOneRABinary.table V.v3
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRABinary.never V.v3 m hm
#print axioms never
end B3

namespace B4
def table := BB6.Agent32Raw30OneLCOneRABinary.table V.v4
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRABinary.never V.v4 m hm
#print axioms never
end B4

namespace B5
def table := BB6.Agent32Raw30OneLCOneRABinary.table V.v5
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRABinary.never V.v5 m hm
#print axioms never
end B5

namespace B6
def table := BB6.Agent32Raw30OneLCOneRABinary.table V.v6
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRABinary.never V.v6 m hm
#print axioms never
end B6

namespace B7
def table := BB6.Agent32Raw30OneLCOneRABinary.table V.v7
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRABinary.never V.v7 m hm
#print axioms never
end B7

namespace B8
def table := BB6.Agent32Raw30OneLCOneRABinary.table V.v8
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneLCOneRABinary.never V.v8 m hm
#print axioms never
end B8
end BB6.Agent32Raw30OneLCOneRABinary
