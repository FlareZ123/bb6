import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREOneRFStack
open BB6Coverage BB6Coverage.Agent31Pump

-- Exact table: 1RB1LA1RC0LD0RD0RE1LB0LA1RF0RE0LA---
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | _,_ => none

def O (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n
def P : List Bool := [false,false,true,true,true]
def Q (n : Nat) := rep P n
def tailPad (b : Bool) : List Bool := false :: (if b then [false] else [])
def pad (b : Bool) : List Bool := false :: false :: tailPad b
def right (m n : Nat) (b : Bool) := O m ++ Q n ++ pad b
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩

def Reach (x y : Z0) : Prop := ∃ k, run0 table k x = some y
def Live (x y : Z0) : Prop := ∃ k, 0 < k ∧ run0 table k x = some y
theorem reach {k x y} (h : run0 table k x = some y) : Reach x y := ⟨k,h⟩
theorem live {k x y} (h : run0 table (k+1) x = some y) : Live x y :=
  ⟨k+1,by omega,h⟩
theorem compose {x y z} (h : Live x y) (g : Reach y z) : Live x z := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩
theorem forget {x y} (h : Live x y) : Reach x y := by
  obtain ⟨n,_,h⟩ := h
  exact ⟨n,h⟩

theorem rep_cat (B : List Bool) (m n : Nat) : rep B m ++ rep B n = rep B (m+n) := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [rep,List.append_assoc,ih]

theorem zs (k : Nat) (L : List Bool) : Z k ++ false::L = Z (k+1) ++ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change false::(Z k ++ false::L) = false::(Z (k+1) ++ L)
    rw [ih]

-- A0 makes a three-step excursion through B1,D1; no unknown hole is used.
theorem peel (L R : List Bool) (h : L.headD false = false) :
    run0 table 3 (A L (true::R)) = some (A L.tail (false::false::R)) := by
  cases L with
  | nil => rfl
  | cons b L => cases b <;> first | rfl | simp at h

theorem enter (L R : List Bool) (h : L.headD false = false) :
    run0 table 4 (A L (false::false::true::R)) =
      some (A (false::true::true::L.tail) (false::R)) := by
  cases L with
  | nil => rfl
  | cons b L => cases b <;> first | rfl | simp at h

theorem sweepA (n : Nat) (L R : List Bool) :
    run0 table n (A (O n ++ L) R) = some (A L (O n ++ R)) := by
  simpa only [A,O,List.nil_append,Nat.one_mul] using
    sweepL table 0 [] [] [true] [true] 1 (by intro L R; rfl) n L R

theorem sweepE (n : Nat) (L R : List Bool) :
    run0 table n ⟨4,true::L,O n ++ R⟩ = some ⟨4,true::(Z n ++ L),R⟩ := by
  simpa only [O,Z,List.nil_append,List.cons_append,Nat.one_mul] using
    sweepR table 4 [true] [] [true] [false] 1 (by intro L R; rfl) n L R

theorem scan (k : Nat) (L R : List Bool) :
    run0 table (k+7)
      (A (false::true::true::L) (false::true::true::(O k ++ false::false::R))) =
    some (A (Z (k+2) ++ O 4 ++ L) (true::false::R)) := by
  have a : run0 table 3
      (A (false::true::true::L) (false::true::true::(O k ++ false::false::R))) =
      some ⟨4,true::false::(O 4 ++ L),O k ++ false::false::R⟩ := rfl
  have b := sweepE k (false::(O 4 ++ L)) (false::false::R)
  have c : run0 table 4
      ⟨4,true::(Z k ++ false::(O 4 ++ L)),false::false::R⟩ =
      some (A (false::(Z k ++ false::(O 4 ++ L))) (true::false::R)) := rfl
  have H := join0 (join0 a b) c
  rw [zs] at H
  simpa only [show 3+k+4 = k+7 by omega,Z,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem carry (L : List Bool) (h0 : L.headD false = false)
    (h1 : L.tail.headD false = false) :
    run0 table 20 (A L (right 3 0 false)) =
      some (A L.tail.tail (right 4 0 true)) := by
  cases L with
  | nil => rfl
  | cons b L =>
    cases b with
    | true => simp at h0
    | false =>
      cases L with
      | nil => rfl
      | cons b L => cases b <;> first | rfl | simp at h1

theorem blankFinish (L : List Bool) (b : Bool) :
    run0 table 15 (A (false::L) (false::false::false::tailPad b)) =
      some (A L (right 3 0 false)) := by
  cases b <;> rfl

theorem blockFinish (L : List Bool) (b : Bool) :
    run0 table 30 (A (false::L) ([false,false,false,true,true,true] ++ pad b)) =
      some (A (P ++ L) (right 3 0 false)) := by
  cases b <;> rfl

theorem blockTransfer (n : Nat) (L R : List Bool) :
    run0 table (15*n) (A (false::L) ([false,false,false,true,true,true] ++ Q n ++ R)) =
      some (A (false::(Q n ++ L)) ([false,false,false,true,true,true] ++ R)) := by
  simpa only [A,Q,List.cons_append,List.nil_append] using
    sweepR table 0 [false] [false,false,false,true,true,true] P P 15
      (by intro L R; rfl) n L R

/-- All rightward sweeps in a single unbounded sweepMacro: pop two left cells,
    transfer n blocks, write k zeros and four ones, return to section 111. -/
theorem sweepMacro (k n : Nat) (L : List Bool) (b : Bool)
    (h0 : L.headD false = false) (h1 : L.tail.headD false = false) :
    Live (A L (right (k+4) n b))
         (A (Q n ++ Z k ++ O 4 ++ L.tail.tail) (right 3 0 false)) := by
  have a := peel L (O (k+3) ++ Q n ++ pad b) h0
  have c := enter L.tail (O (k+2) ++ Q n ++ pad b) h1
  have ac : Live (A L (right (k+4) n b))
    (A (false::true::true::L.tail.tail) (false::(O (k+2) ++ Q n ++ pad b))) :=
    ⟨7,by decide,join0 a c⟩
  cases n with
  | zero =>
    have d := scan k L.tail.tail (tailPad b)
    have ad : Live (A L (right (k+4) 0 b))
        (A (Z (k+2) ++ O 4 ++ L.tail.tail) (true::false::tailPad b)) :=
      compose ac (by
        refine ⟨k+7,?_⟩
        simpa only [O,Q,rep,List.append_assoc,List.cons_append,List.nil_append,pad,P] using d)
    have e := peel (Z (k+2) ++ O 4 ++ L.tail.tail) (false::tailPad b) rfl
    have f := blankFinish (Z k ++ O 4 ++ L.tail.tail) b
    exact compose (compose ad (reach e)) (reach f)
  | succ n =>
    have d := scan k L.tail.tail (O 3 ++ Q n ++ pad b)
    have ad : Live (A L (right (k+4) (n+1) b))
        (A (Z (k+2) ++ O 4 ++ L.tail.tail) (true::false::(O 3 ++ Q n ++ pad b))) :=
      compose ac (by
        refine ⟨k+7,?_⟩
        simpa only [O,Q,rep,List.append_assoc,List.cons_append,List.nil_append,pad,P] using d)
    have e := peel (Z (k+2) ++ O 4 ++ L.tail.tail) (false::(O 3 ++ Q n ++ pad b)) rfl
    have f := blockTransfer n (Z k ++ O 4 ++ L.tail.tail) (pad b)
    have g := blockFinish (Q n ++ Z k ++ O 4 ++ L.tail.tail) b
    exact compose (compose (compose ad (reach e)) (reach f)) (by
      refine ⟨30,?_⟩
      simpa only [Q,rep,List.append_assoc] using g)

theorem popFour (w n : Nat) (L : List Bool) (b : Bool) :
    Live (A (false::(O w ++ L)) (right 4 n b))
         (A L (right w (n+1) b)) := by
  have h := peel (false::(O w ++ L)) (O 3 ++ Q n ++ pad b) rfl
  have g := sweepA w L (P ++ Q n ++ pad b)
  have h' : run0 table 3 (A (false::(O w ++ L)) (right 4 n b)) =
      some (A (O w ++ L) (P ++ Q n ++ pad b)) := h
  refine ⟨3+w,by omega,?_⟩
  simpa only [right,Q,rep,List.append_assoc] using join0 h' g

-- The two stack modes are exactly the grammar preserved by sweepMacro.
-- false: two zeroes, or zero run 3 mod 4; true: zero run 1 mod 4.
-- A four-one run has a true-mode suffix. A long (3 mod 4) run has a
-- false-mode suffix. A two-zero block also has a false-mode suffix.
inductive Stack : Bool → List Bool → Prop
  | empty (b : Bool) : Stack b []
  | pair (k : Nat) (L : List Bool) : Stack false L →
      Stack false (Z 2 ++ O (4*k+3) ++ L)
  | s4 (j : Nat) (L : List Bool) : Stack true L →
      Stack false (Z (4*j+3) ++ O 4 ++ L)
  | f4 (j : Nat) (L : List Bool) : Stack true L →
      Stack true (Z (4*j+1) ++ O 4 ++ L)
  | sBig (j k : Nat) (L : List Bool) : Stack false L →
      Stack false (Z (4*j+3) ++ O (4*k+7) ++ L)
  | fBig (j k : Nat) (L : List Bool) : Stack false L →
      Stack true (Z (4*j+1) ++ O (4*k+7) ++ L)

theorem blocks (n : Nat) {L : List Bool} (h : Stack false L) :
    Stack false (Q n ++ L) := by
  induction n with
  | zero => exact h
  | succ n ih => exact Stack.pair 0 _ ih

theorem largeStack (k : Nat) {L : List Bool} (h : Stack false L) :
    L.headD false = false ∧ L.tail.headD false = false ∧
    Stack false (Z (4*k+3) ++ O 4 ++ L.tail.tail) := by
  cases h with
  | empty => exact ⟨rfl,rfl,Stack.s4 k [] (Stack.empty true)⟩
  | pair j L h =>
    refine ⟨rfl,rfl,?_⟩
    simpa only [Z,O,rep,List.append_assoc,List.cons_append,List.nil_append,List.tail_cons] using Stack.sBig k j L h
  | s4 j L h =>
    exact ⟨rfl,rfl,Stack.s4 k _ (Stack.f4 j L h)⟩
  | sBig j t L h =>
    exact ⟨rfl,rfl,Stack.s4 k _ (Stack.fBig j t L h)⟩

inductive Inv : Z0 → Prop
  | three (L : List Bool) : Stack false L →
      Inv (A L (right 3 0 false))
  | four (L : List Bool) (n : Nat) (b : Bool) : Stack true L →
      Inv (A L (right 4 n b))
  | large (L : List Bool) (k n : Nat) (b : Bool) : Stack false L →
      Inv (A L (right (4*k+7) n b))

def Continue (z : Z0) : Prop := ∃ w, Live z w ∧ Inv w

theorem threeNext {L : List Bool} (h : Stack false L) :
    Continue (A L (right 3 0 false)) := by
  cases h with
  | empty =>
    exact ⟨_,⟨20,by decide,carry [] rfl rfl⟩,Inv.four [] 0 true (Stack.empty true)⟩
  | pair k L h =>
    have c := carry (Z 2 ++ O (4*k+3) ++ L) rfl rfl
    have s := sweepA (4*k+3) L (right 4 0 true)
    have H := join0 c s
    have hr : O (4*k+3) ++ right 4 0 true = right (4*k+7) 0 true := by
      simp only [right,Q,rep,List.nil_append,List.append_assoc]
      rw [← List.append_assoc (O (4*k+3)) (O 4) (pad true)]
      change (rep [true] (4*k+3) ++ rep [true] 4) ++ pad true = rep [true] (4*k+7) ++ pad true
      rw [rep_cat]
    rw [hr] at H
    exact ⟨_,⟨20+(4*k+3),by omega,H⟩,Inv.large L k 0 true h⟩
  | s4 j L h =>
    exact ⟨_,⟨20,by decide,carry (Z (4*j+3) ++ O 4 ++ L) rfl rfl⟩,
      Inv.four _ 0 true (Stack.f4 j L h)⟩
  | sBig j k L h =>
    exact ⟨_,⟨20,by decide,carry (Z (4*j+3) ++ O (4*k+7) ++ L) rfl rfl⟩,
      Inv.four _ 0 true (Stack.fBig j k L h)⟩

theorem expandFour (L : List Bool) (n : Nat) (b : Bool)
    (h0 : L.headD false = false) (h1 : L.tail.headD false = false)
    (h : Stack false L.tail.tail) :
    Continue (A L (right 4 n b)) := by
  have H := sweepMacro 0 n L b h0 h1
  cases n with
  | zero =>
    have s := sweepA 4 L.tail.tail (right 3 0 false)
    exact ⟨_,compose H (reach s),Inv.large _ 0 0 false h⟩
  | succ n =>
    have h' := blocks n (Stack.pair 1 L.tail.tail h)
    have he : Q (n+1) ++ Z 0 ++ O 4 ++ L.tail.tail =
        Q n ++ (Z 2 ++ O 7 ++ L.tail.tail) := by
      calc
        _ = (rep P n ++ P) ++ O 4 ++ L.tail.tail := by
          simp only [Q,Z,rep,List.append_nil,rep_snoc]
        _ = _ := by
          simp only [List.append_assoc]
          rfl
    rw [he] at H
    exact ⟨_,H,Inv.three _ h'⟩

theorem fourNext {L : List Bool} (h : Stack true L) (n : Nat) (b : Bool) :
    Continue (A L (right 4 n b)) := by
  cases h with
  | empty => exact expandFour [] n b rfl rfl (Stack.empty false)
  | f4 j L h =>
    cases j with
    | zero => exact ⟨_,popFour 4 n L b,Inv.four L (n+1) b h⟩
    | succ j =>
      rw [show 4*(j+1)+1 = (4*j+3)+2 by omega]
      exact expandFour _ n b rfl rfl (Stack.s4 j L h)
  | fBig j k L h =>
    cases j with
    | zero => exact ⟨_,popFour (4*k+7) n L b,Inv.large L k (n+1) b h⟩
    | succ j =>
      rw [show 4*(j+1)+1 = (4*j+3)+2 by omega]
      exact expandFour _ n b rfl rfl (Stack.sBig j k L h)

theorem largeNext {L : List Bool} (h : Stack false L) (k n : Nat) (b : Bool) :
    Continue (A L (right (4*k+7) n b)) := by
  obtain ⟨h0,h1,hs⟩ := largeStack k h
  exact ⟨_,sweepMacro (4*k+3) n L b h0 h1,Inv.three _ (by simpa only [List.append_assoc] using blocks n hs)⟩

theorem invNext {z : Z0} (h : Inv z) : Continue z := by
  cases h with
  | three L h => exact threeNext h
  | four L n b h => exact fourNext h n b
  | large L k n b h => exact largeNext h k n b

theorem seed : run0 table 15 ⟨0,[],[]⟩ = some (A [] (right 3 0 false)) := rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t z, k ≤ t ∧
      run0 table t ⟨0,[],[]⟩ = some z ∧ Inv z := by
    intro k
    induction k with
    | zero => exact ⟨15,_,by decide,seed,Inv.three [] (Stack.empty false)⟩
    | succ k ih =>
      obtain ⟨t,z,ht,hr,hi⟩ := ih
      obtain ⟨w,⟨s,hs,hw⟩,hi'⟩ := invNext hi
      exact ⟨t+s,w,by omega,join0 hr hw,hi'⟩
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some z :=
    (run_project table t start).trans hr
  cases h : Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z' =>
    have H := Agent50Zipper.zrun_sound table m hm t start z' h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
end BB6.Agent32Raw30ZeroREOneRFStack
