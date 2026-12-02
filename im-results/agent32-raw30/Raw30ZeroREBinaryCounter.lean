import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREBinaryCounter
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant
  | LD158
  | LD159
  | LD170
  | LD173
  | LD190
  | LE45
  | LE47
  | LE48
  | LE49

def table (v : Variant) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with
    | .LD158 => some (some ⟨true,false,2⟩)
    | .LD159 => some (some ⟨true,true,3⟩)
    | .LD170 => some (some ⟨false,false,1⟩)
    | .LD173 => none
    | .LD190 => none
    | .LE45 => some (some ⟨true,true,3⟩)
    | .LE47 => some (some ⟨false,false,1⟩)
    | .LE48 => none
    | .LE49 => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => match v with
    | .LD158 => some (some ⟨true,false,3⟩)
    | .LD159 => some (some ⟨true,false,3⟩)
    | .LD170 => some (some ⟨true,false,3⟩)
    | .LD173 => some (some ⟨true,false,3⟩)
    | .LD190 => some (some ⟨true,false,3⟩)
    | .LE45 => some (some ⟨true,false,4⟩)
    | .LE47 => some (some ⟨true,false,4⟩)
    | .LE48 => some (some ⟨true,false,4⟩)
    | .LE49 => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => none
  | 5,true => match v with
    | .LD158 => some (some ⟨false,false,0⟩)
    | .LD159 => some (some ⟨false,false,0⟩)
    | .LD170 => some (some ⟨true,false,0⟩)
    | .LD173 => some (some ⟨true,false,1⟩)
    | .LD190 => some (some ⟨false,false,3⟩)
    | .LE45 => some (some ⟨false,false,0⟩)
    | .LE47 => some (some ⟨true,false,0⟩)
    | .LE48 => some (some ⟨true,false,1⟩)
    | .LE49 => some (some ⟨false,false,3⟩)
  | _,_ => none
def zeroCost : Variant → Nat
  | .LD158 => 7
  | .LD159 => 7
  | .LD170 => 7
  | .LD173 => 7
  | .LD190 => 7
  | .LE45 => 11
  | .LE47 => 9
  | .LE48 => 9
  | .LE49 => 11

def tripleCost : Variant → Nat
  | .LD158 => 12
  | .LD159 => 10
  | .LD170 => 8
  | .LD173 => 8
  | .LD190 => 10
  | .LE45 => 10
  | .LE47 => 8
  | .LE48 => 8
  | .LE49 => 10

def seedCost : Variant → Nat
  | .LD158 => 12
  | .LD159 => 12
  | .LD170 => 12
  | .LD173 => 12
  | .LD190 => 12
  | .LE45 => 16
  | .LE47 => 14
  | .LE48 => 14
  | .LE49 => 16


def O (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n
def C (n : Nat) (R : List Bool) : Z0 := ⟨2,false::O n,R⟩
def base (k : Nat) (R : List Bool) : Z0 := C 1 (Z (k+2) ++ true::true::R)

def Reach (v : Variant) (a b : Z0) : Prop := ∃ k, run0 (table v) k a = some b
def Live (v : Variant) (a b : Z0) : Prop := ∃ k, 0 < k ∧ run0 (table v) k a = some b
theorem reach {v k a b} (h : run0 (table v) k a = some b) : Reach v a b := ⟨k,h⟩
theorem live {v k a b} (h : run0 (table v) (k+1) a = some b) : Live v a b :=
  ⟨k+1,by omega,h⟩
theorem comp {v a b c} (h : Live v a b) (g : Reach v b c) : Live v a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

theorem zs (k : Nat) (L : List Bool) : Z k ++ false::L = Z (k+1) ++ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change false::(Z k ++ false::L) = false::(Z (k+1) ++ L)
    rw [ih]

theorem zeroInit (v : Variant) (L R : List Bool) :
    run0 (table v) (zeroCost v) ⟨2,false::true::L,false::false::R⟩ =
      some ⟨1,true::L,false::true::true::R⟩ := by cases v <;> rfl

theorem triple (v : Variant) (m : Nat) (R : List Bool) :
    run0 (table v) (tripleCost v) (C m (false::true::true::R)) =
      some (C (m+2) (true::R)) := by cases v <;> rfl

theorem bSweep (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨1,O n ++ L,R⟩ = some ⟨1,L,Z n ++ R⟩ := by
  simpa only [O,Z,List.nil_append,Nat.one_mul] using
    sweepL (table v) 1 [] [] [true] [false] 1 (by intro L R; cases v <;> rfl) n L R

theorem dSweep (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨3,true::L,O n ++ R⟩ =
      some ⟨3,true::(O n ++ L),R⟩ := by
  simpa only [O,List.nil_append,List.cons_append,Nat.one_mul] using
    sweepR (table v) 3 [true] [] [true] [true] 1 (by intro L R; cases v <;> rfl) n L R

theorem zeroStep (v : Variant) (n : Nat) (R : List Bool) :
    Live v (C (n+1) (false::false::R))
      (C 1 (Z (n+1) ++ true::true::R)) := by
  have a := zeroInit v (O n) R
  have a' : Live v (C (n+1) (false::false::R))
      ⟨1,O (n+1),false::true::true::R⟩ :=
    ⟨zeroCost v,by cases v <;> decide,a⟩
  have b := bSweep v (n+1) [] (false::true::true::R)
  have b' : run0 (table v) (n+1) ⟨1,O (n+1),false::true::true::R⟩ =
      some ⟨1,[],false::(Z (n+1) ++ true::true::R)⟩ := by
    rw [List.append_nil, zs] at b
    simpa only [Z,rep,List.cons_append,List.nil_append] using b
  have c : run0 (table v) 1 ⟨1,[],false::(Z (n+1) ++ true::true::R)⟩ =
      some (C 1 (Z (n+1) ++ true::true::R)) := by cases v <;> rfl
  exact comp a' (reach (join0 b' c))

theorem dExit (v : Variant) (L X : List Bool) (h : X.headD false = false) :
    run0 (table v) 2 ⟨3,true::L,X⟩ = some ⟨1,true::L,true::X.tail⟩ := by
  cases X with
  | nil => cases v <;> rfl
  | cons b X => cases b <;> first | (cases v <;> rfl) | simp at h

theorem ones (v : Variant) (m j : Nat) (X : List Bool)
    (h : X.headD false = false) :
    Live v (C m (O (j+1) ++ X)) (C (m+1) (Z j ++ true::X.tail)) := by
  have a : run0 (table v) 1 (C m (O (j+1) ++ X)) =
      some ⟨3,true::false::O m,O j ++ X⟩ := by cases v <;> rfl
  have b := dSweep v j (false::O m) X
  have c := dExit v (O j ++ false::O m) X h
  have d := bSweep v (j+1) (false::O m) (true::X.tail)
  have d' : run0 (table v) (j+1)
      ⟨1,true::(O j ++ false::O m),true::X.tail⟩ =
      some ⟨1,false::O m,false::(Z j ++ true::X.tail)⟩ := by
    simpa only [O,Z,rep,List.cons_append,List.nil_append] using d
  have e : run0 (table v) 1 ⟨1,false::O m,false::(Z j ++ true::X.tail)⟩ =
      some (C (m+1) (Z j ++ true::X.tail)) := by cases v <;> rfl
  exact comp (live a) (reach (join0 (join0 (join0 b c) d') e))

theorem removeZeros (v : Variant) (k m : Nat) (R : List Bool) :
    Reach v (C m (true::(Z k ++ R))) (C (m+k) (true::R)) := by
  induction k generalizing m with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    have a := ones v m 0 (false::(Z k ++ R)) rfl
    have b := ih (m+1)
    have H := comp a b
    rw [show m+1+k=m+(k+1) by omega] at H
    obtain ⟨n,_,H⟩ := H
    exact ⟨n,H⟩

theorem splitOnes (R : List Bool) :
    ∃ j X, R = O j ++ X ∧ X.headD false = false := by
  induction R with
  | nil => exact ⟨0,[],rfl,rfl⟩
  | cons b R ih =>
    cases b with
    | false => exact ⟨0,false::R,rfl,rfl⟩
    | true =>
      obtain ⟨j,X,h,hX⟩ := ih
      exact ⟨j+1,X,by rw [h]; rfl,hX⟩

-- The two zero cells reset C to m=1, the 011 rule creates a
-- distinguished one, and each following zero transfers to the left.
-- The D/B sweeps then increment the little-endian arbitrary suffix.
theorem next (v : Variant) (k : Nat) (R : List Bool) :
    ∃ S, Live v (base k R) (base (k+2) S) := by
  have a := zeroStep v 0 (Z k ++ true::true::R)
  have a' : Live v (base k R) (C 1 (false::true::true::(Z k ++ true::true::R))) := a
  have b := triple v 1 (Z k ++ true::true::R)
  have c := removeZeros v k 3 (true::true::R)
  have abc := comp (comp a' (reach b)) c
  obtain ⟨j,X,h,hX⟩ := splitOnes R
  rw [h] at abc
  have d := ones v (3+k) (j+2) X hX
  have e := zeroStep v (3+k) (Z j ++ true::X.tail)
  have H := comp abc (by
    obtain ⟨n,_,d⟩ := d
    exact ⟨n,d⟩)
  have H' := comp H (by
    obtain ⟨n,_,e⟩ := e
    exact ⟨n,e⟩)
  exact ⟨Z j ++ true::X.tail,by
    simpa only [base,h,show 3+k+1=k+2+2 by omega] using H'⟩

theorem seed (v : Variant) :
    run0 (table v) (seedCost v) ⟨0,[],[]⟩ = some (base 0 []) := by cases v <;> rfl

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t j R, k ≤ t ∧
      run0 (table v) t ⟨0,[],[]⟩ = some (base j R) := by
    intro k
    induction k with
    | zero => exact ⟨seedCost v,0,[],by omega,seed v⟩
    | succ k ih =>
      obtain ⟨t,j,R,ht,hr⟩ := ih
      obtain ⟨S,⟨s,hs,hstep⟩⟩ := next v j R
      exact ⟨t+s,j+2,S,by omega,join0 hr hstep⟩
  intro n
  obtain ⟨t,j,R,ht,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun (table v) t start).map project = some (base j R) :=
    (run_project (table v) t start).trans hr
  cases h : Agent50Zipper.zrun (table v) t start with
  | none => simp [h] at hz
  | some z' =>
    have H := Agent50Zipper.zrun_sound (table v) m hm t start z' h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

namespace LD158
-- 1RB1LC1RC0LB0RD0RE1LB1RD1LD1RF---0LA
abbrev table := BB6.Agent32Raw30ZeroREBinaryCounter.table Variant.LD158
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREBinaryCounter.never Variant.LD158 m hm
#print axioms never
end LD158

namespace LD159
-- 1RB1RD1RC0LB0RD0RE1LB1RD1LD1RF---0LA
abbrev table := BB6.Agent32Raw30ZeroREBinaryCounter.table Variant.LD159
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREBinaryCounter.never Variant.LD159 m hm
#print axioms never
end LD159

namespace LD170
-- 1RB0LB1RC0LB0RD0RE1LB1RD1LD1RF---1LA
abbrev table := BB6.Agent32Raw30ZeroREBinaryCounter.table Variant.LD170
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREBinaryCounter.never Variant.LD170 m hm
#print axioms never
end LD170

namespace LD173
-- 1RB---1RC0LB0RD0RE1LB1RD1LD1RF---1LB
abbrev table := BB6.Agent32Raw30ZeroREBinaryCounter.table Variant.LD173
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREBinaryCounter.never Variant.LD173 m hm
#print axioms never
end LD173

namespace LD190
-- 1RB---1RC0LB0RD0RE1LB1RD1LD1RF---0LD
abbrev table := BB6.Agent32Raw30ZeroREBinaryCounter.table Variant.LD190
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREBinaryCounter.never Variant.LD190 m hm
#print axioms never
end LD190

namespace LE45
-- 1RB1RD1RC0LB0RD0RE1LB1RD1LE1RF---0LA
abbrev table := BB6.Agent32Raw30ZeroREBinaryCounter.table Variant.LE45
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREBinaryCounter.never Variant.LE45 m hm
#print axioms never
end LE45

namespace LE47
-- 1RB0LB1RC0LB0RD0RE1LB1RD1LE1RF---1LA
abbrev table := BB6.Agent32Raw30ZeroREBinaryCounter.table Variant.LE47
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREBinaryCounter.never Variant.LE47 m hm
#print axioms never
end LE47

namespace LE48
-- 1RB---1RC0LB0RD0RE1LB1RD1LE1RF---1LB
abbrev table := BB6.Agent32Raw30ZeroREBinaryCounter.table Variant.LE48
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREBinaryCounter.never Variant.LE48 m hm
#print axioms never
end LE48

namespace LE49
-- 1RB---1RC0LB0RD0RE1LB1RD1LE1RF---0LD
abbrev table := BB6.Agent32Raw30ZeroREBinaryCounter.table Variant.LE49
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREBinaryCounter.never Variant.LE49 m hm
#print axioms never
end LE49

end BB6.Agent32Raw30ZeroREBinaryCounter
