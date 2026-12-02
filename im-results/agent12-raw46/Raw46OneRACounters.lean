import SweepPumping
import WeightedTNF
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent12Raw46.OneRACounters
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay

/-- Swap the unused-at-entry states E and F. Proofs below work for both
literal assignments, so no external renaming theorem is required. -/
def E (sw : Bool) : Fin 6 := if sw then 5 else 4
def G (sw : Bool) : Fin 6 := if sw then 4 else 5

def table (sw : Bool) (e0 e1 f0 f1 : Move) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,E sw⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | _,b => some (some (if s.1 = E sw then (if b then e1 else e0) else
      (if b then f1 else f0)))

def pT (sw : Bool) : PartialMachine :=
  table sw ⟨false,true,1⟩ ⟨true,true,G sw⟩
    ⟨true,false,G sw⟩ ⟨false,false,3⟩

inductive Variant where
  | zeroR | zeroL | oneL | oneB | oneF
  deriving DecidableEq, Repr

def writeBit : Variant → Bool
  | .zeroR | .zeroL => false
  | _ => true

def pQ (v : Variant) (sw : Bool) : PartialMachine :=
  table sw ⟨writeBit v,true,G sw⟩
    (if v = .zeroL then ⟨true,false,E sw⟩ else ⟨false,false,3⟩)
    ⟨false,true,1⟩
    (match v with
    | .oneB => ⟨true,false,1⟩
    | .oneF => ⟨true,false,G sw⟩
    | _ => ⟨false,false,3⟩)

def AFrame (R : List Bool) : Z0 := ⟨0,[false,true],true::R⟩
def atE (sw : Bool) (L R : List Bool) : Z0 :=
  ⟨E sw,R.headD false::L,R.tail⟩

/-- Ternary digits 01,10,11, low digit first, with optional high 10
represented by a single 1. -/
inductive GoodT : List Bool → Prop
  | empty : GoodT []
  | highOne : GoodT [true]
  | d01 (R : List Bool) : GoodT R → GoodT (false::true::R)
  | d10 (R : List Bool) : GoodT R → GoodT (true::false::R)
  | d11 (R : List Bool) : GoodT R → GoodT (true::true::R)

def frameT (k : Nat) : List Bool := false::(rep [false,false] k++[true,true])

theorem tPrefix (k : Nat) (R : List Bool) (g : GoodT R) :
    GoodT (rep [true,true] k++R) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using GoodT.d11 _ ih

theorem tCarry (sw : Bool) (L R : List Bool) :
    run0 (pT sw) 2 (atE sw L (false::true::R)) =
      some (atE sw (false::false::L) R) := by cases sw <;> rfl

theorem t11 (sw : Bool) (L R : List Bool) :
    run0 (pT sw) 5 (atE sw (false::L) (true::true::R)) =
      some ⟨3,false::L,true::false::R⟩ := by cases sw <;> rfl

theorem t10 (sw : Bool) (L R : List Bool) :
    run0 (pT sw) 3 (atE sw (false::L) (true::false::R)) =
      some ⟨3,false::L,false::true::R⟩ := by cases sw <;> rfl

theorem tHigh (sw : Bool) (L : List Bool) :
    run0 (pT sw) 3 (atE sw (false::L) [true]) =
      some ⟨3,false::L,[false,true]⟩ := by cases sw <;> rfl

theorem tEmpty (sw : Bool) (L : List Bool) :
    run0 (pT sw) 9 (atE sw (false::L) []) =
      some ⟨3,false::L,[true,true,true,true]⟩ := by cases sw <;> rfl

theorem tSweep (sw : Bool) (L R : List Bool) :
    run0 (pT sw) 2 ⟨3,[false]++[false,false]++L,[]++R⟩ =
      some ⟨3,[false]++L,[]++[true,true]++R⟩ := by cases sw <;> rfl

theorem tLast (sw : Bool) (R : List Bool) :
    run0 (pT sw) 3 ⟨3,[false,true,true],R⟩ = some (AFrame R) := by
  cases sw <;> rfl

theorem tRestore (sw : Bool) (k : Nat) (R : List Bool) :
    run0 (pT sw) (2*k+3) ⟨3,frameT k,R⟩ =
      some (AFrame (rep [true,true] k++R)) := by
  have h := sweepL (pT sw) 3 [false] [] [false,false] [true,true] 2
    (tSweep sw) k [true,true] R
  have h' : run0 (pT sw) (2*k) ⟨3,frameT k,R⟩ =
      some ⟨3,[false,true,true],rep [true,true] k++R⟩ := by
    simpa only [frameT,List.nil_append,List.cons_append] using h
  exact join0 h' (tLast sw _)

theorem tFinishStep (sw : Bool) (k t : Nat) (R S : List Bool) (g : GoodT S)
    (h : run0 (pT sw) t (atE sw (frameT k) R) = some ⟨3,frameT k,S⟩) :
    ∃ u > 0, ∃ U, GoodT U ∧
      run0 (pT sw) u (atE sw (frameT k) R) = some (AFrame U) := by
  exact ⟨t+(2*k+3),by omega,_,tPrefix k S g,join0 h (tRestore sw k S)⟩

theorem tFinish (sw : Bool) (R : List Bool) (g : GoodT R) (k : Nat) :
    ∃ t > 0, ∃ S, GoodT S ∧
      run0 (pT sw) t (atE sw (frameT k) R) = some (AFrame S) := by
  induction g generalizing k with
  | empty =>
    exact tFinishStep sw k 9 _ _ (GoodT.d11 _ (GoodT.d11 _ GoodT.empty)) (tEmpty sw _)
  | highOne =>
    exact tFinishStep sw k 3 _ _ (GoodT.d01 _ GoodT.empty) (tHigh sw _)
  | d01 R g ih =>
    obtain ⟨t,ht,S,hS,h⟩ := ih (k+1)
    exact ⟨2+t,by omega,S,hS,join0 (tCarry sw (frameT k) R) h⟩
  | d10 R g ih =>
    exact tFinishStep sw k 3 _ _ (GoodT.d01 R g) (t10 sw _ R)
  | d11 R g ih =>
    exact tFinishStep sw k 5 _ _ (GoodT.d10 R g) (t11 sw _ R)

theorem tReturn (sw : Bool) (R : List Bool) (g : GoodT R) :
    ∃ t > 0, ∃ S, GoodT S ∧
      run0 (pT sw) t (AFrame R) = some (AFrame S) := by
  have h0 : run0 (pT sw) 2 (AFrame R) = some (atE sw (frameT 0) R) := by
    cases sw <;> rfl
  obtain ⟨t,ht,S,hS,h⟩ := tFinish sw R g 0
  exact ⟨2+t,by omega,S,hS,join0 h0 h⟩

/-- Quaternary digits xy followed by separator 1, except the high
digit where the separator is absent. Explicit high zeros are permitted. -/
inductive GoodQ : List Bool → Prop
  | nil : GoodQ []
  | single (a : Bool) : GoodQ [a]
  | pair (a b : Bool) : GoodQ [a,b]
  | digit (a b : Bool) (R : List Bool) : GoodQ R → GoodQ (a::b::true::R)

def frameQ (v : Variant) (k : Nat) : List Bool :=
  false::(rep [false,writeBit v,false] k++[true,true])

def costOne (v : Variant) : Nat := if v = .zeroL then 3 else 1
def cost01 : Variant → Nat
  | .zeroR | .zeroL => 3
  | .oneL | .oneB => 5
  | .oneF => 7
def costEmpty (v : Variant) : Nat := if writeBit v then 13 else 11
def costSweep (v : Variant) : Nat := if writeBit v then 5 else 3

theorem qPrefix (k : Nat) (R : List Bool) (g : GoodQ R) :
    GoodQ (rep [true,true,true] k++R) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using GoodQ.digit true true _ ih

theorem qCarry (v : Variant) (sw : Bool) (L R : List Bool) :
    run0 (pQ v sw) 3 (atE sw L (false::false::true::R)) =
      some (atE sw (false::false::writeBit v::L) R) := by
  cases v <;> cases sw <;> rfl

theorem qOne (v : Variant) (sw : Bool) (L R : List Bool) :
    run0 (pQ v sw) (costOne v) (atE sw (false::L) (true::R)) =
      some ⟨3,false::L,false::R⟩ := by cases v <;> cases sw <;> rfl

theorem q01 (v : Variant) (sw : Bool) (L R : List Bool) :
    run0 (pQ v sw) (cost01 v) (atE sw (false::L) (false::true::R)) =
      some ⟨3,false::L,true::false::R⟩ := by cases v <;> cases sw <;> rfl

theorem qEmpty0 (v : Variant) (sw : Bool) (L : List Bool) :
    run0 (pQ v sw) (costEmpty v) (atE sw (false::L) []) =
      some ⟨3,false::L,[true,true,true,true,true]⟩ := by cases v <;> cases sw <;> rfl
theorem qEmpty1 (v : Variant) (sw : Bool) (L : List Bool) :
    run0 (pQ v sw) (costEmpty v) (atE sw (false::L) [false]) =
      some ⟨3,false::L,[true,true,true,true,true]⟩ := by cases v <;> cases sw <;> rfl
theorem qEmpty2 (v : Variant) (sw : Bool) (L : List Bool) :
    run0 (pQ v sw) (costEmpty v) (atE sw (false::L) [false,false]) =
      some ⟨3,false::L,[true,true,true,true,true]⟩ := by cases v <;> cases sw <;> rfl

theorem qSweep (v : Variant) (sw : Bool) (L R : List Bool) :
    run0 (pQ v sw) (costSweep v) ⟨3,[false]++[false,writeBit v,false]++L,[]++R⟩ =
      some ⟨3,[false]++L,[]++[true,true,true]++R⟩ := by cases v <;> cases sw <;> rfl

theorem qLast (v : Variant) (sw : Bool) (R : List Bool) :
    run0 (pQ v sw) 3 ⟨3,[false,true,true],R⟩ = some (AFrame R) := by
  cases v <;> cases sw <;> rfl

theorem qRestore (v : Variant) (sw : Bool) (k : Nat) (R : List Bool) :
    run0 (pQ v sw) (costSweep v*k+3) ⟨3,frameQ v k,R⟩ =
      some (AFrame (rep [true,true,true] k++R)) := by
  have h := sweepL (pQ v sw) 3 [false] [] [false,writeBit v,false]
    [true,true,true] (costSweep v) (qSweep v sw) k [true,true] R
  have h' : run0 (pQ v sw) (costSweep v*k) ⟨3,frameQ v k,R⟩ =
      some ⟨3,[false,true,true],rep [true,true,true] k++R⟩ := by
    simpa only [frameQ,List.nil_append,List.cons_append] using h
  exact join0 h' (qLast v sw _)

theorem qFinishStep (v : Variant) (sw : Bool) (k t : Nat) (R S : List Bool) (g : GoodQ S)
    (h : run0 (pQ v sw) t (atE sw (frameQ v k) R) = some ⟨3,frameQ v k,S⟩) :
    ∃ u > 0, ∃ U, GoodQ U ∧
      run0 (pQ v sw) u (atE sw (frameQ v k) R) = some (AFrame U) := by
  exact ⟨t+(costSweep v*k+3),by omega,_,qPrefix k S g,join0 h (qRestore v sw k S)⟩

theorem qGrowGood : GoodQ [true,true,true,true,true] :=
  GoodQ.digit true true _ (GoodQ.pair true true)

theorem qFinish (v : Variant) (sw : Bool) (R : List Bool) (g : GoodQ R) (k : Nat) :
    ∃ t > 0, ∃ S, GoodQ S ∧
      run0 (pQ v sw) t (atE sw (frameQ v k) R) = some (AFrame S) := by
  induction g generalizing k with
  | nil =>
    exact qFinishStep v sw k _ _ _ qGrowGood (qEmpty0 v sw _)
  | single a =>
    cases a with
    | false => exact qFinishStep v sw k _ _ _ qGrowGood (qEmpty1 v sw _)
    | true => exact qFinishStep v sw k _ _ _ (GoodQ.single false) (qOne v sw _ [])
  | pair a b =>
    cases a with
    | true => exact qFinishStep v sw k _ _ _ (GoodQ.pair false b) (qOne v sw _ [b])
    | false =>
      cases b with
      | false => exact qFinishStep v sw k _ _ _ qGrowGood (qEmpty2 v sw _)
      | true => exact qFinishStep v sw k _ _ _ (GoodQ.pair true false) (q01 v sw _ [])
  | digit a b R g ih =>
    cases a with
    | true =>
      exact qFinishStep v sw k _ _ _ (GoodQ.digit false b R g) (qOne v sw _ (b::true::R))
    | false =>
      cases b with
      | true => exact qFinishStep v sw k _ _ _ (GoodQ.digit true false R g) (q01 v sw _ (true::R))
      | false =>
        obtain ⟨t,ht,S,hS,h⟩ := ih (k+1)
        exact ⟨3+t,by omega,S,hS,join0 (qCarry v sw (frameQ v k) R) h⟩

theorem qReturn (v : Variant) (sw : Bool) (R : List Bool) (g : GoodQ R) :
    ∃ t > 0, ∃ S, GoodQ S ∧
      run0 (pQ v sw) t (AFrame R) = some (AFrame S) := by
  have h0 : run0 (pQ v sw) 2 (AFrame R) = some (atE sw (frameQ v 0) R) := by
    cases v <;> cases sw <;> rfl
  obtain ⟨t,ht,S,hS,h⟩ := qFinish v sw R g 0
  exact ⟨2+t,by omega,S,hS,join0 h0 h⟩

/-- General invariant iteration in the original blank-rooted machine. -/
theorem neverFrom (p : PartialMachine) (Inv : List Bool → Prop)
    (init : Inv [true])
    (entry : run0 p 7 ⟨0,[],[]⟩ = some (AFrame [true]))
    (ret : ∀ R, Inv R → ∃ t > 0, ∃ S, Inv S ∧
      run0 p t (AFrame R) = some (AFrame S))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t ≥ k, ∃ R, Inv R ∧
      run0 p t ⟨0,[],[]⟩ = some (AFrame R) := by
    intro k
    induction k with
    | zero => exact ⟨7,by omega,[true],init,entry⟩
    | succ k ih =>
      obtain ⟨t,ht,R,g,h⟩ := ih
      obtain ⟨s,hs,S,hS,hr⟩ := ret R g
      exact ⟨t+s,by omega,S,hS,join0 h hr⟩
  intro n
  obtain ⟨t,ht,R,g,hr⟩ := arbitrary n
  have hz : (zrun p t BB6Coverage.Agent31Pump.start).map project = some (AFrame R) :=
    (run_project p t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun p t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem neverT (sw : Bool) (m : Machine) (hm : compatible (pT sw) m) : NeverHalts m :=
  neverFrom (pT sw) GoodT GoodT.highOne (by cases sw <;> rfl) (tReturn sw) m hm

theorem neverQ (v : Variant) (sw : Bool) (m : Machine) (hm : compatible (pQ v sw) m) :
    NeverHalts m :=
  neverFrom (pQ v sw) GoodQ (GoodQ.single true) (by cases v <;> cases sw <;> rfl)
    (qReturn v sw) m hm

theorem safeT (sw : Bool) (B : Nat) (m : Machine) (hm : compatible (pT sw) m) :
    WeightedBound B m := weighted_never _ m (neverT sw m hm)

theorem safeQ (v : Variant) (sw : Bool) (B : Nat) (m : Machine)
    (hm : compatible (pQ v sw) m) : WeightedBound B m :=
  weighted_never _ m (neverQ v sw m hm)

#print axioms tReturn
#print axioms qReturn
#print axioms neverT
#print axioms neverQ
#print axioms safeT
#print axioms safeQ
end BB6.Agent12Raw46.OneRACounters
