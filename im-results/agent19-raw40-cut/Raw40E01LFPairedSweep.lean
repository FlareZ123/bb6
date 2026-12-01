import SweepPumping
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw40.E01LFPairedSweep
open BB6Coverage BB6Coverage.Agent31Pump

def P : List Bool := [true,false,false,false]
def Q : List Bool := [true,false,false]
def V : List Bool := [true,true,true]
def B : List Bool := Q++Q
def W : List Bool := V++V
def four : List Bool := [true,true,true,true]
def tail (b : Bool) : List Bool := if b then V else [true]
def conf (k : Nat) (b : Bool) : Z0 := ⟨0,[],P++rep B k++tail b⟩
def family (n : Nat) : Z0 := conf (2*n) true

structure Rules (p : PartialMachine) (a e : Nat) : Prop where
  entry : run0 p e ⟨0,[],[]⟩ = some (family 0)
  setup : ∀ R, run0 p 6 ⟨0,[],P++true::R⟩ = some ⟨0,false::four,true::R⟩
  pair : ∀ L R, run0 p a ⟨0,[false]++L,B++R⟩ =
    some ⟨0,[false]++W++L,R⟩
  endLong : ∀ L, run0 p 2 ⟨0,false::L,V⟩ = some ⟨0,V++L,[true]⟩
  endShort : ∀ L, run0 p 8 ⟨0,false::L,[true]⟩ = some ⟨0,V++L,V⟩
  back : ∀ L R, run0 p 3 ⟨0,V++L,R⟩ = some ⟨0,L,Q++R⟩
  finish : ∀ R, run0 p a ⟨0,[true],R⟩ = some ⟨0,[],P++R⟩

theorem rep_add (P : List Bool) (m n : Nat) :
    rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem rep_double (P : List Bool) (k : Nat) :
    rep (P++P) k = rep P (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,rep_add]
    change (P++P)++rep (P++P) k = rep P 2++rep P (2*k)
    rw [ih]
    simp only [rep,List.append_nil]

theorem left_shape (k : Nat) :
    V++(rep W k++four) = rep V (2*k+2)++[true] := by
  unfold W
  rw [rep_double]
  rw [show 2*k+2=1+(2*k+1) by omega,rep_add V 1 (2*k+1),rep_add V (2*k) 1]
  simp only [rep,List.append_nil,List.append_assoc,V,four]
  rfl

theorem prepare (p : PartialMachine) (a e : Nat) (h : Rules p a e) (k : Nat) (b : Bool) :
    run0 p (6+a*k) (conf k b) =
      some ⟨0,[false]++rep W k++four,tail b⟩ := by
  have h1 : run0 p 6 (conf k b) = some ⟨0,false::four,rep B k++tail b⟩ := by
    cases k with
    | zero => cases b <;> exact h.setup _
    | succ k => exact h.setup _
  have h2 := sweepR p 0 [false] [] B W a h.pair k four (tail b)
  simp only [List.nil_append] at h2
  exact join0 h1 h2

def phaseCost (a k : Nat) (b : Bool) : Nat :=
  6+a*k+(if b then 2 else 8)+3*(2*k+2)+a

theorem phase (p : PartialMachine) (a e : Nat) (h : Rules p a e) (k : Nat) (b : Bool) :
    run0 p (phaseCost a k b) (conf k b) = some (conf (k+1) (!b)) := by
  have h1 := prepare p a e h k b
  have h2 : run0 p (if b then 2 else 8)
      ⟨0,[false]++rep W k++four,tail b⟩ =
      some ⟨0,V++(rep W k++four),tail (!b)⟩ := by
    cases b with
    | false => simpa only [tail,List.append_assoc] using h.endShort (rep W k++four)
    | true => simpa only [tail,List.append_assoc] using h.endLong (rep W k++four)
  rw [left_shape] at h2
  have h3 := sweepL p 0 [] [] V Q 3 h.back (2*k+2) [true] (tail (!b))
  simp only [List.nil_append] at h3
  have h4 := h.finish (rep Q (2*k+2)++tail (!b))
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have he : rep B (k+1) = rep Q (2*k+2) := by
    unfold B
    rw [rep_double,show 2*(k+1)=2*k+2 by omega]
  simpa only [phaseCost,conf,he,List.append_assoc] using H

def cost (a n : Nat) : Nat := phaseCost a (2*n) true + phaseCost a (2*n+1) false

theorem growth (p : PartialMachine) (a e : Nat) (h : Rules p a e) (n : Nat) :
    run0 p (cost a n) (family n) = some (family (n+1)) := by
  have H := join0 (phase p a e h (2*n) true) (phase p a e h (2*n+1) false)
  simpa only [cost,family,show 2*n+1+1=2*(n+1) by omega] using H

theorem neverRules (p : PartialMachine) (a e : Nat) (h : Rules p a e)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family e (cost a) h.entry
    (by intro n; unfold cost phaseCost; omega) (growth p a e h) m hm

namespace M2074
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | _,_ => none
theorem rules : Rules table 8 14 := by
  constructor <;> intros <;> rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 8 14 rules m hm
#print axioms never
end M2074

namespace M2634
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | _,_ => none
theorem rules : Rules table 10 16 := by
  constructor <;> intros <;> rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverRules table 10 16 rules m hm
#print axioms never
end M2634
end BB6.Agent19Raw40.E01LFPairedSweep
