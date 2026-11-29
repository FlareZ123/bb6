import SweepPumping
namespace BB6.Agent49.Box27D14V20Trit
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 10000
def table (v : Bool) : PartialMachine := fun (q,b) =>
  match v, q.val, b with
  | false, 0, false => some (some ⟨true, true, 1⟩)
  | false, 0, true => some (some ⟨false, false, 0⟩)
  | false, 1, false => some (some ⟨true, false, 2⟩)
  | false, 1, true => some (some ⟨true, true, 5⟩)
  | false, 2, false => some (some ⟨false, false, 3⟩)
  | false, 2, true => some (some ⟨false, false, 3⟩)
  | false, 3, false => some (some ⟨false, true, 3⟩)
  | false, 3, true => some (some ⟨true, true, 4⟩)
  | false, 4, false => some (some ⟨true, false, 0⟩)
  | false, 4, true => some (some ⟨true, true, 0⟩)
  | false, 5, false => some (some ⟨true, true, 4⟩)
  | false, 5, true => none
  | true, 0, false => some (some ⟨true, true, 1⟩)
  | true, 0, true => some (some ⟨false, false, 0⟩)
  | true, 1, false => some (some ⟨true, false, 2⟩)
  | true, 1, true => some (some ⟨true, true, 4⟩)
  | true, 2, false => some (some ⟨false, false, 3⟩)
  | true, 2, true => some (some ⟨false, false, 3⟩)
  | true, 3, false => some (some ⟨false, true, 3⟩)
  | true, 3, true => some (some ⟨true, true, 4⟩)
  | true, 4, false => some (some ⟨true, false, 0⟩)
  | true, 4, true => some (some ⟨true, true, 5⟩)
  | true, 5, false => some (some ⟨true, true, 0⟩)
  | true, 5, true => none
  | _, _, _ => none

def d0 : List Bool := [false,false,false]
def d1 (v : Bool) : List Bool := if v then [false,true,true] else [true,true,false]
def d2 (v : Bool) : List Bool := if v then [false,false,true] else [false,true,false]
def c1 (v : Bool) : List Bool := if v then [false,true,true] else [true,true]
def c2 (v : Bool) : List Bool := if v then [false,false,true] else [false,true]
def front (R : List Bool) : Z0 := ⟨0,[false,false],false::R⟩
def phase (L R : List Bool) : Z0 := ⟨4,R.headD false::true::L,R.tail⟩

inductive Good (v : Bool) : List Bool → Prop
  | cap : Good v [true]
  | cap1 (b : Bool) : Good v (b::c1 v)
  | cap2 (b : Bool) : Good v (b::c2 v)
  | digit0 (b : Bool) (R : List Bool) : Good v R → Good v (b::d0++R)
  | digit1 (b : Bool) (R : List Bool) : Good v R → Good v (b::d1 v++R)
  | digit2 (b : Bool) (R : List Bool) : Good v R → Good v (b::d2 v++R)

theorem first (v : Bool) : run0 (table v) 8 ⟨0,[],[]⟩ = some (front [true]) := by cases v <;> rfl
theorem enter (v : Bool) (R : List Bool) :
    run0 (table v) 6 (front R) = some (phase [false,false] R) := by cases v <;> rfl
theorem zeroAtom (v : Bool) (L R : List Bool) :
    run0 (table v) 2 (phase L (false::R)) = some ⟨0,L,false::true::R⟩ := by cases v <;> rfl
theorem digit0Atom (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 10 else 8) (phase L (true::d0++R)) =
      some ⟨0,L,false::false::d1 v++R⟩ := by cases v <;> rfl
theorem digit1Atom (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 6 else 4) (phase L (true::d1 v++R)) =
      some ⟨0,L,false::false::d2 v++R⟩ := by cases v <;> rfl
theorem digit2Atom (v : Bool) (L R : List Bool) :
    run0 (table v) 4 (phase L (true::d2 v++R)) =
      some (phase (true::true::true::true::L) R) := by cases v <;> rfl
theorem unwind (v : Bool) (L R : List Bool) :
    run0 (table v) 4 ⟨0,true::true::true::true::L,false::R⟩ =
      some ⟨0,L,false::false::d0++R⟩ := by cases v <;> rfl
theorem capAtom (v : Bool) (L : List Bool) :
    run0 (table v) (if v then 10 else 8) (phase L [true]) =
      some ⟨0,L,false::false::c1 v⟩ := by cases v <;> rfl
theorem cap1Atom (v : Bool) (L : List Bool) :
    run0 (table v) (if v then 6 else 4) (phase L (true::c1 v)) =
      some ⟨0,L,false::false::c2 v⟩ := by cases v <;> rfl
theorem cap2Atom (v : Bool) (L : List Bool) :
    run0 (table v) 10 (phase L (true::c2 v)) =
      some ⟨0,L,false::false::d0++[true]⟩ := by cases v <;> rfl

theorem carry (v : Bool) (R : List Bool) (h : Good v R) (L : List Bool) :
    ∃ t R', 0<t ∧ Good v R' ∧ run0 (table v) t (phase L R) = some ⟨0,L,false::R'⟩ := by
  induction h generalizing L with
  | cap =>
    exact ⟨_,_,by cases v <;> decide,Good.cap1 false,capAtom v L⟩
  | cap1 b =>
    cases b with
    | false => exact ⟨2,_,by decide,Good.cap1 true,zeroAtom v L _⟩
    | true => exact ⟨_,_,by cases v <;> decide,Good.cap2 false,cap1Atom v L⟩
  | cap2 b =>
    cases b with
    | false => exact ⟨2,_,by decide,Good.cap2 true,zeroAtom v L _⟩
    | true => exact ⟨10,_,by decide,Good.digit0 false _ Good.cap,cap2Atom v L⟩
  | digit0 b R hg ih =>
    cases b with
    | false => exact ⟨2,_,by decide,Good.digit0 true R hg,zeroAtom v L _⟩
    | true => exact ⟨_,_,by cases v <;> decide,Good.digit1 false R hg,digit0Atom v L R⟩
  | digit1 b R hg ih =>
    cases b with
    | false => exact ⟨2,_,by decide,Good.digit1 true R hg,zeroAtom v L _⟩
    | true => exact ⟨_,_,by cases v <;> decide,Good.digit2 false R hg,digit1Atom v L R⟩
  | digit2 b R hg ih =>
    cases b with
    | false => exact ⟨2,_,by decide,Good.digit2 true R hg,zeroAtom v L _⟩
    | true =>
      obtain ⟨t,R',ht,hg',hr⟩ := ih (true::true::true::true::L)
      exact ⟨4+t+4,_,by omega,Good.digit0 false R' hg',
        join0 (join0 (digit2Atom v L R) hr) (unwind v L R')⟩

theorem next (v : Bool) (R : List Bool) (h : Good v R) :
    ∃ t R', 0<t ∧ Good v R' ∧ run0 (table v) t (front R) = some (front R') := by
  obtain ⟨t,R',ht,hg,hr⟩ := carry v R h [false,false]
  exact ⟨6+t,R',by omega,hg,join0 (enter v R) hr⟩

theorem arbitrary (v : Bool) (n : Nat) :
    ∃ t R, n≤t ∧ Good v R ∧ run0 (table v) t ⟨0,[],[]⟩ = some (front R) := by
  induction n with
  | zero => exact ⟨8,_,by omega,Good.cap,first v⟩
  | succ n ih =>
    obtain ⟨t,R,ht,hg,hr⟩ := ih
    obtain ⟨a,R',ha,hg',hs⟩ := next v R hg
    exact ⟨t+a,R',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper
theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,hg,hr⟩ := arbitrary v n
  have hz : (zrun (table v) t start).map project = some (front R) :=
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

#print axioms next
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D14V20Trit
