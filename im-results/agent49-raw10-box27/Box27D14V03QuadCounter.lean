import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D14V03QuadCounter
open BB6Coverage BB6Coverage.Agent31Pump

/-! A two-bit carry counter separated by fixed zeros, with two terminal
marker lengths. Every carry consumes one digit, and the all-one terminal
marker extends the tape by another digit. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,_ => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | _,_ => none

def front (L : List Bool) : Z0 := ⟨4,false::false::L,[]⟩

inductive Good : List Bool → Prop
  | cap1 : Good [true]
  | cap2 (b : Bool) : Good [b,true]
  | digit (a b : Bool) (L : List Bool) : Good L → Good (a::b::false::L)

def rword (n : Nat) : List Bool := rep [true] (n+1)++[false]
def zpad (n : Nat) (L : List Bool) : List Bool := rep [false] n++L

theorem first : run0 table 14 ⟨0,[],[]⟩ = some (front [false,true]) := by rfl

theorem enter (L : List Bool) :
    run0 table 2 (front L) = some ⟨3,L,rword 0⟩ := by rfl

theorem sweepAtom (L R : List Bool) :
    run0 table 1 ⟨4,true::L,true::R⟩ = some ⟨4,true::false::L,R⟩ := by rfl

theorem sweepEnd (L : List Bool) :
    run0 table 1 ⟨4,true::L,[false]⟩ = some (front L) := by rfl

theorem zero_comm (n : Nat) (L : List Bool) :
    rep [false] n ++ false::L = false::(rep [false] n++L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::(rep [false] n++false::L) = false::false::(rep [false] n++L)
    rw [ih]

theorem sweep (n : Nat) (L : List Bool) :
    run0 table (n+1) ⟨4,true::L,rep [true] n++[false]⟩ =
      some (front (zpad n L)) := by
  induction n generalizing L with
  | zero => exact sweepEnd L
  | succ n ih =>
    have h1 := sweepAtom L (rep [true] n++[false])
    have h2 := ih (false::L)
    have H := join0 h1 h2
    rw [show n+1+1=1+(n+1) by omega]
    simpa only [front,zpad,rep,List.cons_append,List.nil_append,List.append_assoc,
      zero_comm] using H

theorem zeroBase (L : List Bool) :
    run0 table 4 ⟨3,false::L,rword 0⟩ = some (front (true::L)) := by rfl

theorem zeroAtom (L R : List Bool) :
    run0 table 4 ⟨3,false::L,true::true::R⟩ =
      some ⟨4,true::false::true::L,R⟩ := by rfl

theorem zeroRun (n : Nat) (L : List Bool) :
    run0 table (4+n) ⟨3,false::L,rword n⟩ =
      some (front (zpad n (true::L))) := by
  cases n with
  | zero => exact zeroBase L
  | succ n =>
    have h1 := zeroAtom L (rep [true] n++[false])
    have h2 := sweep n (false::true::L)
    have H := join0 h1 h2
    simpa only [front,rword,zpad,rep,List.cons_append,List.nil_append,List.append_assoc,
      zero_comm] using H

theorem oneAtom (L R : List Bool) :
    run0 table 3 ⟨3,true::false::L,true::R⟩ =
      some ⟨4,true::false::true::L,R⟩ := by rfl

theorem oneRun (n : Nat) (L : List Bool) :
    run0 table (3+(n+1)) ⟨3,true::false::L,rword n⟩ =
      some (front (zpad n (false::true::L))) := by
  exact join0 (oneAtom L (rep [true] n++[false])) (sweep n (false::true::L))

theorem oneCapAtom (R : List Bool) :
    run0 table 3 ⟨3,[true],true::R⟩ =
      some ⟨4,[true,false,true],R⟩ := by rfl

theorem oneCap (n : Nat) :
    run0 table (3+(n+1)) ⟨3,[true],rword n⟩ =
      some (front (zpad n [false,true])) :=
  join0 (oneCapAtom (rep [true] n++[false])) (sweep n [false,true])

theorem blankBase : run0 table 4 ⟨3,[],rword 0⟩ = some (front [true]) := by rfl

theorem blankAtom (R : List Bool) :
    run0 table 4 ⟨3,[],true::true::R⟩ = some ⟨4,[true,false,true],R⟩ := by rfl

theorem blankRun (n : Nat) :
    run0 table (4+n) ⟨3,[],rword n⟩ = some (front (zpad n [true])) := by
  cases n with
  | zero => exact blankBase
  | succ n =>
    have H := join0 (blankAtom (rep [true] n++[false])) (sweep n [false,true])
    simpa only [front,rword,zpad,rep,List.cons_append,List.nil_append,List.append_assoc,
      zero_comm] using H

theorem carryAtom (L R : List Bool) :
    run0 table 3 ⟨3,true::true::false::L,R⟩ =
      some ⟨3,L,true::true::true::R⟩ := by rfl

theorem carryCapAtom (R : List Bool) :
    run0 table 3 ⟨3,[true,true],R⟩ = some ⟨3,[],true::true::true::R⟩ := by rfl

theorem carryStep (k : Nat) (L : List Bool) :
    run0 table 3 ⟨3,true::true::false::L,rword (3*k)⟩ =
      some ⟨3,L,rword (3*(k+1))⟩ := by
  rw [show 3*(k+1)=3*k+3 by omega]
  exact carryAtom L _

theorem carryCap (k : Nat) :
    run0 table 3 ⟨3,[true,true],rword (3*k)⟩ =
      some ⟨3,[],rword (3*(k+1))⟩ := by
  rw [show 3*(k+1)=3*k+3 by omega]
  exact carryCapAtom _

theorem padGood (k : Nat) (L : List Bool) (h : Good L) : Good (zpad (3*k) L) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show 3*(k+1)=3*k+3 by omega]
    exact Good.digit false false _ ih

theorem carry (L : List Bool) (h : Good L) (k : Nat) :
    ∃ t L', 0<t ∧ Good L' ∧ run0 table t ⟨3,L,rword (3*k)⟩ = some (front L') := by
  induction h generalizing k with
  | cap1 =>
    exact ⟨3+(3*k+1),_,by omega,padGood k _ (Good.cap2 false),oneCap (3*k)⟩
  | cap2 b =>
    cases b with
    | false =>
      exact ⟨4+3*k,_,by omega,padGood k _ (Good.cap2 true),zeroRun (3*k) [true]⟩
    | true =>
      exact ⟨3+(4+3*(k+1)),_,by omega,padGood (k+1) _ Good.cap1,
        join0 (carryCap k) (blankRun (3*(k+1)))⟩
  | digit a b L hg ih =>
    cases a with
    | false =>
      exact ⟨4+3*k,_,by omega,padGood k _ (Good.digit true b L hg),zeroRun (3*k) _⟩
    | true =>
      cases b with
      | false =>
        exact ⟨3+(3*k+1),_,by omega,padGood k _ (Good.digit false true L hg),oneRun (3*k) _⟩
      | true =>
        obtain ⟨t,L',ht,hg',hr⟩ := ih (k+1)
        exact ⟨3+t,L',by omega,hg',join0 (carryStep k L) hr⟩

theorem next (L : List Bool) (h : Good L) :
    ∃ t L', 0<t ∧ Good L' ∧ run0 table t (front L) = some (front L') := by
  obtain ⟨t,L',ht,hg,hr⟩ := carry L h 0
  exact ⟨2+t,L',by omega,hg,join0 (enter L) hr⟩

theorem arbitrary (n : Nat) :
    ∃ t L, n≤t ∧ Good L ∧ run0 table t ⟨0,[],[]⟩ = some (front L) := by
  induction n with
  | zero => exact ⟨14,_,by omega,Good.cap2 false,first⟩
  | succ n ih =>
    obtain ⟨t,L,ht,hg,hr⟩ := ih
    obtain ⟨a,L',ha,hg',hs⟩ := next L hg
    exact ⟨t+a,L',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,L,ht,hg,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (front L) :=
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

#print axioms next
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D14V03QuadCounter
