import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent49.Box27D16V01Counter
open BB6Coverage BB6Coverage.Agent31Pump

/-!
The last unresolved D16/D1=1 row is a little-endian two-bit carry
counter with a zero separator. F1 is never read: every carry across
a saturated two-bit digit consumes the next zero, and the all-one
right stack is unwound to a zero-padded new digit string.
All local atoms below compute with arbitrary untouched tails.
-/
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true  => some (some ⟨false,true,1⟩)
  | 2,_     => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,true,3⟩)
  | 3,true  => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true  => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | _,_ => none

def ones : List Bool := [true,true,true]
def zeros : List Bool := [false,false,false]
def rword (k : Nat) : List Bool := true::(rep ones k++[true,true,false])
def pad (k : Nat) (L : List Bool) : List Bool := rep zeros k++L
def front (L : List Bool) : Z0 := ⟨0,true::true::false::L,[false]⟩
def phase (k : Nat) (L : List Bool) : Z0 := ⟨0,L,rword k⟩

inductive Good : List Bool → Prop
  | nil : Good []
  | cap1 : Good [true]
  | cap2 (b : Bool) : Good [b,true]
  | digit (a b : Bool) (L : List Bool) : Good L → Good (a::b::false::L)

theorem first : run0 table 9 ⟨0,[],[]⟩ = some (phase 0 []) := by rfl

theorem enter (L : List Bool) :
    run0 table 3 (front L) = some (phase 0 L) := by rfl

theorem carryAtom (k : Nat) (L : List Bool) :
    run0 table 3 (phase k (true::true::false::L)) = some (phase (k+1) L) := by rfl

theorem carryCap (k : Nat) :
    run0 table 3 (phase k [true,true]) = some (phase (k+1) []) := by rfl

theorem zeroEntry (L R : List Bool) :
    run0 table 1 ⟨0,false::L,true::R⟩ = some ⟨1,true::true::L,R⟩ := by rfl

theorem emptyEntry (R : List Bool) :
    run0 table 1 ⟨0,[],true::R⟩ = some ⟨1,[true,true],R⟩ := by rfl

theorem oneEntry (L R : List Bool) :
    run0 table 2 ⟨0,true::false::L,R⟩ = some ⟨1,true::true::L,R⟩ := by rfl

theorem capEntry (R : List Bool) :
    run0 table 2 ⟨0,[true],R⟩ = some ⟨1,[true,true],R⟩ := by rfl

theorem sweepAtom (L R : List Bool) :
    run0 table 3 ⟨1,true::L,ones++R⟩ =
      some ⟨1,true::false::false::false::L,R⟩ := by rfl

theorem sweep (k : Nat) (L R : List Bool) :
    run0 table (3*k) ⟨1,true::L,rep ones k++R⟩ =
      some ⟨1,true::pad k L,R⟩ := by
  simpa only [pad,List.nil_append,List.cons_append] using
    sweepR table 1 [true] [] ones zeros 3
      (by intro L R; exact sweepAtom L R) k L R

theorem returnZero (L : List Bool) :
    run0 table 8 ⟨1,true::L,[true,true,false]⟩ =
      some (front L) := by rfl

theorem returnOne (L : List Bool) :
    run0 table 9 ⟨1,true::L,[true,true,true,false]⟩ =
      some (front (false::L)) := by rfl

theorem rword_sweep (k : Nat) :
    rword k = rep ones k++[true,true,true,false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ones++rword k = ones++(rep ones k++[true,true,true,false])
    rw [ih]

theorem pad_comm (k : Nat) (L : List Bool) :
    false::pad k L = pad k (false::L) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change false::false::false::(false::pad k L) =
      false::false::false::pad k (false::L)
    rw [ih]

theorem pad_good (k : Nat) (L : List Bool) (h : Good L) : Good (pad k L) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Good.digit false false _ ih

theorem zeroStop (k : Nat) (L : List Bool) :
    run0 table (1+(3*k+8)) (phase k (false::L)) =
      some (front (pad k (true::L))) :=
  join0 (zeroEntry L _) (join0 (sweep k (true::L) [true,true,false])
    (returnZero (pad k (true::L))))

theorem emptyStop (k : Nat) :
    run0 table (1+(3*k+8)) (phase k []) =
      some (front (pad k [true])) :=
  join0 (emptyEntry _) (join0 (sweep k [true] [true,true,false])
    (returnZero (pad k [true])))

theorem oneStop (k : Nat) (L : List Bool) :
    run0 table (2+(3*k+9)) (phase k (true::false::L)) =
      some (front (pad k (false::true::L))) := by
  have h2 := sweep k (true::L) [true,true,true,false]
  rw [← rword_sweep k] at h2
  have h3 := returnOne (pad k (true::L))
  rw [pad_comm] at h3
  exact join0 (oneEntry L (rword k)) (join0 h2 h3)

theorem capStop (k : Nat) :
    run0 table (2+(3*k+9)) (phase k [true]) =
      some (front (pad k [false,true])) := by
  have h2 := sweep k [true] [true,true,true,false]
  rw [← rword_sweep k] at h2
  have h3 := returnOne (pad k [true])
  rw [pad_comm] at h3
  exact join0 (capEntry (rword k)) (join0 h2 h3)

/-- A single carry returns to a member of the same grammar, with
    no upper bound on the number of saturated digits. -/
theorem carry (L : List Bool) (h : Good L) (k : Nat) :
    ∃ t L', 0<t ∧ Good L' ∧ run0 table t (phase k L) = some (front L') := by
  induction h generalizing k with
  | nil => exact ⟨1+(3*k+8),_,by omega,pad_good k _ Good.cap1,emptyStop k⟩
  | cap1 => exact ⟨2+(3*k+9),_,by omega,pad_good k _ (Good.cap2 false),capStop k⟩
  | cap2 b =>
    cases b with
    | false => exact ⟨1+(3*k+8),_,by omega,pad_good k _ (Good.cap2 true),zeroStop k [true]⟩
    | true =>
      exact ⟨3+(1+(3*(k+1)+8)),_,by omega,pad_good (k+1) _ Good.cap1,
        join0 (carryCap k) (emptyStop (k+1))⟩
  | digit a b L hg ih =>
    cases a with
    | false =>
      exact ⟨1+(3*k+8),_,by omega,pad_good k _ (Good.digit true b L hg),
        zeroStop k (b::false::L)⟩
    | true =>
      cases b with
      | false =>
        exact ⟨2+(3*k+9),_,by omega,pad_good k _ (Good.digit false true L hg),
          oneStop k (false::L)⟩
      | true =>
        obtain ⟨t,L',ht,hg',hr⟩ := ih (k+1)
        exact ⟨3+t,L',by omega,hg',join0 (carryAtom k L) hr⟩

theorem next (L : List Bool) (h : Good L) :
    ∃ t L', 0<t ∧ Good L' ∧ run0 table t (phase 0 L) = some (phase 0 L') := by
  obtain ⟨t,L',ht,hg,hr⟩ := carry L h 0
  exact ⟨t+3,L',by omega,hg,join0 hr (enter L')⟩

theorem arbitrary (n : Nat) :
    ∃ t L, n≤t ∧ Good L ∧ run0 table t ⟨0,[],[]⟩ = some (phase 0 L) := by
  induction n with
  | zero => exact ⟨9,[],by omega,Good.nil,first⟩
  | succ n ih =>
    obtain ⟨t,L,ht,hg,hr⟩ := ih
    obtain ⟨a,L',ha,hg',hs⟩ := next L hg
    exact ⟨t+a,L',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,L,ht,hg,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (phase 0 L) :=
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

#print axioms carry
#print axioms next
#print axioms never
end BB6.Agent49.Box27D16V01Counter
