import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREOneLF52_53
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

-- v=false is 1LF row 52 (two holes); v=true is row 53 (one hole).
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,if v then 3 else 1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => if v then some (some ⟨false,false,1⟩) else none
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | _,_ => none

inductive PairWord : List Bool → Prop
  | nil : PairWord []
  | zero {L : List Bool} : PairWord L → PairWord (false :: L)
  | pair {L : List Bool} : PairWord L → PairWord (true :: true :: L)

def Good (z : Z0) : Prop :=
  ∃ L R : List Bool, z = ⟨0,L,true::true::R⟩ ∧ PairWord L

def Return (v : Bool) (z : Z0) : Prop :=
  ∃ k : Nat, ∃ z' : Z0, 0 < k ∧ Good z' ∧ run0 (table v) k z = some z'

theorem prepend {v : Bool} {z z' : Z0} (k : Nat)
    (h : run0 (table v) k z = some z') (h' : Return v z') :
    Return v z := by
  obtain ⟨j,u,hj,hu,hr⟩ := h'
  exact ⟨k+j,u,by omega,hu,join0 h hr⟩

-- E1 scans a finite right run of ones; E0 and F0 pop the two zero guards.
theorem finishE (v : Bool) (U L : List Bool) (hl : PairWord L) :
    Return v ⟨4,U.headD false :: false :: L,U.tail⟩ := by
  induction U generalizing L with
  | nil =>
    exact ⟨2,⟨0,L,[true,true]⟩,by decide,⟨L,[],rfl,hl⟩,by cases v <;> rfl⟩
  | cons b U ih =>
    cases b with
    | false =>
      exact ⟨2,⟨0,L,true::true::U⟩,by decide,⟨L,U,rfl,hl⟩,by cases v <;> rfl⟩
    | true =>
      have h : run0 (table v) 1 ⟨4,true::false::L,U⟩ =
          some ⟨4,U.headD false::false::false::L,U.tail⟩ := by cases v <;> rfl
      exact prepend 1 h (ih (false::L) (PairWord.zero hl))

-- B scans pairs of ones to the left, then constructs the E zero guard.
theorem finishB (v : Bool) (L R : List Bool) (hl : PairWord L) :
    Return v ⟨1,L,false::false::R⟩ := by
  induction hl generalizing R with
  | nil =>
    have h : run0 (table v) 5 ⟨1,[],false::false::R⟩ =
        some ⟨4,R.headD false::false::true::true::[],R.tail⟩ := by cases v <;> rfl
    exact prepend 5 h (finishE v R [true,true] (PairWord.pair PairWord.nil))
  | @zero L hL ih =>
    have h : run0 (table v) 5 ⟨1,false::L,false::false::R⟩ =
        some ⟨4,R.headD false::false::true::true::L,R.tail⟩ := by cases v <;> rfl
    exact prepend 5 h (finishE v R (true::true::L) (PairWord.pair hL))
  | @pair L hL ih =>
    have h : run0 (table v) 2 ⟨1,true::true::L,false::false::R⟩ =
        some ⟨1,L,false::false::false::false::R⟩ := by cases v <;> rfl
    exact prepend 2 h (ih (false::false::R))

theorem returnA (v : Bool) (z : Z0) (hz : Good z) : Return v z := by
  obtain ⟨L,R,rfl,hl⟩ := hz
  cases hl with
  | nil =>
    have h : run0 (table v) 3 ⟨0,[],true::true::R⟩ =
        some ⟨1,[],false::false::true::R⟩ := by cases v <;> rfl
    exact prepend 3 h (finishB v [] (true::R) PairWord.nil)
  | @zero L hL =>
    have h : run0 (table v) 3 ⟨0,false::L,true::true::R⟩ =
        some ⟨1,L,false::false::true::R⟩ := by cases v <;> rfl
    exact prepend 3 h (finishB v L (true::R) hL)
  | @pair L hL =>
    exact ⟨4,⟨0,L,true::true::true::true::R⟩,by decide,
      ⟨L,true::true::R,rfl,hL⟩,by cases v <;> rfl⟩

def entry : Z0 := ⟨0,[],[true,true,false,true,true,true,true]⟩
theorem seed (v : Bool) : run0 (table v) 15 ⟨0,[],[]⟩ = some entry := by cases v <;> rfl
theorem seedGood : Good entry :=
  ⟨[],[false,true,true,true,true],rfl,PairWord.nil⟩

theorem arbitrary (v : Bool) (n : Nat) :
    ∃ t : Nat, ∃ z : Z0, n ≤ t ∧ Good z ∧ run0 (table v) t ⟨0,[],[]⟩ = some z := by
  induction n with
  | zero => exact ⟨15,entry,by decide,seedGood,seed v⟩
  | succ n ih =>
    obtain ⟨t,z,ht,hz,hr⟩ := ih
    obtain ⟨k,z',hk,hz',hr'⟩ := returnA v z hz
    exact ⟨t+k,z',by omega,hz',join0 hr hr'⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,u,ht,hu,hr⟩ := arbitrary v n
  have hz : (zrun (table v) t start).map project = some u :=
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

theorem LF52 (m : Machine) (hm : compatible (table false) m) : NeverHalts m :=
  never false m hm
theorem LF53 (m : Machine) (hm : compatible (table true) m) : NeverHalts m :=
  never true m hm
#print axioms LF52
#print axioms LF53
end BB6.Agent32Raw30ZeroREOneLF52_53
