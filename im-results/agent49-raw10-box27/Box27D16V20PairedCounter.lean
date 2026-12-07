import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D16V20PairedCounter
open BB6Coverage BB6Coverage.Agent31Pump

-- Exact row [8,16,11,-1,13,13,16,20,23,4,18,21].
-- The only undefined transition is B1.
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,true,3⟩)
  | 1, false => some (some ⟨true,false,2⟩)
  | 2, false => some (some ⟨false,false,3⟩)
  | 2, true => some (some ⟨false,false,3⟩)
  | 3, false => some (some ⟨true,true,3⟩)
  | 3, true => some (some ⟨true,true,4⟩)
  | 4, false => some (some ⟨true,false,5⟩)
  | 4, true => some (some ⟨true,true,0⟩)
  | 5, false => some (some ⟨false,true,4⟩)
  | 5, true => some (some ⟨false,false,5⟩)
  | _,_ => none

def one3 : List Bool := [true,true,true]
def zero3 : List Bool := [false,false,false]

-- Right digits duplicate their second bit; the last digit may be short.
inductive Digits : List Bool → Prop
  | empty : Digits []
  | last : Digits [true]
  | digit (a b : Bool) (R : List Bool) : Digits R → Digits (a::b::b::R)
inductive GoodR : List Bool → Prop
  | empty : GoodR []
  | cons (R : List Bool) : Digits R → GoodR (false::R)

def front (k : Nat) (R : List Bool) : Z0 :=
  ⟨0,false::true::(rep one3 k ++ [false]),R⟩
def carry (k : Nat) (S : List Bool) : Z0 :=
  ⟨0,true::true::(rep one3 k ++ [false]),true::S⟩

theorem entry : run0 table 14 ⟨0,[],[]⟩ = some (front 0 [false,true]) := by rfl
theorem flip (R : List Bool) :
    run0 table 20 (front 0 (false::false::R)) =
      some (front 0 (false::true::R)) := by rfl
theorem frontEmpty :
    run0 table 20 (front 0 []) = some (front 0 [false,true]) := by rfl
theorem frontBlank :
    run0 table 20 (front 0 [false]) = some (front 0 [false,true]) := by rfl
theorem enter (R : List Bool) :
    run0 table 10 (front 0 (false::true::R)) =
      some (carry 0 (true::R)) := by rfl

theorem push (k : Nat) (R : List Bool) :
    run0 table 3 (carry k (true::true::true::R)) =
      some (carry (k+1) R) := by rfl
theorem carryBit (k : Nat) (R : List Bool) :
    run0 table 3 (carry k (true::false::false::R)) =
      some (front (k+1) (false::R)) := by rfl
theorem carryShort (k : Nat) :
    run0 table 3 (carry k [true]) = some (front (k+1) []) := by rfl
theorem stop (k : Nat) (R : List Bool) :
    run0 table 3 (carry k (false::R)) =
      some ⟨5,rep one3 (k+1) ++ [false],true::R⟩ := by rfl
theorem stopEmpty (k : Nat) :
    run0 table 3 (carry k []) =
      some ⟨5,rep one3 (k+1) ++ [false],[true]⟩ := by rfl
theorem flushAtom (k : Nat) (R : List Bool) :
    run0 table 5 (front (k+1) (false::R)) =
      some ⟨5,true::(rep one3 (k+1) ++ [false]),true::true::R⟩ := by rfl
theorem flushEmptyAtom (k : Nat) :
    run0 table 5 (front (k+1) []) =
      some ⟨5,true::(rep one3 (k+1) ++ [false]),[true,true]⟩ := by rfl

theorem sweepOne (L R : List Bool) :
    run0 table 1 ⟨5,true::L,R⟩ = some ⟨5,L,false::R⟩ := by rfl
theorem sweepAtom (L R : List Bool) :
    run0 table 3 ⟨5,one3++L,R⟩ = some ⟨5,L,zero3++R⟩ := by rfl
theorem sweep (k : Nat) (L R : List Bool) :
    run0 table (3*k) ⟨5,rep one3 k ++ L,R⟩ =
      some ⟨5,L,rep zero3 k ++ R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have H := join0 (sweepAtom (rep one3 k ++ L) R) (ih (zero3++R))
    simp only [rep,List.append_assoc] at H ⊢
    rw [← List.append_assoc (rep zero3 k) zero3 R,rep_snoc] at H
    simpa [Nat.mul_succ,Nat.add_comm] using H

theorem finish (R : List Bool) :
    run0 table 4 ⟨5,[false],false::false::R⟩ =
      some (front 0 R) := by rfl

theorem padGood (k : Nat) (R : List Bool) (h : Digits R) :
    Digits (rep zero3 k ++ R) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simpa [rep,zero3,List.append_assoc] using Digits.digit false false _ ih

theorem stopReturn (k : Nat) (R : List Bool) :
    run0 table (3+3*(k+1)+4) (carry k (false::R)) =
      some (front 0 (false::(rep zero3 k ++ true::R))) := by
  have H := join0 (stop k R) (sweep (k+1) [false] (true::R))
  exact join0 H (finish (false::(rep zero3 k ++ true::R)))

theorem stopEmptyReturn (k : Nat) :
    run0 table (3+3*(k+1)+4) (carry k []) =
      some (front 0 (false::(rep zero3 k ++ [true]))) := by
  have H := join0 (stopEmpty k) (sweep (k+1) [false] [true])
  exact join0 H (finish (false::(rep zero3 k ++ [true])))

theorem flushReturn (k : Nat) (R : List Bool) :
    run0 table (5+1+3*(k+1)+4) (front (k+1) (false::R)) =
      some (front 0 (false::(rep zero3 k ++ false::true::true::R))) := by
  have H := join0 (flushAtom k R)
    (sweepOne (rep one3 (k+1) ++ [false]) (true::true::R))
  have J := join0 H (sweep (k+1) [false] (false::true::true::R))
  exact join0 J (finish (false::(rep zero3 k ++ false::true::true::R)))

theorem flushEmptyReturn (k : Nat) :
    run0 table (5+1+3*(k+1)+4) (front (k+1) []) =
      some (front 0 (false::(rep zero3 k ++ [false,true,true]))) := by
  have H := join0 (flushEmptyAtom k)
    (sweepOne (rep one3 (k+1) ++ [false]) [true,true])
  have J := join0 H (sweep (k+1) [false] [false,true,true])
  exact join0 J (finish (false::(rep zero3 k ++ [false,true,true])))

theorem carryReturn (k : Nat) (S : List Bool) (h : Digits S) :
    ∃ t j R, 0<t ∧ GoodR R ∧ run0 table t (carry k S) = some (front j R) := by
  induction h generalizing k with
  | empty =>
    exact ⟨_,0,_,by omega,GoodR.cons _ (padGood k _ Digits.last),stopEmptyReturn k⟩
  | last =>
    exact ⟨3,k+1,[],by omega,GoodR.empty,carryShort k⟩
  | digit a b R h ih =>
    cases a
    · exact ⟨_,0,_,by omega,GoodR.cons _ (padGood k _ (Digits.digit true b R h)),
        stopReturn k (b::b::R)⟩
    · cases b
      · exact ⟨3,k+1,_,by omega,GoodR.cons R h,carryBit k R⟩
      · obtain ⟨t,j,R',ht,hg,hr⟩ := ih (k+1)
        exact ⟨3+t,j,R',by omega,hg,join0 (push k R) hr⟩

theorem next (k : Nat) (R : List Bool) (h : GoodR R) :
    ∃ t j R', 0<t ∧ GoodR R' ∧ run0 table t (front k R) = some (front j R') := by
  cases k with
  | zero =>
    cases h with
    | empty => exact ⟨20,0,_,by omega,GoodR.cons _ Digits.last,frontEmpty⟩
    | cons S hS =>
      cases hS with
      | empty => exact ⟨20,0,_,by omega,GoodR.cons _ Digits.last,frontBlank⟩
      | last => exact ⟨13,1,[],by omega,GoodR.empty,join0 (enter []) (carryShort 0)⟩
      | digit a b T hT =>
        cases a
        · exact ⟨20,0,_,by omega,GoodR.cons _ (Digits.digit true b T hT),flip (b::b::T)⟩
        · obtain ⟨t,j,R',ht,hg,hr⟩ := carryReturn 0 _ (Digits.digit true b T hT)
          exact ⟨10+t,j,R',by omega,hg,join0 (enter (b::b::T)) hr⟩
  | succ k =>
    cases h with
    | empty =>
      exact ⟨_,0,_,by omega,GoodR.cons _ (padGood k _ (Digits.digit false true [] Digits.empty)),
        flushEmptyReturn k⟩
    | cons S hS =>
      exact ⟨_,0,_,by omega,GoodR.cons _ (padGood k _ (Digits.digit false true S hS)),
        flushReturn k S⟩

theorem arbitrary (n : Nat) :
    ∃ t k R, n≤t ∧ GoodR R ∧ run0 table t ⟨0,[],[]⟩ = some (front k R) := by
  induction n with
  | zero => exact ⟨14,0,_,by omega,GoodR.cons _ Digits.last,entry⟩
  | succ n ih =>
    obtain ⟨t,k,R,ht,hg,hr⟩ := ih
    obtain ⟨a,j,R',ha,hg',hs⟩ := next k R hg
    exact ⟨t+a,j,R',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,R,ht,hg,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (front k R) :=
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

#print axioms carryReturn
#print axioms next
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D16V20PairedCounter
