import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D12V17Counter
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where
  | slowZero | slowOne | fastOne

def writeF : Variant → Bool
  | .slowZero => false
  | _ => true

def nextE : Variant → Fin 6
  | .fastOne => 4
  | _ => 2

def p (v : Variant) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,_ => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,true,2⟩)
  | 3,true => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,nextE v⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨writeF v,true,0⟩)
  | _,_ => none

inductive Digits : List Bool → Prop where
  | empty : Digits []
  | short : Digits [false,true]
  | block (a b : Bool) {R : List Bool} : Digits R → Digits (false::a::b::R)

def block (v : Variant) : List Bool := [true,true,writeF v]
def zeros : List Bool := [false,false,false]
def ret (R : List Bool) : Z0 := ⟨5,[false,false],R⟩
def carry (v : Variant) (k : Nat) (R : List Bool) : Z0 := ⟨5,[true]++rep (block v) k++[false],R⟩
def eraseStart (v : Variant) (k : Nat) (R : List Bool) : Z0 := ⟨4,rep (block v) k++[false],[false]++R⟩
def eraseCost : Variant → Nat
  | .slowZero => 5
  | _ => 3

def prepCost (v : Variant) : Nat := eraseCost v+2

def entryCost : Variant → Nat
  | .slowZero => 19
  | _ => 17

theorem prefixDigits (k : Nat) (R : List Bool) (h : Digits R) : Digits (rep zeros k++R) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Digits.block false false ih

theorem eraseAtom (v : Variant) (L R : List Bool) :
    run0 (p v) (eraseCost v) ⟨4,[]++block v++L,[false]++R⟩ = some ⟨4,[]++L,[false]++zeros++R⟩ := by cases v <;> rfl

theorem erase (v : Variant) (k : Nat) (R : List Bool) :
    run0 (p v) (eraseCost v*k+1) (eraseStart v k R) = some (ret (rep zeros k++R)) := by
  have h := sweepL (p v) 4 [] [false] (block v) zeros (eraseCost v) (eraseAtom v) k [false] R
  simp only [List.nil_append] at h
  have turn : run0 (p v) 1 ⟨4,[false],[false]++rep zeros k++R⟩ = some (ret (rep zeros k++R)) := by cases v <;> rfl
  simpa only [eraseStart,List.append_assoc] using join0 h turn

theorem first (v : Variant) : run0 (p v) (entryCost v) ⟨0,[],[]⟩ = some (ret [false,false,true]) := by cases v <;> rfl

theorem enter (v : Variant) (R : List Bool) : run0 (p v) 2 (ret R) = some (carry v 0 R) := by cases v <;> rfl

theorem carryMax (v : Variant) (k : Nat) (R : List Bool) :
    run0 (p v) 3 (carry v k (false::true::true::R)) = some (carry v (k+1) R) := by cases v <;> rfl

theorem prepZero (v : Variant) (k : Nat) (R : List Bool) :
    run0 (p v) (prepCost v) (carry v k (false::false::R)) = some (eraseStart v k (false::true::R)) := by cases v <;> rfl

theorem prepEmpty (v : Variant) (k : Nat) :
    run0 (p v) (prepCost v) (carry v k []) = some (eraseStart v k [false,true]) := by cases v <;> rfl

theorem prepOne (v : Variant) (k : Nat) (R : List Bool) :
    run0 (p v) (4+eraseCost v) (carry v k (false::true::false::R)) = some (eraseStart v k (false::false::true::R)) := by cases v <;> rfl

theorem prepShort (v : Variant) (k : Nat) :
    run0 (p v) (4+eraseCost v) (carry v k [false,true]) = some (eraseStart v k [false,false,true]) := by cases v <;> rfl

theorem carry_return (v : Variant) (R : List Bool) (h : Digits R) (k : Nat) :
    ∃ t S, 0<t ∧ Digits S ∧ run0 (p v) t (carry v k R) = some (ret S) := by
  induction h generalizing k with
  | empty =>
    exact ⟨prepCost v+(eraseCost v*k+1),_,by omega,prefixDigits k _ Digits.short,join0 (prepEmpty v k) (erase v k _)⟩
  | short =>
    exact ⟨4+eraseCost v+(eraseCost v*k+1),_,by omega,prefixDigits k _ (Digits.block false true Digits.empty),join0 (prepShort v k) (erase v k _)⟩
  | @block a b R h ih =>
    cases a <;> cases b
    · exact ⟨prepCost v+(eraseCost v*k+1),_,by omega,prefixDigits k _ (Digits.block true false h),join0 (prepZero v k _) (erase v k _)⟩
    · exact ⟨prepCost v+(eraseCost v*k+1),_,by omega,prefixDigits k _ (Digits.block true true h),join0 (prepZero v k _) (erase v k _)⟩
    · exact ⟨4+eraseCost v+(eraseCost v*k+1),_,by omega,prefixDigits k _ (Digits.block false true h),join0 (prepOne v k _) (erase v k _)⟩
    · obtain ⟨t,S,ht,hS,hr⟩ := ih (k+1)
      exact ⟨3+t,S,by omega,hS,join0 (carryMax v k R) hr⟩

theorem never (v : Variant) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  apply never_of_return (p v) (fun z => ∃ R, Digits R ∧ z=ret R) (entryCost v) ?_ ?_ m hm
  · exact ⟨ret [false,false,true],⟨_,Digits.block false true Digits.empty,rfl⟩,first v⟩
  · intro z hz
    obtain ⟨R,h,rfl⟩ := hz
    obtain ⟨t,S,ht,hS,hr⟩ := carry_return v R h 0
    exact ⟨2+t,ret S,by omega,⟨S,hS,rfl⟩,join0 (enter v R) hr⟩

#print axioms carry_return
#print axioms never
end BB6.Agent49.Box27D12V17Counter
