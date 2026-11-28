import Raw48CounterCore

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw48Counter900
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw48Counter

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨true,false,5⟩)
  | _,_ => none

def O : List Bool := [true,true,true]
def base : List Bool := [true,true,false]

/-- Full triples ending in one, followed by zero or one residual cell. -/
inductive Digits : List Bool → Prop where
  | nil : Digits []
  | endBit (b : Bool) : Digits [b]
  | block (a b : Bool) {r : List Bool} : Digits r → Digits (a::b::true::r)

def e (k : Nat) (r : List Bool) : Z0 := ⟨4,rep O k++base,r⟩
def Good (z : Z0) : Prop := ∃ k r, Digits r ∧ z = e k r

theorem ones_digits (k : Nat) {r : List Bool} (hr : Digits r) : Digits (rep O k++r) := by
  induction k with
  | zero => exact hr
  | succ k ih => exact Digits.block true true ih

theorem carry (k : Nat) (b : Bool) (r : List Bool) :
    run0 table (if b then 3 else 5) (e k (false::b::true::r)) = some (e (k+1) r) := by
  cases k <;> cases b <;> rfl

theorem f_clear (k : Nat) (r : List Bool) :
    run0 table (3*k) ⟨5,rep O k++base,r⟩ = some ⟨5,base,rep O k++r⟩ := by
  simpa only [List.nil_append] using sweepL table 5 [] [] O O 3 (by intro L R; rfl) k base r

theorem reset_start (k : Nat) (r : List Bool) :
    run0 table 2 (e k (true::r)) = some ⟨5,rep O k++base,false::r⟩ := by
  cases k <;> rfl

theorem reset_end (r : List Bool) : run0 table 4 ⟨5,base,r⟩ = some (e 0 r) := by rfl

theorem reset (k : Nat) (r : List Bool) :
    run0 table (2+3*k+4) (e k (true::r)) = some (e 0 (rep O k++(false::r))) :=
  join0 (join0 (reset_start k r) (f_clear k (false::r))) (reset_end _)

theorem extend_nil (k : Nat) :
    run0 table 9 (e k []) = some ⟨4,true::(rep O k++base),O⟩ := by
  cases k <;> rfl

theorem extend_zero (k : Nat) :
    run0 table 9 (e k [false]) = some ⟨4,true::(rep O k++base),O⟩ := by
  cases k <;> rfl

theorem extra_reset_start (k : Nat) :
    run0 table 3 ⟨4,true::(rep O k++base),O⟩ =
      some ⟨5,rep O k++base,[true,false,true,true]⟩ := by rfl

theorem extend_return (k : Nat) (r : List Bool) (hr : r=[] ∨ r=[false]) :
    run0 table (9+3+3*k+4) (e k r) =
      some (e 0 (rep O k++[true,false,true,true])) := by
  have h : run0 table 9 (e k r) = some ⟨4,true::(rep O k++base),O⟩ := by
    rcases hr with rfl|rfl
    · exact extend_nil k
    · exact extend_zero k
  exact join0 (join0 (join0 h (extra_reset_start k)) (f_clear k _)) (reset_end _)

theorem progress (z : Z0) (hz : Good z) :
    ∃ n z', 0 < n ∧ run0 table n z = some z' ∧ Good z' := by
  obtain ⟨k,r,hr,rfl⟩ := hz
  cases hr with
  | nil => exact ⟨_,_,by omega,extend_return k [] (Or.inl rfl),0,_,
      ones_digits k (Digits.block true false (Digits.endBit true)),rfl⟩
  | endBit b =>
    cases b with
    | false => exact ⟨_,_,by omega,extend_return k [false] (Or.inr rfl),0,_,
        ones_digits k (Digits.block true false (Digits.endBit true)),rfl⟩
    | true => exact ⟨_,_,by omega,reset k [],0,_,ones_digits k (Digits.endBit false),rfl⟩
  | block a b hr =>
    rename_i r
    cases a with
    | false => exact ⟨_,_,by cases b <;> decide,carry k b r,k+1,r,hr,rfl⟩
    | true => exact ⟨_,_,by omega,reset k (b::true::r),0,_,
        ones_digits k (Digits.block false b hr),rfl⟩

theorem entry : run0 table 16 ⟨0,[],[]⟩ = some (e 0 [false,true,true]) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_progress table Good ⟨16,_,entry,0,_,Digits.block false true Digits.nil,rfl⟩ progress m hm

#print axioms never
end BB6.Agent50Raw48Counter900
