import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F10F19Ternary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def parent (right variant alt : Bool) : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, if alt then some ⟨false,false,3⟩ else none,
  some ⟨false,true,3⟩, some ⟨false,true,1⟩,
  some ⟨true,false,4⟩, some ⟨if alt then true else false,false,if alt then 0 else 3⟩,
  some ⟨false,false,0⟩, if alt then none else some ⟨false,false,5⟩,
  some ⟨false,false,if variant && !alt then 4 else 0⟩,
  some (if right then ⟨true,true,1⟩ else ⟨false,true,4⟩)])

def P : List Bool := [false,true]
def Q : List Bool := [false,false]
def cfg (k : Nat) (R : List Bool) : Z0 := ⟨1,false::(rep P k ++ [true]),R⟩

theorem carry (r v a : Bool) (k : Nat) (R : List Bool) :
    run0 (parent r v a) 2 (cfg k (true::false::R)) = some (cfg (k+1) R) := by
  cases r <;> cases v <;> cases a <;> rfl

theorem prepare (r v a b : Bool) (k : Nat) (R : List Bool) :
    run0 (parent r v a) (if a && b then 7 else 5) (cfg k (false::b::R)) =
      some ⟨5,rep P k++[true],false::b::(!b)::R⟩ := by
  cases r <;> cases v <;> cases a <;> cases b <;> rfl

theorem clearPair (r v a : Bool) (L R : List Bool) :
    run0 (parent r v a) 2 ⟨5,P++L,R⟩ = some ⟨5,L,Q++R⟩ := by
  cases r <;> cases v <;> cases a <;> rfl

theorem clear (r v a : Bool) (k : Nat) (R : List Bool) :
    run0 (parent r v a) (2*k) ⟨5,rep P k++[true],R⟩ =
      some ⟨5,[true],rep Q k++R⟩ := by
  exact transferL (parent r v a) P Q [] 2 k (clearPair r v a) [true] R

theorem commute_zero (k : Nat) (R : List Bool) :
    rep Q k++false::R = false::(rep Q k++R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change false::false::(rep Q k++false::R) = false::false::false::(rep Q k++R)
    rw [ih]

theorem terminal (r v a : Bool) (R : List Bool) :
    run0 (parent r v a) (if r then 1 else 3) ⟨5,[true],false::R⟩ =
      some (cfg 0 R) := by
  cases r <;> cases v <;> cases a <;> rfl

theorem finish (r v a b : Bool) (k : Nat) (R : List Bool) :
    Live (parent r v a) (cfg k (false::b::R)) (cfg 0 (rep Q k++b::(!b)::R)) := by
  have h := join0 (prepare r v a b k R) (clear r v a k (false::b::(!b)::R))
  rw [commute_zero] at h
  have h' := join0 h (terminal r v a (rep Q k++b::(!b)::R))
  exact live_exact _ (by cases r <;> cases a <;> cases b <;> simp <;> omega) h'

def enc : List Digit → List Bool
  | [] => [false,false]
  | .d0::ds => false::false::enc ds
  | .d1::ds => false::true::enc ds
  | .d2::ds => true::false::enc ds

theorem increment (r v a : Bool) (k : Nat) (ds : List Digit) :
    Live (parent r v a) (cfg k (enc ds)) (cfg 0 (rep Q k++enc (inc ds))) := by
  induction ds generalizing k with
  | nil =>
    apply live_target _ (finish r v a false k [])
    refine ⟨rfl,stack_refl _,?_⟩
    change StackEq (rep Q k++[false,true]) (rep Q k++[false,true,false,false])
    rw [← show [false,true]++List.replicate 2 false = [false,true,false,false] by rfl,← List.append_assoc]
    exact stack_pad _ 2
  | cons d ds ih =>
    cases d with
    | d0 => exact finish r v a false k (enc ds)
    | d1 => exact finish r v a true k (enc ds)
    | d2 =>
      have h := live_prefix _ (carry r v a k (enc ds)) (ih (k+1))
      change Live (parent r v a) (cfg k (true::false::enc ds)) (cfg 0 ((Q++rep Q k)++enc (inc ds))) at h
      rw [← rep_snoc Q k,List.append_assoc] at h
      exact h

def Inv (z : Z0) : Prop := ∃ ds, ZEq z (cfg 0 (enc ds))

theorem entry (r v a : Bool) :
    run0 (parent r v a) 1 ⟨0,[],[]⟩ = some (cfg 0 []) := by
  cases r <;> cases v <;> cases a <;> rfl

theorem cover (r v a : Bool) (B : Nat) : Cover (WeightedBound B) (parent r v a) := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section (parent r v a) Inv 1 _ (entry r v a) _ _ m hm
  · exact ⟨[],rfl,stack_refl _,stack_blank 2⟩
  · intro z hz
    obtain ⟨ds,he⟩ := hz
    obtain ⟨n,z',hn,hr,hz'⟩ := live_source _ (increment r v a 0 ds) (z_symm he)
    exact ⟨n,z',hn,hr,inc ds,hz'⟩

#print axioms cover
end BB6.Agent10F10F19Ternary
