import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent30F14Ternary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def parent : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, some ⟨false,true,0⟩,
  some ⟨false,true,3⟩, some ⟨true,true,0⟩,
  some ⟨true,false,4⟩, some ⟨true,true,4⟩,
  some ⟨false,false,0⟩, none,
  some ⟨true,false,0⟩, some ⟨true,false,2⟩])

def P : List Bool := [false,true]
def Q : List Bool := [true,false]

theorem push (L R : List Bool) :
    run0 parent 3 ⟨0,false::L,false::true::false::R⟩ =
      some ⟨0,false::true::true::true::L,R⟩ := rfl
theorem zero (L R : List Bool) :
    run0 parent 6 ⟨0,false::L,false::false::false::R⟩ =
      some ⟨5,true::L,false::false::true::R⟩ := rfl
theorem one (L R : List Bool) :
    run0 parent 8 ⟨0,false::L,false::false::true::false::R⟩ =
      some ⟨5,true::L,false::true::false::false::R⟩ := rfl
theorem pop (L R : List Bool) :
    run0 parent 9 ⟨5,true::true::true::true::L,R⟩ =
      some ⟨5,true::L,false::false::false::R⟩ := rfl

theorem carry (ds : List Digit) (L : List Bool) :
    Live parent ⟨0,false::L,code true ds⟩
      ⟨5,true::L,code true (inc ds)⟩ := by
  induction ds generalizing L with
  | nil =>
    apply live_target parent (live_exact parent (by omega) (zero L []))
    exact ⟨rfl,stack_refl _,stack_pad [false,false,true] 3⟩
  | cons d ds ih =>
    cases d with
    | d0 =>
      exact live_exact parent (by omega) (zero L (code true ds))
    | d1 =>
      obtain ⟨R,he⟩ := code_zero_head true ds
      change Live parent ⟨0,false::L,false::false::true::code true ds⟩
        ⟨5,true::L,false::true::false::code true ds⟩
      rw [he]
      exact live_exact parent (by omega) (one L R)
    | d2 =>
      exact live_prefix parent (push L (code true ds))
        (live_trans parent (ih (true::true::true::L))
          (live_exact parent (by omega) (pop L (code true (inc ds)))))

theorem turn (L R : List Bool) :
    run0 parent 4 ⟨5,true::false::L,false::R⟩ =
      some ⟨0,true::false::L,false::R⟩ := rfl
theorem pairL (L R : List Bool) :
    run0 parent 2 ⟨0,true::(P++L),R⟩ =
      some ⟨0,true::L,Q++R⟩ := rfl
theorem bottom (R : List Bool) :
    run0 parent 2 ⟨0,[true,false],R⟩ =
      some ⟨0,[],Q++R⟩ := rfl
theorem pairR (L R : List Bool) :
    run0 parent 2 ⟨0,false::L,Q++R⟩ =
      some ⟨0,false::(P++L),R⟩ := rfl

theorem left_run (n : Nat) (R : List Bool) :
    run0 parent (2*n) ⟨0,true::(rep P n++[false]),R⟩ =
      some ⟨0,[true,false],rep Q n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (pairL (rep P n++[false]) R) (ih (Q++R))
    rw [Nat.mul_succ,Nat.add_comm (2*n) 2]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q n) Q R,rep_snoc Q n] using h

theorem sweep (n : Nat) (R : List Bool) :
    Live parent ⟨0,true::(rep P n++[false]),R⟩
      ⟨0,false::(rep P (n+1)++[false]),R⟩ := by
  apply live_prefix parent (left_run n R)
  have hB : Live parent ⟨0,[true,false],rep Q n++R⟩
      ⟨0,[false],rep Q (n+1)++R⟩ := by
    apply live_target parent (live_exact parent (by omega) (bottom (rep Q n++R)))
    exact ⟨rfl,stack_blank 1,stack_refl _⟩
  apply live_trans parent hB
  have hr := transferR parent P Q 2 (n+1) pairR [] R
  simp only [List.append_nil] at hr
  apply live_target parent (live_exact parent (by omega) hr)
  exact ⟨rfl,stack_cons false (stack_pad (rep P (n+1)) 1),stack_refl _⟩

def cfg (n : Nat) (ds : List Digit) : Z0 :=
  ⟨0,false::(rep P n++[false]),code true ds⟩

theorem advance (n : Nat) (ds : List Digit) :
    Live parent (cfg n ds) (cfg (n+1) (inc ds)) := by
  apply live_trans parent (carry ds (rep P n++[false]))
  have hT : Live parent ⟨5,true::(rep P n++[false]),code true (inc ds)⟩
      ⟨0,true::(rep P n++[false]),code true (inc ds)⟩ := by
    obtain ⟨R,he⟩ := code_zero_head true (inc ds)
    rw [he]
    cases n <;> exact live_exact parent (by omega) (turn _ _)
  exact live_trans parent hT (sweep n (code true (inc ds)))

def Inv (z : Z0) : Prop := ∃ n ds, ZEq z (cfg n ds)

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m := by
  apply BB6.Agent10F02Correlated.never_of_section parent Inv 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨0,[],rfl,stack_blank 2,stack_blank 3⟩
  · intro z hz
    obtain ⟨n,ds,he⟩ := hz
    obtain ⟨k,w,hk,hw,he'⟩ := live_source parent (advance n ds) (z_symm he)
    exact ⟨k,w,hk,hw,n+1,inc ds,he'⟩

theorem cover (b : Nat) : Cover (WeightedBound b) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never b m (never m hm)

#print axioms carry
#print axioms advance
#print axioms cover
end BB6.Agent30F14Ternary
