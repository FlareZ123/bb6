import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F17ThreeGrowth
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent2 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, some ⟨false,false,4⟩, some ⟨true,false,5⟩])
def parent3 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨true,false,4⟩, some ⟨false,false,4⟩, some ⟨true,false,5⟩])
def parent4 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,4⟩, some ⟨true,false,4⟩, some ⟨false,false,0⟩, some ⟨false,false,0⟩, some ⟨true,true,2⟩, some ⟨false,false,4⟩, some ⟨true,false,5⟩])

def head : List Bool := [false,false,true,true,true,false,false,true]
def prefixInv (z : Z0) : Prop := ∃ R : List Bool, ZEq z ⟨0,[],head++R⟩
theorem prefixStep (v : Bool) (R : List Bool) :
    run0 (if v then parent4 else parent3) (if v then 23 else 15) ⟨0,[false],head++R⟩ =
      some ⟨0,[],head++(if v then [false,true,true] else [false,false,true])++R⟩ := by cases v <;> rfl
theorem prefixEntry (v : Bool) :
    run0 (if v then parent4 else parent3) 24 ⟨0,[],[]⟩ =
      some ⟨0,[],head++[true]⟩ := by cases v <;> rfl
theorem prefixProgress (v : Bool) (z : Z0) (h : prefixInv z) :
    ∃ k z', 0<k ∧ run0 (if v then parent4 else parent3) k z=some z' ∧ prefixInv z' := by
  obtain ⟨R,he⟩ := h
  have hpad : ZEq ⟨0,[false],head++R⟩ ⟨0,[],head++R⟩ :=
    ⟨rfl,stack_symm (stack_blank 1),stack_refl _⟩
  have hh : ZEq ⟨0,[false],head++R⟩ z := z_trans hpad (z_symm he)
  obtain ⟨w,hw,hw'⟩ := run_congr _ _ hh (prefixStep v R)
  refine ⟨_,w,by cases v <;> decide,hw,(if v then [false,true,true] else [false,false,true])++R,?_⟩
  simpa only [List.append_assoc] using z_symm hw'
theorem prefixNever (v : Bool) (m : Machine) (hm : compatible (if v then parent4 else parent3) m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section _ prefixInv 24 _ (prefixEntry v)
    ⟨[true],z_refl _⟩ (prefixProgress v) m hm
theorem cover3 (B : Nat) : Cover (WeightedBound B) parent3 := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (prefixNever false m hm)
theorem cover4 (B : Nat) : Cover (WeightedBound B) parent4 := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (prefixNever true m hm)

def endWord : List Bool := [false,false,true]
def onesInv (z : Z0) : Prop := ∃ n : Nat, ZEq z ⟨0,[],[false,false]++ones (n+3)++endWord⟩

theorem enter2 (R : List Bool) :
    run0 parent2 7 ⟨0,[false],[false,false,true,true,true]++R⟩ =
      some ⟨4,[true,false,true,true,true,true],R⟩ := by rfl
theorem loop2 (L R : List Bool) :
    run0 parent2 3 ⟨4,true::false::L,true::R⟩ =
      some ⟨4,true::false::true::L,R⟩ := by rfl
theorem loopRep2 (n : Nat) (L R : List Bool) :
    run0 parent2 (3*n) ⟨4,true::false::L,ones n++R⟩ =
      some ⟨4,true::false::(ones n++L),R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := loop2 L (ones n++R)
    have h2 := ih (true::L)
    have hh := join0 h1 h2
    rw [show 3+3*n=3*(n+1) by omega,ones_snoc] at hh
    exact hh
theorem bridge2 (L : List Bool) :
    run0 parent2 14 ⟨4,true::false::L,endWord⟩ =
      some ⟨5,ones 4++L,endWord⟩ := by rfl
theorem sweep2 (n : Nat) (R : List Bool) :
    run0 parent2 n ⟨5,ones n,R⟩ =
      some ⟨5,[],ones n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 parent2 1 ⟨5,ones (n+1),R⟩ =
        some ⟨5,ones n,true::R⟩ := by rfl
    have hh := join0 h1 (ih (true::R))
    rw [show 1+n=n+1 by omega,ones_snoc] at hh
    exact hh
theorem finish2 (R : List Bool) :
    run0 parent2 2 ⟨5,[],R⟩ = some ⟨0,[],false::false::R⟩ := by rfl
theorem grow2 (n : Nat) :
    Live parent2 ⟨0,[],[false,false]++ones (n+3)++endWord⟩
      ⟨0,[],[false,false]++ones (n+8)++endWord⟩ := by
  have h1 := enter2 (ones n++endWord)
  have h2 := loopRep2 n (ones 4) endWord
  have h3 := bridge2 (ones n++ones 4)
  have h4 := sweep2 (n+8) endWord
  have h5 := finish2 (ones (n+8)++endWord)
  have h1' : run0 parent2 7 ⟨0,[false],[false,false]++ones (n+3)++endWord⟩ =
      some ⟨4,true::false::ones 4,ones n++endWord⟩ := by
    rw [show n+3=3+n by omega,ones_add]
    exact h1
  have h3' : run0 parent2 14 ⟨4,true::false::(ones n++ones 4),endWord⟩ =
      some ⟨5,ones (n+8),endWord⟩ := by
    have he : ones 4 ++ (ones n ++ ones 4) = ones (n+8) := by
      rw [← List.append_assoc,← ones_add,← ones_add,show 4+n+4=n+8 by omega]
    rw [he] at h3
    exact h3
  have hh := join0 (join0 (join0 (join0 h1' h2) h3') h4) h5
  apply live_source _ (live_exact _ (by omega) hh)
  exact ⟨rfl,stack_symm (stack_blank 1),stack_refl _⟩
theorem entry2 : run0 parent2 61 ⟨0,[],[]⟩ =
    some ⟨0,[],[false,false]++ones 10++endWord⟩ := by rfl
theorem progress2 (z : Z0) (h : onesInv z) :
    ∃ k z', 0<k ∧ run0 parent2 k z=some z' ∧ onesInv z' := by
  obtain ⟨n,he⟩ := h
  obtain ⟨k,w,hk,hw,hw'⟩ := live_source _ (grow2 n) (z_symm he)
  exact ⟨k,w,hk,hw,n+5,hw'⟩
theorem never2 (m : Machine) (hm : compatible parent2 m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section parent2 onesInv 61 _ entry2
    ⟨7,z_refl _⟩ progress2 m hm
theorem cover2 (B : Nat) : Cover (WeightedBound B) parent2 := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never2 m hm)
#print axioms cover2
#print axioms cover3
#print axioms cover4
theorem all_covers (B : Nat) : Cover (WeightedBound B) parent2 ∧ Cover (WeightedBound B) parent3 ∧ Cover (WeightedBound B) parent4 := ⟨cover2 B,cover3 B,cover4 B⟩
#print axioms all_covers
end BB6.Agent10F17ThreeGrowth
