import TernaryCounterCore
namespace BB6.TernaryBCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter
set_option maxHeartbeats 0

def srcB (k : Nat) (R : List Bool) : Z0 := ⟨1,false::ones k,R⟩
def dstB (k : Nat) (R : List Bool) : Z0 := ⟨1,[false],zeros k++R⟩

theorem finishB (p : PartialMachine)
    (hF1 : p (5,true) = some (some ⟨false,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,1⟩))
    (k : Nat) (R : List Bool) :
    Live p ⟨5,ones k,false::R⟩ (dstB k R) := by
  have h := sweepF p hF1 k (false::R)
  rw [zeros_snoc] at h
  have h2 : run0 p 1 ⟨5,[],false::(zeros k++R)⟩ =
      some ⟨1,[false,false],zeros k++R⟩ := by simp [run0,step0,hF0,move0]
  exact ⟨k+1,_,by omega,join0 h h2,⟨rfl,stack_symm (stack_pad [false] 1),stack_refl _⟩⟩

theorem clearB (p : PartialMachine)
    (hA1 : p (0,true) = some (some ⟨false,false,5⟩))
    (hF1 : p (5,true) = some (some ⟨false,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,1⟩))
    (k : Nat) (R : List Bool) :
    Live p ⟨0,true::ones k,R⟩ (dstB k R) := by
  have h : run0 p 1 ⟨0,true::ones k,R⟩ =
      some ⟨5,ones k,false::R⟩ := by simp [run0,step0,hA1,move0]
  exact live_prefix p h (finishB p hF1 hF0 k R)

def pair : Digit → List Bool
  | .d0 => [false,false]
  | .d1 => [false,true]
  | .d2 => [true,false]

def codeB : List Digit → List Bool
  | [] => [false,false]
  | d::ds => pair d ++ codeB ds

structure LawsB (p : PartialMachine) : Prop where
  zero : ∀ k R, Live p (srcB k (false::false::R)) (dstB k (false::true::R))
  one : ∀ k R, Live p (srcB k (false::true::R)) (dstB k (true::false::R))
  carry : ∀ k R z, Live p (srcB (k+2) R) z → Live p (srcB k (true::false::R)) z

theorem incrementB (p : PartialMachine) (h : LawsB p)
    (ds : List Digit) (k : Nat) :
    Live p (srcB k (codeB ds)) (dstB k (codeB (inc ds))) := by
  induction ds generalizing k with
  | nil =>
    apply live_target p (h.zero k [])
    refine ⟨rfl,stack_refl _,?_⟩
    change StackEq (zeros k++[false,true]) (zeros k++[false,true,false,false])
    rw [← show [false,true]++List.replicate 2 false = [false,true,false,false] by rfl,← List.append_assoc]
    exact stack_pad (zeros k++[false,true]) 2
  | cons d ds ih =>
    cases d with
    | d0 => exact h.zero k (codeB ds)
    | d1 => exact h.one k (codeB ds)
    | d2 =>
      have hh := h.carry k (codeB ds) _ (ih (k+2))
      simpa only [codeB,inc,dstB,show pair .d0 = zeros 2 by rfl,show pair .d2 = [true,false] by rfl,List.cons_append,List.nil_append,zeros_add,List.append_assoc] using hh

#print axioms incrementB
end BB6.TernaryBCounter
