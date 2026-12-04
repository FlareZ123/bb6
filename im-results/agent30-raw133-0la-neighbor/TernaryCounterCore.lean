import CorrelatedMacroTransport
import Lean.Elab.Tactic.Omega

namespace BB6.TernaryCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.CorrelatedMacro
set_option maxHeartbeats 0

def ones := rep [true]
def zeros := rep [false]

theorem zeros_snoc (k : Nat) (R : List Bool) :
    zeros k ++ false :: R = false :: (zeros k ++ R) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [zeros,rep] using congrArg (List.cons false) ih

theorem zeros_add (a b : Nat) : zeros (a+b) = zeros a ++ zeros b := by
  induction a with
  | zero => simp [zeros,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simpa [zeros,rep] using congrArg (List.cons false) ih

def src (k : Nat) (R : List Bool) : Z0 := ⟨0,false::ones k,R⟩
def dst (k : Nat) (R : List Bool) : Z0 := ⟨0,[false],zeros k++R⟩

/-- Positive time reachability up to blank padding. -/
def Live (p : PartialMachine) (a b : Z0) : Prop :=
  ∃ n z, 0<n ∧ run0 p n a = some z ∧ ZEq z b

theorem live_exact (p : PartialMachine) {a b : Z0} {n : Nat}
    (hn : 0<n) (h : run0 p n a = some b) : Live p a b :=
  ⟨n,b,hn,h,z_refl b⟩

theorem live_trans (p : PartialMachine) {a b c : Z0}
    (h : Live p a b) (g : Live p b c) : Live p a c := by
  obtain ⟨n,z,hn,hz,he⟩ := h
  obtain ⟨k,w,hk,hw,he'⟩ := g
  obtain ⟨w',hw',hww'⟩ := run_congr p k (z_symm he) hw
  exact ⟨n+k,w',by omega,join0 hz hw',z_trans (z_symm hww') he'⟩

theorem live_target (p : PartialMachine) {a b c : Z0}
    (h : Live p a b) (e : ZEq b c) : Live p a c := by
  obtain ⟨n,z,hn,hz,he⟩ := h
  exact ⟨n,z,hn,hz,z_trans he e⟩

theorem live_prefix (p : PartialMachine) {a b c : Z0} {n : Nat}
    (h : run0 p n a = some b) (g : Live p b c) : Live p a c := by
  obtain ⟨k,z,hk,hz,he⟩ := g
  exact ⟨n+k,z,by omega,join0 h hz,he⟩

/-- Splice at a virtual return: a carry can enter B instead of A,
    provided its first B configuration is exactly the next A0's successor. -/
theorem live_splice (p : PartialMachine) {a b c : Z0} {n : Nat}
    (h : run0 p (n+1) a = run0 p 1 b) (g : Live p b c) : Live p a c := by
  obtain ⟨k,z,hk,hz,he⟩ := g
  have hk' : k = 1+(k-1) := by omega
  rw [hk',run0_add] at hz
  have hn : run0 p ((n+1)+(k-1)) a = some z := by
    rw [run0_add,h]
    exact hz
  exact ⟨_,z,by omega,hn,he⟩

theorem sweepF (p : PartialMachine)
    (hF1 : p (5,true) = some (some ⟨false,false,5⟩))
    (k : Nat) (R : List Bool) :
    run0 p k ⟨5,ones k,R⟩ = some ⟨5,[],zeros k++R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h : run0 p 1 ⟨5,ones (k+1),R⟩ = some ⟨5,ones k,false::R⟩ := by
      simp [ones,rep,run0,step0,hF1,move0]
    have H := join0 h (ih (false::R))
    rw [show 1+k=k+1 by omega] at H
    rw [zeros_snoc] at H
    exact H

theorem finishF (p : PartialMachine)
    (hF1 : p (5,true) = some (some ⟨false,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,0⟩))
    (k : Nat) (R : List Bool) :
    Live p ⟨5,ones k,false::R⟩ (dst k R) := by
  have h := sweepF p hF1 k (false::R)
  rw [zeros_snoc] at h
  have h2 : run0 p 1 ⟨5,[],false::(zeros k++R)⟩ =
      some ⟨0,[false,false],zeros k++R⟩ := by simp [run0,step0,hF0,move0]
  exact ⟨k+1,_,by omega,join0 h h2,⟨rfl,stack_symm (stack_pad [false] 1),stack_refl _⟩⟩

theorem clearA (p : PartialMachine)
    (hA1 : p (0,true) = some (some ⟨false,false,5⟩))
    (hF1 : p (5,true) = some (some ⟨false,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,0⟩))
    (k : Nat) (R : List Bool) :
    Live p ⟨0,true::ones k,R⟩ (dst k R) := by
  have h : run0 p 1 ⟨0,true::ones k,R⟩ =
      some ⟨5,ones k,false::R⟩ := by simp [run0,step0,hA1,move0]
  exact live_prefix p h (finishF p hF1 hF0 k R)

inductive Digit where
  | d0 | d1 | d2
  deriving DecidableEq, Repr

def width (wide : Bool) : Nat := if wide then 3 else 2

/-- Two ternary codes: the width-three code has independent digits 000,
    001, 010. The width-two code overlaps the next digit's leading zero:
    00v, 001(v.tail), 01v, with v beginning in zero. -/
def pack (wide : Bool) (d : Digit) (v : List Bool) : List Bool :=
  if wide then
    match d with
    | .d0 => false::false::false::v
    | .d1 => false::false::true::v
    | .d2 => false::true::false::v
  else
    match d with
    | .d0 => false::false::v
    | .d1 => false::false::true::v.tail
    | .d2 => false::true::v

def code (wide : Bool) : List Digit → List Bool
  | [] => [false,false,false]
  | d::ds => pack wide d (code wide ds)

def inc : List Digit → List Digit
  | [] => [.d1]
  | .d0::ds => .d1::ds
  | .d1::ds => .d2::ds
  | .d2::ds => .d0::inc ds

theorem code_zero_head (wide : Bool) (ds : List Digit) :
    ∃ R, code wide ds = false::R := by
  cases ds with
  | nil => exact ⟨_,rfl⟩
  | cons d ds => cases wide <;> cases d <;> exact ⟨_,rfl⟩

theorem pack_zero (wide : Bool) (v : List Bool) :
    pack wide .d0 v = zeros (width wide) ++ v := by
  cases wide <;> rfl

structure Laws (p : PartialMachine) (wide : Bool) : Prop where
  zero : ∀ k R, Live p (src k (false::false::false::R)) (dst k (false::false::true::R))
  one : ∀ k R, Live p (src k (false::false::true::R)) (dst k (false::true::false::R))
  carry : ∀ k R z, Live p (src (k+width wide) (false::R)) z →
      Live p (src k (pack wide .d2 (false::R))) z

theorem increment (p : PartialMachine) (wide : Bool) (h : Laws p wide)
    (ds : List Digit) (k : Nat) :
    Live p (src k (code wide ds)) (dst k (code wide (inc ds))) := by
  induction ds generalizing k with
  | nil =>
    have he := h.zero k []
    apply live_target p he
    cases wide
    · refine ⟨rfl,stack_refl _,?_⟩
      change StackEq (zeros k ++ [false,false,true]) (zeros k ++ [false,false,true,false,false])
      rw [← show [false,false,true] ++ List.replicate 2 false = [false,false,true,false,false] by rfl, ← List.append_assoc]
      exact stack_pad (zeros k ++ [false,false,true]) 2
    · refine ⟨rfl,stack_refl _,?_⟩
      change StackEq (zeros k ++ [false,false,true]) (zeros k ++ [false,false,true,false,false,false])
      rw [← show [false,false,true] ++ List.replicate 3 false = [false,false,true,false,false,false] by rfl, ← List.append_assoc]
      exact stack_pad (zeros k ++ [false,false,true]) 3
  | cons d ds ih =>
    obtain ⟨R,hR⟩ := code_zero_head wide ds
    cases d with
    | d0 =>
      cases wide
      · simpa [code,inc,pack,hR] using h.zero k R
      · simpa [code,inc,pack] using h.zero k (code true ds)
    | d1 =>
      cases wide
      · simpa [code,inc,pack,hR] using h.one k R
      · simpa [code,inc,pack] using h.one k (code true ds)
    | d2 =>
      have hi := ih (k+width wide)
      have hi' : Live p (src (k+width wide) (false::R)) (dst (k+width wide) (code wide (inc ds))) := by
        simpa only [hR] using hi
      have hh := h.carry k R _ hi'
      rw [← hR] at hh
      simpa only [code,inc,dst,pack_zero,zeros_add,List.append_assoc] using hh

#print axioms increment
end BB6.TernaryCounter
