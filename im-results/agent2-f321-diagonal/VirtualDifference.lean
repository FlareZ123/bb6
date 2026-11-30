import Lean
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2VirtualDifference

inductive Letter where
  | high
  | far
deriving DecidableEq, Repr

def weight : List Letter → Nat
  | [] => 0
  | .high::w => weight w+1
  | .far::w => weight w+2

def code : List Letter → Int
  | [] => 0
  | .high::w => 2*code w
  | .far::w => 4*code w+3

def cost : List Letter → Int
  | [] => 0
  | .high::w => cost w+7
  | .far::w => cost w+42

/-- Exact sum/second-coordinate affine relations for virtual words.
    Positivity and phase are not needed for the difference argument. -/
inductive Run : List Letter → Int → Int → Int → Int → Prop
  | nil (N y) : Run [] N y N y
  | high {w N y z M v} (h : 2*z=y)
      (tail : Run w (N+7) z M v) : Run (.high::w) N y M v
  | far {w N y z M v} (h : 4*z=y+3*N+168)
      (tail : Run w (N+42) z M v) : Run (.far::w) N y M v

/-- Homogeneous evolution of the signed second-coordinate difference of
    two occurrences of the same word. Rank difference L is constant. -/
inductive DiffRun (L : Int) : List Letter → Int → Int → Prop
  | nil (a) : DiffRun L [] a a
  | high {w a b c} (h : 2*b=a)
      (tail : DiffRun L w b c) : DiffRun L (.high::w) a c
  | far {w a b c} (h : 4*b=a+3*L)
      (tail : DiffRun L w b c) : DiffRun L (.far::w) a c

theorem run_rank {w N y M v} (h : Run w N y M v) : M=N+cost w := by
  induction h with
  | nil => simp [cost]
  | high _ _ ih => simp only [cost]; omega
  | far _ _ ih => simp only [cost]; omega

theorem paired_diff {w : List Letter} {N y M z N' y' M' z' L : Int}
    (h1 : Run w N y N' y') (h2 : Run w M z M' z') (hL : M=N+L) :
    DiffRun L w (z-y) (z'-y') := by
  induction h1 generalizing M z M' z' with
  | nil =>
    cases h2
    exact DiffRun.nil _
  | high he ht ih =>
    cases h2 with
    | high he2 ht2 =>
      exact DiffRun.high (by omega) (ih ht2 (by omega))
  | far he ht ih =>
    cases h2 with
    | far he2 ht2 =>
      exact DiffRun.far (by omega) (ih ht2 (by omega))

theorem diff_formula {L w a b} (h : DiffRun L w a b) :
    (2:Int)^weight w*b=a+code w*L := by
  induction h with
  | nil => simp [weight,code]
  | @high w a b c he ht ih =>
    simp only [weight,code,Int.pow_succ]
    calc
      _ = 2*((2:Int)^weight w*c) := by ac_rfl
      _ = _ := by
        rw [ih]
        simp only [Int.mul_add,Int.mul_assoc]
        omega
  | @far w a b c he ht ih =>
    simp only [weight,code,Int.pow_succ]
    calc
      _ = 4*((2:Int)^weight w*c) := by
        rw [show (4:Int)=2*2 by decide]
        ac_rfl
      _ = _ := by
        rw [ih]
        simp only [Int.mul_add,Int.add_mul,Int.mul_assoc]
        omega

/-- A common suffix with at least v weighted bits forces its starting
    difference to share the full dyadic divisor of the rank difference. -/
theorem diff_start_dvd {L w a b v} (h : DiffRun L w a b)
    (hv : v≤weight w) (hL : (2:Int)^v∣L) : (2:Int)^v∣a := by
  obtain ⟨q,hq⟩ := hL
  refine ⟨(2:Int)^(weight w-v)*b-code w*q,?_⟩
  have hw : weight w=v+(weight w-v) := by omega
  have hf := diff_formula h
  calc
    a = (2:Int)^weight w*b-code w*L := by omega
    _ = _ := by
      have hp : (2:Int)^weight w=(2:Int)^v*(2:Int)^(weight w-v) := by
        calc
          _ = (2:Int)^(v+(weight w-v)) := congrArg (fun k : Nat => (2:Int)^k) hw
          _ = _ := Int.pow_add ..
      rw [hp,hq]
      simp only [Int.mul_sub,Int.mul_assoc]
      rw [show code w*((2:Int)^v*q)=(2:Int)^v*(code w*q) by ac_rfl]

inductive DStep (q : Int) : Letter → Int → Int → Prop
  | high {a b} (h : 2*b=a) : DStep q .high a b
  | far {a b} (h : 4*b=a+3*q) : DStep q .far a b

/-- For odd normalized rank difference the homogeneous transition
    uniquely determines both the next state and the common letter. -/
theorem odd_step_unique {q a b c l l'} (hq : q%2=1)
    (h : DStep q l a b) (h' : DStep q l' a c) :
    l=l' ∧ b=c := by
  cases h <;> cases h' <;> simp_all <;> omega

theorem step_box {q a b l} (hq : 0≤q) (ha : 0≤a) (hb : a≤q)
    (h : DStep q l a b) : 0≤b ∧ b≤q := by
  cases h <;> omega

/-- The nonnegative interval is attractive under homogeneous differences.
    Both signed excesses contract at least by a factor two per letter. -/
theorem step_excess {q a b l E} (hq : 0≤q) (hE : 0≤E)
    (ha : -E≤a) (hb : a≤q+E) (h : DStep q l a b) :
    -E≤2*b ∧ 2*b≤2*q+E := by
  cases h <;> omega

#print axioms run_rank
#print axioms paired_diff
#print axioms diff_formula
#print axioms diff_start_dvd
#print axioms odd_step_unique
#print axioms step_box
#print axioms step_excess
end BB6.Agent2VirtualDifference
