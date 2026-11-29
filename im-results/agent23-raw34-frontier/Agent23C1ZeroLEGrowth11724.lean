import SweepPumping
import Raw34Plan

open BB6Coverage
open BB6.Agent50Raw34Plan
open BB6Coverage.Agent31Pump

namespace BB6.Agent23C1ZeroLEGrowth11724

/-
  The C1=0LE residual numbered 11724 has the partial table

    1RB 0LF  1RC  ---  0RD 0LE
    1RC 1RD  1LE 0LA  1RF 1RB.

  Its blank run reaches A(0,8) after 162 steps.  The A/B
  recurrences below give A(0,k) -> A(0,4*k), so the residual
  never halts.  The recurrence is proved using only exact run0
  equations and the generic one-symbol sweep lemmas.
-/

def p : PartialMachine := table [21, 7, 22, 0, 11, 6, 16, 23, 18, 2, 25, 21]

def ones (n : Nat) : List Bool := rep [true] n

def A (n k : Nat) : Z0 :=
  ⟨0, ones (4*n+4), [false, false] ++ ones k⟩

def B (m k : Nat) : Z0 :=
  ⟨0, ones (m+1), [false, true, false] ++ ones k⟩

def dStart (n k : Nat) : Z0 :=
  ⟨3, [true, false] ++ ones (4*n+4), ones k⟩

def dStop (n k : Nat) : Z0 :=
  ⟨3, [false] ++ ones (k+1) ++ [false] ++ ones (4*n+4), []⟩

def sStart (n k : Nat) : Z0 :=
  ⟨0, ones k ++ [false] ++ ones (4*n+4), [false, true, false, true]⟩

def sEnd (n k : Nat) : Z0 :=
  ⟨0, [true, false] ++ ones (4*n+4),
    [false, true, false, true] ++ ones (k-1)⟩

theorem setup (n k : Nat) :
    run0 p 6 (A n k) = some (dStart n k) := by
  rfl

theorem dOne (L R : List Bool) :
    run0 p 1 ⟨3, [true] ++ L, [true] ++ R⟩ =
      some ⟨3, [true, true] ++ L, R⟩ := by
  rfl

theorem dLast (n k : Nat) :
    run0 p 1 ⟨3, [true] ++ ones k ++ [false] ++ ones (4*n+4), []⟩ =
      some (dStop n k) := by
  rfl

theorem dSweep (n k : Nat) :
    run0 p (k+1) (dStart n k) = some (dStop n k) := by
  have hs :=
    sweepR p 3 [true] [] [true] [true] 1
      (by intro L R; exact dOne L R)
      k ([false] ++ ones (4*n+4)) []
  have hl := dLast n k
  have hl' : run0 p 1
      ⟨3, [true] ++ rep [true] k ++ ([false] ++ ones (4*n+4)), []⟩ =
      some (dStop n k) := by
    simpa [dStop, ones, rep] using hl
  have h := join0 hs hl'
  simpa [dStart, dStop, ones, rep, Nat.add_assoc] using h

theorem dFinish (n k : Nat) (hk : 3 ≤ k) :
    run0 p 22 (dStop n k) = some (sStart n k) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k => rfl

theorem aOne (L R : List Bool) :
    run0 p 9 ⟨0, [true, true] ++ L, [false, true, false, true] ++ R⟩ =
      some ⟨0, [true] ++ L, [false, true, false, true, true] ++ R⟩ := by
  rfl

theorem aSweep (n k : Nat) (hk : 3 ≤ k) :
    run0 p (9*(k-1)) (sStart n k) = some (sEnd n k) := by
  have hs :=
    sweepL p 0 [true] [false, true, false, true] [true] [true] 9
      (by intro L R; exact aOne L R)
      (k-1) ([false] ++ ones (4*n+4)) []
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        simpa [sStart, sEnd, ones, rep] using hs

theorem aFinish (n k : Nat) (hk : 3 ≤ k) :
    run0 p 8 (sEnd n k) = some (A (n+1) (k-1)) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k => rfl

theorem aStep (n k : Nat) (hk : 3 ≤ k) :
    run0 p (10*k+28) (A n k) = some (A (n+1) (k-1)) := by
  have h1 := setup n k
  have h2 := dSweep n k
  have h3 := dFinish n k hk
  have h4 := aSweep n k hk
  have h5 := aFinish n k hk
  have h := join0 h1 (join0 h2 (join0 h3 (join0 h4 h5)))
  have hc : 6 + (k+1+(22+(9*(k-1)+8))) = 10*k+28 := by omega
  rw [← hc]
  simpa [Nat.add_assoc] using h

theorem aFinal (n : Nat) :
    run0 p 27 (A n 2) = some (B (4*n+8) 1) := by
  rfl

theorem bStep (m k : Nat) (hk : 1 ≤ k) :
    run0 p 9 (B (m+1) k) = some (B m (k+1)) := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem bReset (k : Nat) (hk : 1 ≤ k) :
    run0 p 8 (B 0 k) = some (A 0 (k-1)) := by
  cases k with
  | zero => omega
  | succ k => rfl

def aCost : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | Nat.succ (Nat.succ (Nat.succ k)) =>
      (10*(k+3)+28) + aCost (k+2)

theorem aCost_eq (k : Nat) (hk : 3 ≤ k) :
    aCost k = (10*k+28) + aCost (k-1) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k => simp [aCost]

theorem aReduce (n k : Nat) (hk : 2 ≤ k) :
    run0 p (aCost k) (A n k) = some (A (n+(k-2)) 2) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        have hk3 : 3 ≤ k+3 := by omega
        have hs := aStep n (k+3) hk3
        have hr := ih (n+1) (by omega)
        have hc := aCost_eq (k+3) hk3
        have h := join0 hs hr
        rw [hc]
        have ht : n+1+k = n+(k+1) := by omega
        simpa [ht] using h

theorem bReduce (m k : Nat) (hk : 1 ≤ k) :
    run0 p (9*m) (B m k) = some (B 0 (k+m)) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    have hs := bStep m k hk
    have hr := ih (k+1) (by omega)
    have h := join0 hs hr
    have ht : 9 + 9*m = 9*(m+1) := by omega
    have ht' : k+1+m = k+(m+1) := by omega
    simpa [ht, ht', Nat.add_assoc] using h

def cycleCost (k : Nat) : Nat := aCost k + 27 + 36*k + 8

theorem cycle (k : Nat) (hk : 2 ≤ k) :
    run0 p (cycleCost k) (A 0 k) = some (A 0 (4*k)) := by
  have h1 := aReduce 0 k hk
  have h2 := aFinal (k-2)
  have hA : 4*(k-2)+8 = 4*k := by omega
  have h2' : run0 p 27 (A (0+(k-2)) 2) = some (B (4*k) 1) := by
    simpa [hA] using h2
  have h3 := bReduce (4*k) 1 (by omega)
  have h4 := bReset (4*k+1) (by omega)
  have hB : 1+4*k = 4*k+1 := by omega
  have h4' : run0 p 8 (B 0 (1+4*k)) = some (A 0 (4*k)) := by
    simpa [hB] using h4
  have h := join0 h1 (join0 h2' (join0 h3 h4'))
  have hcost : aCost k + 27 + 9*(4*k) + 8 = cycleCost k := by
    simp [cycleCost]
    omega
  rw [← hcost]
  simpa [hA, hB, Nat.mul_assoc, Nat.add_assoc] using h

def family (n : Nat) : Z0 := A 0 (8*4^n)

def cost (n : Nat) : Nat := cycleCost (8*4^n)

theorem first :
    run0 p 162 ⟨0, [], []⟩ = some (family 0) := by
  decide +kernel

theorem positive (n : Nat) : 0 < cost n := by
  simp [cost, cycleCost]

theorem growth (n : Nat) :
    run0 p (cost n) (family n) = some (family (n+1)) := by
  have hp : 0 < 4^n := Nat.pow_pos (by decide)
  have hk : 2 ≤ 8*4^n := by omega
  have h := cycle (8*4^n) hk
  simpa [family, cost, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] using h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 162 cost first positive growth m hm

end BB6.Agent23C1ZeroLEGrowth11724
