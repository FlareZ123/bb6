import PrimitiveClockSource
namespace BB6.Agent10.PrimitiveClock
open BB6Coverage

structure Eval where
  a : Nat
  b : Nat
  cost : Nat
  deriving DecidableEq, Repr

def Eval.addCost (e : Eval) (c : Nat) : Eval := {e with cost := c+e.cost}

-- Input b is the positive trailing counter minus one. Output b is physical.
def evalP : Nat → Nat → Nat → Eval
  | 0,n,0 => ⟨n+1,3,4*n+11⟩
  | 0,n,1 => ⟨n+1,1,4*n+7⟩
  | 0,n,b+2 => ⟨n+2,b+1,4*n+7⟩
  | k+1,n,0 => (evalP k (n+1) 2).addCost (4*n+10)
  | k+1,n,1 => (evalP k (n+1) 0).addCost (4*n+6)
  | k+1,n,b+2 => (evalP k (n+2) b).addCost (4*n+6)

theorem evalP_sound (k n b : Nat) :
    let e := evalP k n b
    ticks e.cost (P k n (b+1)) = some (C e.a e.b) := by
  induction k generalizing n b with
  | zero =>
    rcases b with _|_|b
    · exact P_zero_one n
    · exact P_zero_two n
    · exact P_zero_more n (b+1)
  | succ k ih =>
    rcases b with _|_|b
    · exact join (P_one k n) (ih (n+1) 2)
    · exact join (P_two k n) (ih (n+1) 0)
    · exact join (P_more k n (b+1)) (ih (n+2) b)

theorem evalP_positive (k n b : Nat) : 0 < (evalP k n b).b := by
  induction k generalizing n b with
  | zero => rcases b with _|_|b <;> simp [evalP] <;> omega
  | succ k ih => rcases b with _|_|b <;> simp [evalP,Eval.addCost,ih]

theorem evalP_upper (k n b : Nat) : (evalP k n b).cost ≤ 4*(k+1)*n+4*k*k+14*k+11 := by
  induction k generalizing n b with
  | zero => rcases b with _|_|b <;> simp [evalP] <;> omega
  | succ k ih =>
    rcases b with _|_|b
    · have h := ih (n+1) 2
      simp only [evalP,Eval.addCost]
      calc
        _ ≤ 4*n+10+(4*(k+1)*(n+1)+4*k*k+14*k+11) := by omega
        _ ≤ _ := by grind
    · have h := ih (n+1) 0
      simp only [evalP,Eval.addCost]
      calc
        _ ≤ 4*n+6+(4*(k+1)*(n+1)+4*k*k+14*k+11) := by omega
        _ ≤ _ := by grind
    · have h := ih (n+2) b
      simp only [evalP,Eval.addCost]
      calc
        _ ≤ 4*n+6+(4*(k+1)*(n+2)+4*k*k+14*k+11) := by omega
        _ ≤ _ := by grind

theorem evalP_high (k n b : Nat) :
    evalP k n (2*k+b+2) = ⟨n+2*k+2,b+1,4*(k+1)*n+4*k*k+10*k+7⟩ := by
  induction k generalizing n b with
  | zero => simp [evalP]
  | succ k ih =>
    rw [show 2*(k+1)+b+2=(2*k+b+2)+2 by omega,evalP,ih]
    simp only [Eval.addCost]
    congr 1 <;> grind

theorem evalP_three_even (m n : Nat) :
    evalP (2*m) n 2 = ⟨n+3*m+2,1,4*(2*m+1)*n+12*m*m+24*m+7⟩ := by
  induction m generalizing n with
  | zero => simp [evalP]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,evalP,evalP,ih]
    simp only [Eval.addCost]
    congr 1 <;> grind

theorem evalP_three_odd (m n : Nat) :
    evalP (2*m+1) n 2 = ⟨n+3*m+3,3,8*(m+1)*n+12*m*m+36*m+25⟩ := by
  induction m generalizing n with
  | zero => simp [evalP,Eval.addCost] <;> grind
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,evalP,evalP,ih]
    simp only [Eval.addCost]
    congr 1 <;> grind

def evalC (a b : Nat) : Eval := (evalP a 0 (b+2)).addCost (2*a+5)

theorem evalC_sound (a b : Nat) :
    ticks (evalC a b).cost (C a (b+3)) = some (C (evalC a b).a (evalC a b).b) := by
  exact join (C_to_P a b) (evalP_sound a 0 (b+2))

theorem evalC_upper (a b : Nat) : (evalC a b).cost ≤ 4*(a+2)*(a+2) := by
  have h := evalP_upper a 0 (b+2)
  simp only [evalC,Eval.addCost,Nat.mul_zero,Nat.zero_add] at *
  calc
    _ ≤ 2*a+5+(4*a*a+14*a+11) := by omega
    _ = _ := by grind

theorem C_high (a b : Nat) :
    ticks (4*a*a+12*a+12) (C a (2*a+b+3)) = some (C (2*a+2) (b+1)) := by
  have h := evalC_sound a (2*a+b)
  unfold evalC at h
  rw [evalP_high] at h
  simp only [Eval.addCost,Nat.mul_zero,Nat.zero_add] at h
  simpa only [show 2*a+5+(4*a*a+10*a+7)=4*a*a+12*a+12 by omega] using h

theorem C_three_even (m : Nat) :
    ticks (12*m*m+28*m+12) (C (2*m) 3) = some (C (3*m+2) 1) := by
  have h := evalC_sound (2*m) 0
  unfold evalC at h
  rw [evalP_three_even] at h
  simp only [Eval.addCost,Nat.mul_zero,Nat.zero_add] at h
  simpa only [show 2*(2*m)+5+(12*m*m+24*m+7)=12*m*m+28*m+12 by omega] using h

theorem C_three_odd (m : Nat) :
    ticks (12*m*m+40*m+32) (C (2*m+1) 3) = some (C (3*m+3) 3) := by
  have h := evalC_sound (2*m+1) 0
  unfold evalC at h
  rw [evalP_three_odd] at h
  simp only [Eval.addCost,Nat.mul_zero,Nat.zero_add] at h
  simpa only [show 2*(2*m+1)+5+(12*m*m+36*m+25)=12*m*m+40*m+32 by omega] using h

#print axioms evalC_sound
#print axioms evalC_upper
#print axioms C_high
#print axioms C_three_even
#print axioms C_three_odd
end BB6.Agent10.PrimitiveClock
