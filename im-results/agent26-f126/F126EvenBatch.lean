import F126GapDrain

namespace BB6.Agent26F126EvenBatch
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain

private theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b)=rep P a++rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [Nat.succ_add]; simp only [rep,ih,List.append_assoc]

private theorem grow (k : Nat) : one10++rep pair k = one4++rep pair (k+3) := by
  rw [show k+3=3+k by omega,rep_add]; rfl

def clock (k : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => 10*k+28+clock (k+3) q

theorem batch (k q : Nat) (L : List Bool) :
    run0 p (clock k q) (rightBlank (one4++rep pair k++rep zero4 q++L)) =
      some (rightBlank (one4++rep pair (k+3*q)++L)) := by
  induction q generalizing k with
  | zero => simp [clock,rep,run0]
  | succ q ih =>
    have h0 := even_gap k (rep zero4 q++L)
    rw [grow] at h0
    have h1 := ih (k+3)
    simp only [List.append_assoc] at h0 h1
    have h := join0 h0 h1
    simpa only [clock,rep,List.append_assoc,show k+3+3*q=k+3*(q+1) by omega] using h

private theorem shift (k q : Nat) : clock (k+3) q = clock k q + 30*q := by
  induction q generalizing k with
  | zero => simp [clock]
  | succ q ih =>
    rw [clock,clock,ih (k+3)]; omega

theorem clock_closed (k q : Nat) : clock k q = q*(10*k+28)+15*q*(q-1) := by
  induction q with
  | zero => simp [clock]
  | succ q ih =>
    rw [clock,shift,ih]
    cases q with
    | zero => simp
    | succ q =>
      simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul] at *
      omega

#print axioms batch
#print axioms clock_closed
end BB6.Agent26F126EvenBatch
