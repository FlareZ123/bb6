import F067Phase2Cost

namespace BB6.Agent3F067Phase2Cost
open F067Cost
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def iterSummary : Nat → Summary → Summary
  | 0,a => a
  | n+1,a => cycleSummary (iterSummary n a)

theorem iterSummary_next (n : Nat) (a : Summary) :
    iterSummary n (cycleSummary a) = iterSummary (n+1) a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterSummary, ih]

theorem foldSummary_snd (n m k : Nat) (a : Summary) :
    (foldSummary n m k a).2 = iterSummary n a := by
  induction n generalizing k a with
  | zero => rfl
  | succ n ih =>
    simp only [foldSummary, ih, iterSummary_next]

-- Four integral identities diagonalizing the affine summary map.
theorem iter_d (n : Nat) (a : Summary) :
    15*(iterSummary n a).d+56 = 16^n*(15*a.d+56) := by
  induction n with
  | zero => simp [iterSummary]
  | succ n ih =>
    change 15*(56+16*(iterSummary n a).d)+56 = 16^(n+1)*(15*a.d+56)
    rw [Nat.pow_succ, Nat.mul_comm (16^n) 16, Nat.mul_assoc, ← ih]
    omega

theorem iter_g (n : Nat) (a : Summary) :
    18*(iterSummary n a).g + 4^n*(87*a.d) + 1556 =
      4^n*(18*a.g+1556) + 87*(iterSummary n a).d := by
  induction n with
  | zero => simp [iterSummary]; omega
  | succ n ih =>
    change 18*(530+4*(iterSummary n a).g+58*(iterSummary n a).d) +
      4^(n+1)*(87*a.d)+1556 =
      4^(n+1)*(18*a.g+1556)+87*(56+16*(iterSummary n a).d)
    rw [Nat.pow_succ, Nat.mul_comm (4^n) 4, Nat.mul_assoc, Nat.mul_assoc]
    omega

theorem iter_e (n : Nat) (a : Summary) :
    9*(iterSummary n a).e + 4^n*(3*a.d+26) =
      4^n*(9*a.e)+3*(iterSummary n a).d+26 := by
  induction n with
  | zero => simp [iterSummary]; omega
  | succ n ih =>
    change 9*(10+4*(iterSummary n a).d+4*(iterSummary n a).e) +
      4^(n+1)*(3*a.d+26) =
      4^(n+1)*(9*a.e)+3*(56+16*(iterSummary n a).d)+26
    rw [Nat.pow_succ, Nat.mul_comm (4^n) 4, Nat.mul_assoc, Nat.mul_assoc]
    omega

theorem iter_h (n : Nat) (a : Summary) :
    3*(iterSummary n a).h+a.g+5*(iterSummary n a).d+14*a.e =
      3*a.h+(iterSummary n a).g+5*a.d+14*(iterSummary n a).e+93*n := by
  induction n with
  | zero => simp [iterSummary]
  | succ n ih =>
    change 3*(161+(iterSummary n a).g+(iterSummary n a).h+13*(iterSummary n a).d+14*(iterSummary n a).e)+a.g+5*(56+16*(iterSummary n a).d)+14*a.e =
      3*a.h+(530+4*(iterSummary n a).g+58*(iterSummary n a).d)+5*a.d+14*(10+4*(iterSummary n a).d+4*(iterSummary n a).e)+93*(n+1)
    omega

def closedD (n : Nat) (a : Summary) : Nat := (16^n*(15*a.d+56)-56)/15

def closedG (n : Nat) (a : Summary) : Nat :=
  (4^n*(18*a.g+1556)+87*closedD n a-(4^n*(87*a.d)+1556))/18

def closedE (n : Nat) (a : Summary) : Nat :=
  (4^n*(9*a.e)+3*closedD n a+26-4^n*(3*a.d+26))/9

def closedH (n : Nat) (a : Summary) : Nat :=
  (3*a.h+closedG n a+5*a.d+14*closedE n a+93*n-(a.g+5*closedD n a+14*a.e))/3

def closedSummary (n : Nat) (a : Summary) : Summary :=
  ⟨closedG n a,closedH n a,closedD n a,closedE n a⟩

theorem closedD_correct (n : Nat) (a : Summary) : closedD n a = (iterSummary n a).d := by
  have h := iter_d n a
  unfold closedD
  omega

theorem closedG_correct (n : Nat) (a : Summary) : closedG n a = (iterSummary n a).g := by
  have h := iter_g n a
  unfold closedG
  rw [closedD_correct]
  omega

theorem closedE_correct (n : Nat) (a : Summary) : closedE n a = (iterSummary n a).e := by
  have h := iter_e n a
  unfold closedE
  rw [closedD_correct]
  omega

theorem closedH_correct (n : Nat) (a : Summary) : closedH n a = (iterSummary n a).h := by
  have h := iter_h n a
  unfold closedH
  rw [closedG_correct,closedE_correct,closedD_correct]
  omega

theorem closedSummary_correct (n : Nat) (a : Summary) : closedSummary n a = iterSummary n a := by
  unfold closedSummary
  rw [closedG_correct,closedH_correct,closedD_correct,closedE_correct]

def baseWeight (n m k : Nat) : Nat := n*(160*m+28*k+1283154)+94*n*(n-1)

theorem baseWeight_succ (n m k : Nat) :
    baseWeight (n+1) m k = 160*(m+n)+28*k+1283154+baseWeight n m (k+1) := by
  cases n with
  | zero => simp [baseWeight]
  | succ n =>
    simp only [baseWeight, Nat.succ_sub_one, Nat.mul_add, Nat.add_mul]
    omega

theorem foldSummary_telescope (n m k : Nat) (a : Summary) :
    9*(foldSummary n m k a).1+39*a.g+104*(iterSummary n a).d+14846*n =
    39*(iterSummary n a).g+104*a.d+9*baseWeight n m k := by
  induction n generalizing k a with
  | zero => simp [foldSummary,iterSummary,baseWeight]
  | succ n ih =>
    have ht := cycle_telescope a
    have hi := ih (k+1) (cycleSummary a)
    rw [iterSummary_next] at hi
    simp only [foldSummary,baseWeight_succ,cycleWeight]
    omega

def closedWeight (n m k : Nat) (a : Summary) : Nat :=
  (39*closedG n a+104*a.d+9*baseWeight n m k-(39*a.g+104*closedD n a+14846*n))/9

theorem closedWeight_correct (n m k : Nat) (a : Summary) :
    closedWeight n m k a = (foldSummary n m k a).1 := by
  have h := foldSummary_telescope n m k a
  unfold closedWeight
  rw [closedG_correct,closedD_correct]
  omega

theorem closedFold_correct (n m k : Nat) (a : Summary) :
    (closedWeight n m k a, closedSummary n a) = foldSummary n m k a := by
  rw [closedWeight_correct,closedSummary_correct,← foldSummary_snd n m k a]

#print axioms closedSummary_correct
#print axioms closedWeight_correct
#print axioms closedFold_correct
end BB6.Agent3F067Phase2Cost
