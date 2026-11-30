import OddAffine

namespace Agent22.G16
open Agent27.G16

def oddError (d b x : Nat) : Int :=
  ((d : Int) - 1) * (x : Int) - (b : Int)

theorem error_step_algebra (d b x y : Int) (h : d*y=x+b) :
    d*((d-1)*y-b) = (d-1)*x-b := by
  calc
    d*((d-1)*y-b) = (d-1)*(d*y)-d*b := by
      rw [Int.mul_sub, Int.mul_left_comm d (d-1)]
    _ = (d-1)*x-b := by
      rw [h, Int.mul_add, Int.sub_mul _ _ b]
      simp
      omega

theorem odd_error_step_certificate (x : Nat) (w : List Signal)
    (hx : 2 ≤ x) (h : CarryFree (runOrd x w).2) :
    ((oddSummary w).1 : Int) *
      oddError (oddSummary w).1 (oddSummary w).2 (runOrd x w).1 =
      oddError (oddSummary w).1 (oddSummary w).2 x := by
  apply error_step_algebra
  simpa using congrArg Int.ofNat (odd_forward_certificate x w hx h)

theorem error_dvd_iff (d b x : Nat) :
    (d ∣ x+b) ↔ ((d : Int) ∣ oddError d b x) := by
  constructor
  · rintro ⟨k,hk⟩
    have hi : (x : Int)+(b : Int) = (d : Int)*(k : Int) := by
      simpa using congrArg Int.ofNat hk
    refine ⟨(x : Int)-(k : Int), ?_⟩
    unfold oddError
    rw [Int.sub_mul, Int.mul_sub]
    simp
    omega
  · rintro ⟨k,hk⟩
    have hi : (d : Int)*((x : Int)-k) = (x : Int)+(b : Int) := by
      unfold oddError at hk
      rw [Int.sub_mul] at hk
      rw [Int.mul_sub]
      simp at hk
      omega
    refine ⟨((x : Int)-k).natAbs, ?_⟩
    have ha := congrArg Int.natAbs hi
    simpa [Int.natAbs_mul, Int.natAbs_add_of_nonneg (show 0 ≤ (x : Int) by omega) (show 0 ≤ (b : Int) by omega)] using ha.symm

theorem odd_error_divisibility_certificate (x : Nat) (w : List Signal)
    (hx : 2 ≤ x) :
    CarryFree (runOrd x w).2 ↔
      ((oddSummary w).1 : Int) ∣ oddError (oddSummary w).1 (oddSummary w).2 x := by
  exact (odd_divisibility_certificate x w hx).trans (error_dvd_iff _ _ _)

theorem free_append (u v : List Signal) :
    CarryFree (u++v) ↔ CarryFree u ∧ CarryFree v := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append.mpr (Or.inl he)),
      fun e he => h e (List.mem_append.mpr (Or.inr he))⟩
  · rintro ⟨hu,hv⟩ e he
    exact (List.mem_append.mp he).elim (hu e) (hv e)

theorem silent_repeat_certificate (x : Nat) (w : List Signal) (n : Nat)
    (hx : 2 ≤ x) :
    CarryFree (runOrd x (repeatWord w n)).2 ↔
      (((oddSummary w).1 : Int)^n) ∣ oddError (oddSummary w).1 (oddSummary w).2 x := by
  induction n generalizing x with
  | zero => simp [repeatWord, runOrd, CarryFree]
  | succ n ih =>
    let d : Int := (oddSummary w).1
    let b : Nat := (oddSummary w).2
    let y := (runOrd x w).1
    have hy : 2 ≤ y := runOrd_ge_two x w hx
    have hd : d ≠ 0 := by
      have h := oddSummary_pos w
      dsimp [d]
      omega
    rw [repeatWord, runOrd_append, free_append]
    change CarryFree (runOrd x w).2 ∧ CarryFree (runOrd y (repeatWord w n)).2 ↔
      d^(n+1) ∣ oddError (oddSummary w).1 b x
    constructor
    · rintro ⟨hf,ht⟩
      obtain ⟨k,hk⟩ := (ih y hy).mp ht
      have hs := odd_error_step_certificate x w hx hf
      change d * oddError (oddSummary w).1 b y = oddError (oddSummary w).1 b x at hs
      change oddError (oddSummary w).1 b y = d^n*k at hk
      refine ⟨k, ?_⟩
      rw [← hs, hk, Int.pow_succ', Int.mul_assoc]
    · rintro ⟨k,hk⟩
      have he : oddError (oddSummary w).1 b x = d*(d^n*k) := by
        simpa only [Int.pow_succ', Int.mul_assoc] using hk
      have hf := (odd_error_divisibility_certificate x w hx).mpr ⟨d^n*k,he⟩
      have hs := odd_error_step_certificate x w hx hf
      change d * oddError (oddSummary w).1 b y = oddError (oddSummary w).1 b x at hs
      have hc : oddError (oddSummary w).1 b y = d^n*k :=
        Int.eq_of_mul_eq_mul_left hd (hs.trans he)
      exact ⟨hf,(ih y hy).mpr ⟨k,hc⟩⟩

end Agent22.G16

#print axioms Agent22.G16.odd_error_step_certificate
#print axioms Agent22.G16.odd_error_divisibility_certificate
#print axioms Agent22.G16.silent_repeat_certificate
