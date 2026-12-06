import H013LateRoot

namespace H013Separator

/-- Integer represented by a doubler word in chronological order:
first=0, second=1. Non-doublers are ignored as digits, so use this
only on the doubler-only suffix. -/
def dBitValue : List ExtendedToken → Nat
  | [] => 0
  | .second::ts => 1+2*dBitValue ts
  | _::ts => 2*dBitValue ts

theorem aExceptionBits_length (s n : Nat) :
    (aExceptionBits s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [aExceptionBits,ih]

theorem dBitValue_aBits (s n : Nat) :
    dBitValue (aExceptionBits s n)=s%2^n := by
  induction n generalizing s with
  | zero => simp [aExceptionBits,dBitValue,Nat.mod_one]
  | succ n ih =>
    have H := Nat.mod_add_div (s%(2*2^n)) 2
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at H
    have H' : s%2^(n+1)=s%(2*2^n) := by rw [Nat.pow_succ,Nat.mul_comm 2]
    simp only [aExceptionBits]
    by_cases h : s%2=0
    · simp [h,dBitValue,ih,H']
      omega
    · have h' : s%2=1 := by omega
      simp [h,dBitValue,ih,H']
      omega

theorem dBitValue_append_one (ts : List ExtendedToken) (t : ExtendedToken) :
    dBitValue (ts++[t])=dBitValue ts+2^ts.length*dBitValue [t] := by
  induction ts with
  | nil => simp [dBitValue]
  | cons u ts ih =>
    cases u <;> simp [dBitValue,ih,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,
      Nat.add_assoc,Nat.mul_comm] <;> omega

/-- The extra root-closing doubler uses the complement of the high
part's least significant bit. The encoded total after closing is
exactly the pre-ripple total plus one unit at the tail radix. -/
theorem binary_root_close_conservation (s n : Nat) :
    let q := s/2^n
    let bits := aExceptionBits s n
    let t := if q%2=0 then ExtendedToken.second else .first
    2^(n+1)*((q+1)/2)+dBitValue (bits++[t])=s+2^n := by
  dsimp only
  rw [dBitValue_append_one,aExceptionBits_length,dBitValue_aBits,Nat.pow_succ]
  let q := s/2^n
  change (2^n*2)*((q+1)/2)+(s%2^n+2^n*dBitValue [if q%2=0 then .second else .first])=s+2^n
  have H := Nat.mod_add_div s (2^n)
  change s%2^n+2^n*q=s at H
  by_cases h : q%2=0
  · have Hq : 2*((q+1)/2)+1=q+1 := by omega
    have H' := congrArg (fun z : Nat => 2^n*z) Hq
    simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_one] at H'
    simp [h,dBitValue]
    omega
  · have Hq : 2*((q+1)/2)=q+1 := by omega
    have H' := congrArg (fun z : Nat => 2^n*z) Hq
    simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_one] at H'
    simp [h,dBitValue]
    omega

#print axioms binary_root_close_conservation
end H013Separator
