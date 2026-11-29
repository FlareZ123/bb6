import F368Polynomial
namespace F368

-- Polynomial evaluation at z=1 (coefficient parity).
def polyParity (n : Nat) : Bool :=
  if n=0 then false else n.testBit 0 ^^ polyParity (n/2)
termination_by n

theorem polyParity_zero : polyParity 0 = false := by rw [polyParity]; rfl

theorem polyParity_div (n : Nat) :
    polyParity n = (n.testBit 0 ^^ polyParity (n/2)) := by
  rw [polyParity]
  split
  · next h => subst n; rw [polyParity_zero]; rfl
  · rfl

theorem polyParity_xor (a b : Nat) :
    polyParity (a ^^^ b) = (polyParity a ^^ polyParity b) := by
  by_cases h : a+b=0
  · have ha : a=0 := by omega
    have hb : b=0 := by omega
    simp [ha,hb,polyParity_zero]
  · have hlt : a/2 + b/2 < a+b := by omega
    rw [polyParity_div (a ^^^ b),Nat.testBit_xor,Nat.xor_div_two,polyParity_xor (a/2) (b/2),polyParity_div a,polyParity_div b]
    simp only [Bool.xor_assoc]
    rw [Bool.xor_left_comm (b.testBit 0) (polyParity (a/2))]
termination_by a+b

theorem polyParity_shift (n k : Nat) : polyParity (n <<< k) = polyParity n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.shiftLeft_add]
    rw [polyParity_div ((n <<< k) <<< 1)]
    have hb : ((n <<< k) <<< 1).testBit 0 = false := by simp
    rw [hb,Bool.false_xor]
    have h : ((n <<< k) <<< 1)/2 = n <<< k := by rw [Nat.shiftLeft_eq]; omega
    rw [h,ih]

theorem polyParity_bit (b : Bool) : polyParity b.toNat = b := by
  cases b <;> rw [polyParity_div] <;> rw [show (Bool.toNat _) / 2 = 0 by decide,polyParity_zero] <;> rfl

theorem polyParity_word (w : List Bool) :
    polyParity (polyWord w) = !(blockParity false w) := by
  induction w using snocInduction with
  | h0 => rw [show polyWord [] = true.toNat by rfl,polyParity_bit]; rfl
  | h w b ih =>
    rw [polyWord_append]
    have hb : polyValue 0 [b] = b.toNat := by simp [polyValue]
    rw [hb]
    change polyParity ((polyWord w <<< 1) ^^^ b.toNat) = _
    rw [polyParity_xor,polyParity_shift,ih,polyParity_bit]
    simp [blockParity,List.foldl_append]

theorem polyParity_mulX (n : Nat) : polyParity (mulX n) = false := by
  rw [mulX,polyParity_xor,polyParity_shift,Bool.xor_self]

theorem xor_cancel_right (a b : Nat) : a ^^^ b ^^^ b = a := by
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem xor_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem mulX_injective {a b : Nat} (h : mulX a = mulX b) : a=b := by
  have hz : mulX (a ^^^ b)=0 := by rw [mulX_xor,h,Nat.xor_self]
  have hfix : a ^^^ b = (a ^^^ b) <<< 1 := by
    have hh := congrArg (fun n => n ^^^ ((a ^^^ b) <<< 1)) hz
    simpa only [mulX,xor_cancel_right,Nat.zero_xor] using hh
  rw [Nat.shiftLeft_eq] at hfix
  have hab : a ^^^ b = 0 := by omega
  have hh := congrArg (fun n => n ^^^ b) hab
  simpa only [xor_cancel_right,Nat.zero_xor] using hh

-- Algebraic X^k (where X=1+z).
def mulXPow (k : Nat) (n : Nat) : Nat :=
  match k with
  | 0 => n
  | k+1 => mulX (mulXPow k n)

theorem mulXPow_shift (k n s : Nat) : mulXPow k (n <<< s) = mulXPow k n <<< s := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mulXPow,ih,mulX_shift]

theorem mulXPow_xor (k a b : Nat) : mulXPow k (a ^^^ b) = mulXPow k a ^^^ mulXPow k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mulXPow,ih,mulX_xor]

theorem mulXPow_add (k j n : Nat) : mulXPow (k+j) n = mulXPow k (mulXPow j n) := by
  induction k with
  | zero => simp [mulXPow]
  | succ k ih => rw [Nat.succ_add,mulXPow,ih,mulXPow]

theorem mulXPow_double (k n : Nat) : mulXPow (k+k) n = mulXPow k (mulXPow k n) := mulXPow_add k k n

-- Frobenius: X^(2^k)=1+z^(2^k), exactly the cheap binary fold.
theorem mulXPow_dyadic (k n : Nat) : mulXPow (2^k) n = n ^^^ (n <<< (2^k)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,show 2^k*2=2^k+2^k by omega,mulXPow_double,ih,ih]
    rw [Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add]
    have h : n ^^^ n <<< 2^k ^^^ (n <<< 2^k ^^^ n <<< (2^k+2^k)) = n ^^^ n <<< (2^k+2^k) := by
      rw [Nat.xor_assoc,← Nat.xor_assoc (n <<< 2^k),Nat.xor_self,Nat.zero_xor]
    exact h

-- Exact polynomial division by X=1+z, with remainder parity.
def divX (n : Nat) : Nat :=
  if n=0 then 0 else (n/2) ^^^ divX (n/2)
termination_by n

theorem divX_zero : divX 0 = 0 := by rw [divX]; rfl

theorem divX_div (n : Nat) : divX n = (n/2) ^^^ divX (n/2) := by
  rw [divX]
  split
  · next h => subst n; rw [divX_zero]; rfl
  · rfl

theorem divX_xor (a b : Nat) : divX (a ^^^ b) = divX a ^^^ divX b := by
  by_cases h : a+b=0
  · have ha : a=0 := by omega
    have hb : b=0 := by omega
    simp [ha,hb,divX_zero]
  · have hlt : a/2 + b/2 < a+b := by omega
    rw [divX_div (a ^^^ b),Nat.xor_div_two,divX_xor (a/2) (b/2),divX_div a,divX_div b]
    ac_rfl
termination_by a+b

theorem divX_shift (n : Nat) : divX (n <<< 1) = n ^^^ divX n := by
  rw [divX_div (n <<< 1)]
  have h : (n <<< 1)/2 = n := by rw [Nat.shiftLeft_eq]; omega
  rw [h]

theorem divX_mulX (n : Nat) : divX (mulX n) = n := by
  rw [mulX,divX_xor,divX_shift]
  rw [Nat.xor_comm n (divX n),xor_cancel_left]

theorem split_low_bit (n : Nat) : n = ((n/2) <<< 1) ^^^ (n.testBit 0).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => rw [Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_bool_toNat]; simp
  | succ i => rw [Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_bool_toNat,Nat.testBit_succ]; simp

theorem boolToNat_xor (a b : Bool) : (a ^^ b).toNat = a.toNat ^^^ b.toNat := by
  cases a <;> cases b <;> rfl

theorem mulX_divX (n : Nat) : mulX (divX n) = n ^^^ (polyParity n).toNat := by
  by_cases h : n=0
  · subst n; simp [divX_zero,mulX,polyParity_zero]
  · have hlt : n/2<n := by omega
    rw [divX_div n,mulX_xor,mulX_divX (n/2)]
    rw [mulX,polyParity_div n,boolToNat_xor]
    have h1 : n ^^^ ((n.testBit 0).toNat ^^^ (polyParity (n/2)).toNat) =
        ((n/2) <<< 1) ^^^ (polyParity (n/2)).toNat := by
      calc
        _ = (((n/2) <<< 1) ^^^ (n.testBit 0).toNat) ^^^ ((n.testBit 0).toNat ^^^ (polyParity (n/2)).toNat) := by
          rw [← split_low_bit n]
        _ = _ := by rw [Nat.xor_assoc,xor_cancel_left]
    rw [h1]
    have h2 : (n/2) ^^^ ((n/2) <<< 1) ^^^ (n/2) = ((n/2) <<< 1) := by
      rw [Nat.xor_comm (n/2) ((n/2) <<< 1),xor_cancel_right]
    rw [← Nat.xor_assoc, h2]
termination_by n

#print axioms polyParity_word
#print axioms mulX_injective
#print axioms mulXPow_dyadic
#print axioms divX_mulX
#print axioms mulX_divX
end F368
