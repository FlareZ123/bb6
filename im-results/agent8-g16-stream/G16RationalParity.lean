import G16MassWords

namespace G16RationalParity
open G16BoundedPeriods

/-- Finite polynomial of shifted grouped masses, lowest phase first. -/
def wsum : List Nat → Int
  | [] => 0
  | u::us => (u:Int)-2+2*wsum us

theorem wsum_append (p q : List Nat) :
    wsum (p++q)=wsum p+(2:Int)^p.length*wsum q := by
  induction p with
  | nil => simp [wsum]
  | cons u us ih =>
    simp only [List.cons_append,wsum,ih,List.length_cons,Int.pow_succ,Int.mul_add]
    rw [Int.mul_comm ((2:Int)^us.length) 2, Int.mul_assoc]
    omega

/-- The signed rational weighted mass of p followed by w forever is A/H,
    H=2^|w|-1. No enormous infinite word appears in the representation. -/
def denom (w : List Nat) : Int := (2:Int)^w.length-1
def numerator (p w : List Nat) : Int := denom w*wsum p-(2:Int)^p.length*wsum w

theorem prefix_shift (u : Nat) (p w : List Nat) :
    numerator (u::p) w=denom w*((u:Int)-2)+2*numerator p w := by
  simp only [numerator,wsum,List.length_cons,Int.pow_succ,Int.mul_add,Int.mul_sub]
  rw [Int.mul_comm ((2:Int)^p.length) 2, ←Int.mul_assoc (denom w) 2, Int.mul_comm (denom w) 2, Int.mul_assoc]
  simp only [Int.mul_assoc]
  omega

/-- Rotating the period after consuming its head gives the same rational
    tail shift; there is no special transient at the wraparound. -/
theorem period_shift (u : Nat) (w : List Nat) :
    numerator [] (u::w)=denom (u::w)*((u:Int)-2)+2*numerator [] (w++[u]) := by
  simp only [numerator,denom,wsum,List.length_nil,Int.pow_zero,Int.one_mul,Int.mul_zero,
    List.length_cons,List.length_append,wsum_append,Int.pow_succ,Int.zero_sub]
  grind


/-- Actual doubled group step and rational weighted tail shift imply a
    simple autonomous binary numerator recurrence. -/
theorem rational_step (H A B x y : Int) (u : Nat) (e : Bool)
    (ha : A=H*((u:Int)-2)+2*B)
    (hx : 2*y=x+(u:Int)-2+5*(if e then 1 else 0)) :
    2*(-(H*y+B))=-(H*x+A)-(5*H)*(if e then 1 else 0) := by
  cases e <;> simp at * <;> grind


/-- The code denominator is odd, so the exact parity bit is the numerator's
    low bit, independent of the current incoming mass. -/
theorem low_bit (D N N' : Int) (e : Bool) (hd : D%2=1)
    (h : 2*N'=N-D*(if e then 1 else 0)) :
    N%2=(if e then 1 else 0) := by
  cases e <;> simp at * <;> omega

inductive CodePath (D : Int) : Int → List Bool → Int → Prop
  | nil (n : Int) : CodePath D n [] n
  | cons {n m k : Int} {e : Bool} {es : List Bool}
      (h : 2*m=n-D*(if e then 1 else 0))
      (ht : CodePath D m es k) : CodePath D n (e::es) k

theorem code_path {D n k : Int} {es : List Bool} (h : CodePath D n es k) :
    n=(2:Int)^es.length*k+D*(parityValue es : Int) := by
  induction h with
  | nil => simp [parityValue]
  | @cons n m k e es he ht ih =>
    have hh := congrArg (fun z : Int => 2*z) ih
    simp only [Int.mul_add,Int.mul_assoc] at hh
    cases e <;> simp [parityValue,List.length_cons,Int.pow_succ,Int.mul_add,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at * <;> omega

/-- A prefix of k odd phases contributes exactly a factor 2^k to N+D. -/
theorem odd_prefix_factor {D n m : Int} {k : Nat}
    (h : CodePath D n (List.replicate k true) m) :
    n+D=(2:Int)^k*(m+D) := by
  induction k generalizing n with
  | zero =>
    cases h
    simp
  | succ k ih =>
    rw [List.replicate_succ] at h
    cases h with
    | cons h ht =>
      have hh := ih ht
      simp at h
      rw [Int.pow_succ,Int.mul_comm ((2:Int)^k) 2,Int.mul_assoc,←hh]
      omega

/-- Exact first active index, expressed as a power of two times an odd
    integer; the factor has no assumptions about a preperiod or period. -/
theorem first_active_factor {D n m z : Int} {k : Nat}
    (hd : D%2=1) (h : CodePath D n (List.replicate k true) m)
    (he : 2*z=m) :
    ∃ t : Int, t%2=1 ∧ n+D=(2:Int)^k*t := by
  exact ⟨m+D,by omega,odd_prefix_factor h⟩

/-- No odd-prefix factor can end with an even phase if N=-D. -/
theorem permanent_silence (D n m z : Int) (k : Nat) (hd : D%2=1)
    (hz : n+D=0) (h : CodePath D n (List.replicate k true) m)
    (he : 2*z=m) : False := by
  obtain ⟨t,ht,heq⟩ := first_active_factor hd h he
  have hn : (2:Int)^k≠0 := by exact Int.pow_ne_zero (by decide)
  rw [hz] at heq
  have hzero : (2:Int)^k*t=0 := heq.symm
  rcases Int.mul_eq_zero.mp hzero with hp|hp
  · exact hn hp
  · omega

#print axioms wsum_append
#print axioms prefix_shift
#print axioms period_shift
#print axioms rational_step
#print axioms low_bit
#print axioms code_path
#print axioms odd_prefix_factor
#print axioms first_active_factor
#print axioms permanent_silence

end G16RationalParity
