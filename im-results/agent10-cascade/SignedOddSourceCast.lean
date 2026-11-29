import OddStreakBudget
import SignedOddBudget

namespace BB6.Agent10.SignedDyadic

/-- Convert the natural-coordinate source-chain grammar to signed arithmetic
    without changing its path weights. -/
theorem ofNatChain {a v x0 x H W : Nat}
    (hc : Agent7EvenParentFatal.OddBudgetChain a v x0 x H W) :
    OddChain a v (x0:Int) (x:Int) H W := by
  induction hc with
  | nil => exact OddChain.nil _
  | @snoc x y H W k m t prev hk hv heq ih =>
    apply OddChain.snoc ih hk hv
    have hp : 1≤2^(m+1) := Nat.one_le_pow _ _ (by decide)
    have hcast := congrArg Int.ofNat heq
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, Int.natCast_sub hp, Int.ofNat_eq_natCast] at hcast
    exact hcast

theorem natChain_direct {a L x0 x H W U : Nat} {C b : Int}
    (hc : Agent7EvenParentFatal.OddBudgetChain a (2*L+5) x0 x H W)
    (h0 : (x0:Int)=2^a*C+b) (hC : 3∣C) (hb : 3∣b)
    (hbU : b.natAbs≤U) (hvU : 6*(2*L+5)≤U) (ha : a≤L+3)
    (hf : x+2*L+3=2^(L+3)) : 2^a≤W*((U+(2*L+5))*(2*L+6)) := by
  apply budget_no_direct (ofNatChain hc) C b U h0 hC hb hbU hvU ha
  have h := congrArg Int.ofNat hf
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at h
  change (x:Int)+2*(L:Int)+3=(2:Int)^(L+3) at h
  omega

theorem natChain_even {a L w x0 x H W U : Nat} {C b : Int}
    (hc : Agent7EvenParentFatal.OddBudgetChain a (2*L+5) x0 x H W)
    (h0 : (x0:Int)=2^a*C+b) (hC : 3∣C) (hb : 3∣b)
    (hbU : b.natAbs≤U) (hvU : 6*(2*L+5)≤U) (ha : a≤L+4)
    (hf : x+2^w*(2*L+5)=2^(L+4)+(2*L+5)) : 2^a≤W*((U+(2*L+5))*(2*L+6)) := by
  apply budget_no_even (ofNatChain hc) C b U h0 hC hb hbU hvU ha
  have h := congrArg Int.ofNat hf
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at h
  exact h

#print axioms ofNatChain
#print axioms natChain_direct
#print axioms natChain_even
end BB6.Agent10.SignedDyadic
