import OddStreakSource
import SignedOddBudget

namespace CascadeFastReturn
open CascadeBitSweep
open Agent7EvenParentFatal
open BB6.Agent10.SignedDyadic

private theorem cast_scaled (m t k x y : Nat)
    (h : 2^(m+t+2)*y = 3^(t+1)*(x+(2^(m+1)-1)*(2^(k+4)+(2*k+5)))) :
    (2:Int)^(m+t+2)*(y:Int) =
      (3:Int)^(t+1)*((x:Int)+((2:Int)^(m+1)-1)*((2:Int)^(k+4)+(2*(k:Int)+5))) := by
  have hp : 1≤2^(m+1) := Nat.one_le_pow _ 2 (by decide)
  have hc := congrArg Int.ofNat h
  simpa [Int.natCast_mul,Int.natCast_add,Int.natCast_pow,Int.natCast_sub hp] using hc

/-- The original exact Nat chain is also a signed affine chain. The
integer residue can have either sign and the precision budget is identical. -/
theorem odd_budget_chain_signed {a v x0 x H W : Nat}
    (hc : OddBudgetChain a v x0 x H W) :
    OddChain a v (x0:Int) (x:Int) H W := by
  induction hc with
  | nil x => exact OddChain.nil _
  | @snoc x0 x y H W k m t prev hk hv heq ih =>
    exact OddChain.snoc ih hk hv (cast_scaled m t k x y heq)

/-- This theorem does not require the starting state to be the first odd
exit after an even parent. In particular it permits a resonance restart. -/
theorem source_odd_streak_signed_chain {start endH H W a L : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a≤firstFailIndex start+4) (hL : firstFailIndex endH≤L) :
    OddChain a (2*L+5) (2*(start:Int)+5) (2*(endH:Int)+5) H W := by
  simpa [Int.natCast_add,Int.natCast_mul] using
    odd_budget_chain_signed (source_odd_streak_budget_chain (a:=a) (L:=L) hs ha hL)

theorem signed_source_direct_budget {start endH H W a : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a≤firstFailIndex start+4)
    (C b : Int) (U : Nat)
    (h0 : 2*(start:Int)+5=(2:Int)^a*C+b)
    (hC3 : 3∣C) (hb3 : 3∣b) (hbU : b.natAbs≤U)
    (hvU : 6*(2*firstFailIndex endH+5)≤U)
    (haL : a≤firstFailIndex endH+3) (hf : fatalAt endH) :
    2^a≤W*((U+(2*firstFailIndex endH+5))*(2*firstFailIndex endH+6)) := by
  let L := firstFailIndex endH
  have chain := source_odd_streak_signed_chain (a:=a) (L:=L) hs ha (Nat.le_refl _)
  have hp3 : 2^(L+3)=8*2^L := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hfEq : (2*endH+5)+2*L+3=2^(L+3) := by
    change endH+L+4=4*2^L at hf
    rw [hp3]
    omega
  have hc := congrArg Int.ofNat hfEq
  simp [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at hc
  have hfat : 2*(endH:Int)+5=(2:Int)^(L+3)-(2*(L:Int)+3) := by omega
  exact budget_no_direct chain C b U h0 hC3 hb3 hbU hvU haL hfat

theorem signed_source_even_budget {start endH H W a z v r : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a≤firstFailIndex start+4)
    (C b : Int) (U : Nat)
    (h0 : 2*(start:Int)+5=(2:Int)^a*C+b)
    (hC3 : 3∣C) (hb3 : 3∣b) (hbU : b.natAbs≤U)
    (hvU : 6*(2*firstFailIndex endH+5)≤U)
    (haL : a≤firstFailIndex endH+4)
    (htail : SameLevelPath (firstFailIndex endH) endH z r)
    (hz : bitOutcome z=some v) (hv : firstFailIndex v=firstFailIndex endH+1)
    (hf : fatalAt v) :
    2^a≤W*((U+(2*firstFailIndex endH+5))*(2*firstFailIndex endH+6)) := by
  let L := firstFailIndex endH
  have chain := source_odd_streak_signed_chain (a:=a) (L:=L) hs ha (Nat.le_refl _)
  have hd := adjacent_fatal_after_same_level_path L endH z v r htail hz hv hf
  have hbound := (firstFailIndex_spec endH).2
  change endH+L+5<8*2^L at hbound
  have hdEq : endH+2^r*(4*L+10)=8*2^L+L := by
    dsimp [deficitAt] at hd
    omega
  have hp4 : 2^(L+4)=16*2^L := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hscale : 2^(r+2)*(2*L+5)=2*(2^r*(4*L+10)) := by
    rw [Nat.pow_add,show (2:Nat)^2=4 by decide,show 4*L+10=2*(2*L+5) by omega]
    rw [show (4:Nat)=2*2 by decide]
    ac_rfl
  have hfEq : (2*endH+5)+2^(r+2)*(2*L+5)=2^(L+4)+(2*L+5) := by
    rw [hscale,hp4]
    omega
  have hfat : 2*(endH:Int)+5+(2:Int)^(r+2)*(2*(L:Int)+5)=
      (2:Int)^(L+4)+(2*(L:Int)+5) := by
    simpa [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] using congrArg Int.ofNat hfEq
  exact budget_no_even chain C b U h0 hC3 hb3 hbU hvU haL hfat

#print axioms odd_budget_chain_signed
#print axioms source_odd_streak_signed_chain
#print axioms signed_source_direct_budget
#print axioms signed_source_even_budget
end CascadeFastReturn
