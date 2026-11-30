import G16ClockBound
import CostRecurrence

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16ChampionCutoff
open G16ClockBound G16OrbitBridge G16CountedFamily BB6ChampionArithmetic

private theorem self_le_pow4 (b : Nat) : b≤4^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Nat.pow_succ]
    have h : 0<4^b := Nat.pow_pos (by decide)
    omega

private theorem two_self_le_pow4 (b : Nat) (hb : 1≤b) : 2*b≤4^b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nat.pow_succ]
    cases b with
    | zero => decide
    | succ b =>
      have h := ih (by omega)
      omega

theorem increment_lower (m n a b : Nat) (hb : 1≤b) :
    4^b≤proposedIncrementCost m n a b := by
  unfold proposedIncrementCost
  have h := two_self_le_pow4 b hb
  omega

theorem second_increment_le (n m a b : Nat) :
    proposedIncrementCost (nextMarker m%3) (n+1) (nextExponent m a b) (nextRight b) ≤
      (sectionResult (n+2) m a b).cost := by
  change _ ≤ proposedIncrementCost (m%3) (n+2) a b +
    (proposedIncrementCost (nextMarker m%3) (n+1) (nextExponent m a b) (nextRight b) +
      (sectionResult n (nextMarker (nextMarker m))
        (nextExponent (nextMarker m) (nextExponent m a b) (nextRight b))
        (nextRight (nextRight b))).cost)
  omega

private theorem second_increment_lower (n m a b : Nat) (hb : 1≤nextRight b) :
    4^(nextRight b)≤(sectionResult (n+2) m a b).cost :=
  Nat.le_trans (increment_lower _ _ _ _ hb) (second_increment_le n m a b)

private theorem first_le_total (root L n a b : Nat) :
    let f := sectionResult n 2 a b
    let L1 := L+f.exponent+2
    let g := sectionResult (resetIndex L f.exponent) 2 f.right (nextRight f.right)
    let L2 := L1+g.exponent+2
    let j := sectionResult (resetIndex L1 g.exponent) 2 g.right (nextRight g.right)
    f.cost≤root+f.cost+resetCost L f.exponent f.right+g.cost+
      resetCost L1 g.exponent g.right+j.cost+terminalCost L2 j.exponent+7 := by
  dsimp only
  omega

theorem champion_lower : 4^(nextRight 63)≤proposedChampionScore :=
  Nat.le_trans (second_increment_lower 5 2 6 63 (by decide))
    (first_le_total 27959 3 7 6 63)

/-- A cutoff large enough that numerical enumeration cannot be a practical
    plan, but useful for a structural first-hit upper-bound theorem. -/
def horizon : Nat := 2^(2^62)

private theorem horizon_large : 64≤horizon := by
  change 2^6≤2^(2^62)
  exact Nat.pow_le_pow_right (by decide) (by decide)

private theorem poly_cutoff (H n : Nat) (hH : 64≤H) (hN : n≤H) :
    1412+(n+1)*(32*(39+8*n)*(39+8*n))≤2^19*H^3 := by
  have ha : n+1≤2*H := by omega
  have hb : 39+8*n≤64*H := by omega
  have hp := Nat.mul_le_mul ha (Nat.mul_le_mul (Nat.mul_le_mul_left 32 hb) hb)
  have he : (2*H)*(32*(64*H)*(64*H))=2^18*H^3 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    -- Normalize the small scalar factors before commutative rearrangement.
    calc
      _ = (2*32*64*64)*(H*H*H) := by ac_rfl
      _ = _ := rfl
  rw [he] at hp
  have hpos : 1≤H^3 := Nat.pow_pos (by omega)
  have hscale : 1412≤2^18*H^3 := by
    have h := Nat.mul_le_mul_left (2^18) hpos
    omega
  have hd : 2^19*H^3=2^18*H^3+2^18*H^3 := by
    rw [show (2^19 : Nat)=2^18+2^18 by decide,Nat.add_mul]
  change _≤2^19*H^3
  rw [hd]
  omega

private theorem pow_compare (e b : Nat) (h : 19+e*3≤2*b) :
    2^19*(2^e)^3≤4^b := by
  rw [← Nat.pow_mul,← Nat.pow_add]
  rw [show (4:Nat)=2^2 by decide,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

private theorem cutoff_below_champion : 2^19*horizon^3≤4^(nextRight 63) :=
  pow_compare (2^62) (nextRight 63) (by decide)

theorem first_hit_le_champion {c : Clock} (H : Bounded c) (fam : Bool)
    (n D : Nat) (hs : PrefixSafe n) (hn : n≤horizon) (hd : D≤1) :
    timeAt c fam (n+1)+1+D≤proposedChampionScore := by
  have h := time_bound H fam n hs
  have h1 : timeAt c fam (n+1)+1+D≤1412+(n+1)*(32*(39+8*n)*(39+8*n)) := by omega
  exact Nat.le_trans h1 (Nat.le_trans (poly_cutoff horizon n horizon_large hn) (Nat.le_trans cutoff_below_champion champion_lower))

#print axioms champion_lower
#print axioms first_hit_le_champion
end G16ChampionCutoff
