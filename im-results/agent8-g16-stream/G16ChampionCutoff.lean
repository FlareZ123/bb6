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

theorem champion_lower : 4^(2^63-1)≤proposedChampionScore := by
  have hb : 1≤nextRight 63 := by decide
  have h := Nat.le_trans (increment_lower (nextMarker 2%3) 6 (nextExponent 2 6 63) (nextRight 63) hb)
    (second_increment_le 5 2 6 63)
  have he : nextRight 63=2^63-1 := rfl
  rw [he] at h
  let f := sectionResult 7 2 6 63
  have hf : f.cost≤proposedChampionScore := by
    unfold proposedChampionScore proposedTM63Moves
    change f.cost≤27959+f.cost+_+_+_+_+_+7
    omega
  exact Nat.le_trans h hf

/-- A cutoff large enough that numerical enumeration cannot be a practical
    plan, but useful for a structural first-hit upper-bound theorem. -/
def horizon : Nat := 2^(2^62)

private theorem horizon_large : 64≤horizon := by
  change 2^6≤2^(2^62)
  exact Nat.pow_le_pow_right (by decide) (by decide)

private theorem poly_cutoff (n : Nat) (hn : n≤horizon) :
    1412+(n+1)*(32*(39+8*n)*(39+8*n))≤2^19*horizon^3 := by
  let H := horizon
  have hH : 64≤H := horizon_large
  have hN : n≤H := hn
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

private theorem cutoff_below_champion : 2^19*horizon^3≤4^(2^63-1) := by
  unfold horizon
  rw [← Nat.pow_mul,← Nat.pow_add]
  rw [show (4:Nat)=2^2 by decide,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  decide

theorem first_hit_le_champion {c : Clock} (H : Bounded c) (fam : Bool)
    (n D : Nat) (hs : PrefixSafe n) (hn : n≤horizon) (hd : D≤1) :
    timeAt c fam (n+1)+1+D≤proposedChampionScore := by
  have h := time_bound H fam n hs
  have h1 : timeAt c fam (n+1)+1+D≤1412+(n+1)*(32*(39+8*n)*(39+8*n)) := by omega
  exact Nat.le_trans h1 (Nat.le_trans (poly_cutoff n hn) (Nat.le_trans cutoff_below_champion champion_lower))

#print axioms champion_lower
#print axioms first_hit_le_champion
end G16ChampionCutoff
