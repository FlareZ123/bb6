import G16DepthDeadline
import G16ChampionCutoff

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16DepthChampion
open G16ClockBound G16CountedFamily G16OrbitBridge G16Bridge BB6ChampionArithmetic

/-- The full champion bounds all first hits with depth satisfying this
    symbolic inequality, independent of any finite numerical simulation. -/
theorem first_hit_le_champion_of_depth {c : Clock} (H : Bounded c) (fam : Bool)
    (n D : Nat) (hs : PrefixSafe n) (hb : ¬safe (specStep (sAt n)).2) (hd : D≤1)
    (hc : 12*(sAt n).length+40≤2*G16ChampionCutoff.preLastRight 3 7 6 63) :
    timeAt c fam (n+1)+1+D≤proposedTM63Moves+7 := by
  let e := 4*(sAt n).length+7
  have hn := G16DepthDeadline.first_hit_exp n hs hb
  have hn' : n≤2^e := Nat.le_trans (Nat.le_succ _) hn
  have he : 6≤e := by dsimp [e]; omega
  have hc' : 19+e*3≤2*G16ChampionCutoff.preLastRight 3 7 6 63 := by
    rw [show 19+e*3=12*(sAt n).length+40 by dsimp [e]; omega]
    exact hc
  exact G16ChampionCutoff.first_hit_le_final H fam n D e hs hn' hd he hc'

/-- A late first hit whose clock would exceed the champion must have
    depth proportional to the logarithm of the full champion. -/
theorem challenger_depth_lower {c : Clock} (H : Bounded c) (fam : Bool)
    (n D : Nat) (hs : PrefixSafe n) (hb : ¬safe (specStep (sAt n)).2) (hd : D≤1)
    (hbig : proposedTM63Moves+7<timeAt c fam (n+1)+1+D) :
    2*G16ChampionCutoff.preLastRight 3 7 6 63<12*(sAt n).length+40 := by
  apply Nat.lt_of_not_ge
  intro h
  exact Nat.not_lt_of_ge (first_hit_le_champion_of_depth H fam n D hs hb hd h) hbig

#print axioms first_hit_le_champion_of_depth
#print axioms challenger_depth_lower
end G16DepthChampion
