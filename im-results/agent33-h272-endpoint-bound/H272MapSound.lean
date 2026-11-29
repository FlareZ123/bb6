import H272Tape
import H272RankBound

namespace H272MapSound
open H272Tape H272RankBound
set_option maxHeartbeats 2000000

def cfg (a b : Int) : Cfg := AK (a.toNat / 2) b.toNat

theorem cfg_eq {a b : Int} {k m : Nat} (ha : a = 2*(k:Int)) (hb : b = (m:Int)) :
    cfg a b = AK k m := by
  unfold cfg
  have hk : a.toNat / 2 = k := by omega
  have hm : b.toNat = m := by omega
  rw [hk,hm]

theorem lift {a b a' b' r : Int} {k m k' m' t : Nat}
    (h : Runs t (AK k m) (AK k' m'))
    (ha : a = 2*(k:Int)) (hb : b = (m:Int))
    (ha' : a' = 2*(k':Int)) (hb' : b' = (m':Int))
    (clock : 6*(t:Int) = 2*(a'*a'-a*a)+r) :
    ∃ t : Nat, Runs t (cfg a b) (cfg a' b') ∧ 6*(t:Int) = 2*(a'*a'-a*a)+r := by
  exact ⟨t, by rw [cfg_eq ha hb, cfg_eq ha' hb']; exact h, clock⟩

-- Each branch uses an exact raw-machine macro rule. The arithmetic identifies
-- the Nat parameters and verifies the residual clock, including the negative D cost.
theorem aStep_sound {a b a' b' r : Int} (hi : Inv a b)
    (hs : aStep a b = some (a',b',r)) :
    ∃ t : Nat, Runs t (cfg a b) (cfg a' b') ∧ 6*(t:Int)=2*(a'*a'-a*a)+r := by
  obtain ⟨ha₂,ha,hb⟩ := hi
  unfold aStep at hs
  repeat' first | split at hs | contradiction
  all_goals simp only [Option.some.injEq,Prod.mk.injEq] at hs
  all_goals obtain ⟨rfl,rfl,rfl⟩ := hs
  · let n := ((a-2)/2).toNat
    let d := (b-a-3).toNat
    have ha' : a = 2*(n:Int)+2 := by dsimp [n]; omega
    have hb' : b = 2*(n:Int)+5+(d:Int) := by dsimp [d]; omega
    apply lift (RuleD n d) <;> try omega
    rw [ha']; try rw [hb']
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  · let k := ((a-2)/4).toNat
    have ha' : a = 4*(k:Int)+2 := by dsimp [k]; omega
    have hb' : b = 1 := by omega
    apply lift (RuleP k) <;> try omega
    rw [ha']; try rw [hb']
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  · let k := ((a-4)/4).toNat
    have ha' : a = 4*(k:Int)+4 := by dsimp [k]; omega
    have hb' : b = 1 := by omega
    apply lift (RuleQ k) <;> try omega
    rw [ha']; try rw [hb']
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  · let k := ((a-6)/4).toNat
    have ha' : a = 4*(k:Int)+6 := by dsimp [k]; omega
    have hb' : b = 3 := by omega
    apply lift (RuleR k) <;> try omega
    rw [ha']; try rw [hb']
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  · let k := ((a-4)/4).toNat
    have ha' : a = 4*(k:Int)+4 := by dsimp [k]; omega
    have hb' : b = 3 := by omega
    apply lift (RuleU 0 k) <;> try omega
    rw [ha']; try rw [hb']
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  · let t := ((a-2)/2).toNat
    have ha' : a = 2*(t:Int)+2 := by dsimp [t]; omega
    have hb' : b = 2*(t:Int)+3 := by omega
    apply lift (RuleT t) <;> try omega
    rw [ha']; try rw [hb']
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  · let t := ((b-3)/2).toNat
    let k := ((a-b-1)/4).toNat
    have hb' : b = 2*(t:Int)+3 := by dsimp [t]; omega
    have ha' : a = 4*(k:Int)+4+2*(t:Int) := by dsimp [k]; omega
    apply lift (RuleU t k) <;> try omega
    rw [ha']; try rw [hb']
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  · let t := ((b-5)/2).toNat
    let k := ((a-b-3)/4).toNat
    have hb' : b = 2*(t:Int)+5 := by dsimp [t]; omega
    have ha' : a = 4*(k:Int)+8+2*(t:Int) := by dsimp [k]; omega
    apply lift (RuleV t k) <;> try omega
    rw [ha']; try rw [hb']
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  · by_cases hh : b = a+2
    · let n := ((a-2)/2).toNat
      have ha' : a = 2*(n:Int)+2 := by dsimp [n]; omega
      have hb' : b = 2*(n:Int)+4 := by omega
      apply lift (RuleW0 n) <;> try omega
      rw [ha']; try rw [hb']
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
    · let t := ((b-2)/2).toNat
      let k := ((a-b-2)/4).toNat
      have hb' : b = 2*(t:Int)+2 := by dsimp [t]; omega
      have ha' : a = 4*(k:Int)+4+2*(t:Int) := by dsimp [k]; omega
      apply lift (RuleW k t) <;> try omega
      rw [ha']; try rw [hb']
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
  · by_cases hh : b = a
    · let t := ((b-2)/2).toNat
      have hb' : b = 2*(t:Int)+2 := by dsimp [t]; omega
      have ha' : a = 2*(t:Int)+2 := by omega
      apply lift (RuleX0 t) <;> try omega
      rw [ha']; try rw [hb']
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
    · let t := ((b-2)/2).toNat
      let k := ((a-b-4)/4).toNat
      have hb' : b = 2*(t:Int)+2 := by dsimp [t]; omega
      have ha' : a = 4*(k:Int)+6+2*(t:Int) := by dsimp [k]; omega
      apply lift (RuleX k t) <;> try omega
      rw [ha']; try rw [hb']
      simp only [Int.natCast_add, Int.natCast_mul]
      grind


theorem reach_sound {a b a' b' n r : Int} (h : Reach a b a' b' n r) (hi : Inv a b) :
    ∃ t : Nat, Runs t (cfg a b) (cfg a' b') ∧ 6*(t:Int)=2*(a'*a'-a*a)+r := by
  induction h with
  | refl => exact ⟨0, rfl, by omega⟩
  | @step a b a₁ b₁ r a₂ b₂ n s hs ht ih =>
    obtain ⟨t, hrun, hcost⟩ := aStep_sound hi hs
    obtain ⟨u, htail, htailcost⟩ := ih (step_inv hi hs)
    exact ⟨t+u, seq hrun htail, by simp only [Int.natCast_add]; omega⟩

theorem terminal_sound {a : Int} (hi : Inv a (a+3)) :
    ∃ t : Nat, ∃ c : Cfg, Runs t (cfg a (a+3)) c ∧ step c = none ∧
      (t:Int)=a*a+7*a+41 := by
  obtain ⟨ha₂,ha,_⟩ := hi
  let n := ((a-2)/2).toNat
  have ha' : a = 2*(n:Int)+2 := by dsimp [n]; omega
  have hcfg : cfg a (a+3) = AK (n+1) (2*n+5) := cfg_eq (by omega) (by omega)
  have hD := RuleD n 0
  have hH := HaltK (2*n+4)
  have hD' : Runs (4*n*n+14*n+25) (AK (n+1) (2*n+5)) (AK (2*n+4+1) 0) := by simpa only [Nat.add_zero] using hD
  exact ⟨(4*n*n+14*n+25)+(4*(2*n+4)+18), HaltCfg (2*n+4),
    by rw [hcfg]; exact seq hD' hH, halt_undefined _, by rw [ha']; simp only [Int.natCast_add,Int.natCast_mul]; grind⟩

theorem reach_inv {a b a' b' n r : Int} (h : Reach a b a' b' n r) (hi : Inv a b) : Inv a' b' := by
  induction h with
  | refl => exact hi
  | step hs ht ih => exact ih (step_inv hi hs)

/-- The primitive exact-clock consequence of the accelerated relation. -/
theorem halts_of_reach {a n r : Int} (h : Reach 6 1 a (a+3) n r) :
    ∃ t : Nat, ∃ c : Cfg, Runs t blankCfg c ∧ step c = none ∧
      6*(t:Int)=6*35+2*(a*a-36)+r+6*(a*a+7*a+41) := by
  have hi : Inv 6 1 := by unfold H272RankBound.Inv; decide
  have hi' : Inv a (a+3) := reach_inv h hi
  obtain ⟨t,hr,hc⟩ := reach_sound h hi
  obtain ⟨u,c,hu,hh,huc⟩ := terminal_sound hi'
  have hstart : Runs 35 blankCfg (cfg 6 1) := Init
  exact ⟨35+t+u,c,seq (seq hstart hr) hu,hh, by simp only [Int.natCast_add]; omega⟩

/-- No exact accelerated step count or cost needs to be supplied by the certificate. -/
theorem bounded_halt_of_endpoint (h : ∃ n r, Reach 6 1 haltA (haltA+3) n r) :
    ∃ t : Nat, ∃ c : Cfg, Runs t blankCfg c ∧ step c = none ∧ t+2 ≤ 2^280 := by
  obtain ⟨n,r,hr⟩ := h
  obtain ⟨t,c,ht,hh,hclock⟩ := halts_of_reach hr
  exact ⟨t,c,ht,hh,bounded_halt_cost hr hclock⟩

#print axioms aStep_sound
#print axioms reach_sound
#print axioms terminal_sound
#print axioms halts_of_reach
#print axioms bounded_halt_of_endpoint
end H272MapSound
