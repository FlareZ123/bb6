-- Generated from Group247ChampionTower.lean by replacing its arithmetic import
-- with the pinned source module that embeds the identical arithmetic declarations.
import CostRecurrence
import BusyBeaver.BB6.Halt.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA

namespace BB6.Agent16.Group247SourceChampion
open BB6ChampionArithmetic BB6.Agent16.Group247Envelope
set_option maxHeartbeats 0
set_option maxRecDepth 10000

-- The generic form prevents a conversion check from reducing a huge concrete
-- sectionResult. Its root specialization is definitionally the attained score.
def scoreExpr (rootSteps L n a b : Nat) : Nat :=
  let f := sectionResult n 2 a b
  let L1 := L+f.exponent+2
  let N1 := resetIndex L f.exponent
  let g := sectionResult N1 2 f.right (nextRight f.right)
  let L2 := L1+g.exponent+2
  let N2 := resetIndex L1 g.exponent
  let j := sectionResult N2 2 g.right (nextRight g.right)
  rootSteps + f.cost + resetCost L f.exponent f.right + g.cost +
    resetCost L1 g.exponent g.right + j.cost + terminalCost L2 j.exponent

theorem scoreExpr_root : scoreExpr 27959 3 7 6 63 = proposedTM63Moves := by rfl

theorem self_lt_two_pow (b : Nat) : b < 2^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos b
    omega

theorem nextRight_ge (b : Nat) : b ≤ nextRight b := by
  have := self_lt_two_pow b
  unfold nextRight
  omega

theorem nextRight_height {b h : Nat} (hb : BB6.Agent16.Group247Envelope.tower h+1 ≤ b) :
    BB6.Agent16.Group247Envelope.tower (h+1)+1 ≤ nextRight b := by
  have hp : 2^(BB6.Agent16.Group247Envelope.tower h+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) hb
  rw [Nat.pow_succ] at hp
  have hh : 2 ≤ BB6.Agent16.Group247Envelope.tower h := BB6.Agent16.Group247Envelope.tower_mono (by omega : 0 ≤ h)
  have hpos : 2^1 ≤ 2^BB6.Agent16.Group247Envelope.tower h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ BB6.Agent16.Group247Envelope.tower h)
  change 2^BB6.Agent16.Group247Envelope.tower h+1 ≤ 2^b-1
  omega

theorem section_exponent_ge (n m a b : Nat) : a ≤ (sectionResult n m a b).exponent := by
  induction n generalizing m a b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change a ≤ (sectionResult n (nextMarker m) (nextExponent m a b) (nextRight b)).exponent
    exact Nat.le_trans (by unfold nextExponent; omega) (ih _ _ _)

theorem section_right_ge (n m a b : Nat) : b ≤ (sectionResult n m a b).right := by
  induction n generalizing m a b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change b ≤ (sectionResult n (nextMarker m) (nextExponent m a b) (nextRight b)).right
    exact Nat.le_trans (nextRight_ge b) (ih _ _ _)

theorem increment_ge_pow (m n a b : Nat) : 2^b ≤ proposedIncrementCost m n a b := by
  have := BB6.Agent16.Group247Envelope.self_le_two_pow b
  unfold proposedIncrementCost
  omega

theorem section_cost_ge_tower (t h n m a b : Nat) (hn : t+1 ≤ n) (hb : BB6.Agent16.Group247Envelope.tower h+1 ≤ b) :
    BB6.Agent16.Group247Envelope.tower (h+t+1) ≤ (sectionResult n m a b).cost := by
  induction t generalizing h n m a b with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      change 2^BB6.Agent16.Group247Envelope.tower h ≤ proposedIncrementCost (m%3) (n+1) a b +
        (sectionResult n (nextMarker m) (nextExponent m a b) (nextRight b)).cost
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.le_trans (increment_ge_pow _ _ _ _) (Nat.le_add_right _ _))
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hrest := ih (h+1) n (nextMarker m) (nextExponent m a b) (nextRight b)
        (by omega) (nextRight_height hb)
      rw [show h+(t+1)+1=(h+1)+t+1 by omega]
      change _ ≤ proposedIncrementCost (m%3) (n+1) a b +
        (sectionResult n (nextMarker m) (nextExponent m a b) (nextRight b)).cost
      exact Nat.le_trans hrest (Nat.le_add_left _ _)

theorem three_sections_ge_tower100 (rootSteps n a b : Nat) (ha0 : 6 ≤ a) (hb0 : 63 ≤ b) :
    BB6.Agent16.Group247Envelope.tower 100 ≤ scoreExpr rootSteps 3 n a b + 7 := by
  let f := sectionResult n 2 a b
  have ha : 6 ≤ f.exponent := Nat.le_trans ha0 (section_exponent_ge n 2 a b)
  have hb : 63 ≤ f.right := Nat.le_trans hb0 (section_right_ge n 2 a b)
  have hpow : 2^6 ≤ 2^f.exponent := Nat.pow_le_pow_right (by decide) ha
  have hn : 100 ≤ resetIndex 3 f.exponent := by
    change 100 ≤ 31*2^f.exponent-1
    omega
  have hright : BB6.Agent16.Group247Envelope.tower 0+1 ≤ nextRight f.right := by
    have := nextRight_ge f.right
    change 3 ≤ nextRight f.right
    omega
  have hc := section_cost_ge_tower 99 0 (resetIndex 3 f.exponent) 2 f.right (nextRight f.right) hn hright
  have hmid : (sectionResult (resetIndex 3 f.exponent) 2 f.right (nextRight f.right)).cost ≤
      scoreExpr rootSteps 3 n a b + 7 := by
    dsimp only [scoreExpr,f]
    omega
  exact Nat.le_trans hc hmid

theorem champion_ge_tower100 : BB6.Agent16.Group247Envelope.tower 100 ≤ proposedTM63Moves+7 :=
  Eq.mp (congrArg (fun x : Nat => BB6.Agent16.Group247Envelope.tower 100 ≤ x+7) scoreExpr_root)
    (three_sections_ge_tower100 27959 7 6 63 (by decide) (by decide))

theorem champion_ge_tower54 : BB6.Agent16.Group247Envelope.tower 54 ≤ proposedTM63Moves+7 :=
  Nat.le_trans (BB6.Agent16.Group247Envelope.tower_mono (by decide : 54 ≤ 100)) champion_ge_tower100

#print axioms champion_ge_tower54
end BB6.Agent16.Group247SourceChampion
