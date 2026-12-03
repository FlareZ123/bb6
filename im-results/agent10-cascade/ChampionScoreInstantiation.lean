import ChampionScoreWindow
namespace BB6.Agent10.ChampionWindow
open BB6ChampionArithmetic

theorem fullScore_root_add (r e L n a b : Nat) : fullScore (r+e) L n a b=fullScore r L n a b+e := by
  unfold fullScore
  dsimp only
  omega

theorem full_window_shifted (r e L n a b : Nat) (hb : 63≤b) (ha : L+a≤b) (hc : r+e≤4^b) (hn : n<2^L) :
    let A := penultimateRight L n a b
    let B := nextRight A
    63≤A ∧ 6*4^B≤fullScore r L n a b+e ∧ fullScore r L n a b+e≤8*4^B := by
  have h := full_window (r+e) L n a b hb ha hc hn
  dsimp only at h
  rw [fullScore_root_add] at h
  exact h

/-- Concrete champion input specialization without evaluating a tower.
    The equality to the preexisting proposedChampionScore is structural:
    unfold its exact source definition on paper, not by normalizing Nat.pow. -/
theorem concrete_shifted :
    let A := penultimateRight 3 7 6 63
    let B := nextRight A
    63≤A ∧ 6*4^B≤fullScore 27959 3 7 6 63+7 ∧ fullScore 27959 3 7 6 63+7≤8*4^B :=
  full_window_shifted 27959 7 3 7 6 63 (by decide) (by decide) (by decide) (by decide)

#print axioms concrete_shifted
end BB6.Agent10.ChampionWindow
