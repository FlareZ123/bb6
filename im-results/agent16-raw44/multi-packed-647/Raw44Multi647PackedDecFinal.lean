import Raw44Multi647PackedDecPart0
import Raw44Multi647PackedDecPart16
import Raw44Multi647PackedDecPart32
import Raw44Multi647PackedDecPart48
import Raw44Multi647PackedDecPart64
import Raw44Multi647PackedDecPart80
import Raw44Multi647PackedDecPart96
import Raw44Multi647PackedDecPart112
import Raw44Multi647PackedDecPart128
import Raw44Multi647PackedDecPart144
import Raw44Multi647PackedDecPart160
import Raw44Multi647PackedDecPart176
import Raw44Multi647PackedDecPart192
import Raw44Multi647PackedDecPart208
import Raw44Multi647PackedDecPart224
import Raw44Multi647PackedDecPart240
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi

theorem decTransfer (e : Nat → Nat) : run0 table (clock 840 40 32 32 10076 e) (decZ0.eval e) = some (decGoal.eval e) := by
  have h : run0 table (clock 840 40 32 32 10076 e) (decZ0.eval e) = some (decZ255.eval e) :=
    (clockJoin (clockJoin (clockJoin (clockJoin (decPart0 e) (decPart16 e)) (clockJoin (decPart32 e) (decPart48 e))) (clockJoin (clockJoin (decPart64 e) (decPart80 e)) (clockJoin (decPart96 e) (decPart112 e)))) (clockJoin (clockJoin (clockJoin (decPart128 e) (decPart144 e)) (clockJoin (decPart160 e) (decPart176 e))) (clockJoin (clockJoin (decPart192 e) (decPart208 e)) (clockJoin (decPart224 e) (decPart240 e)))))
  have hn := same decZ255.r decGoal.r (by decide +kernel) e
  change run0 table (clock 840 40 32 32 10076 e) (decZ0.eval e) = some ⟨1,[],decZ255.r.eval e⟩ at h
  rw [hn] at h
  exact h

theorem dec (n k m r : Nat) : ∃ s, 0 < s ∧ run0 table s (F n k (m+1) r) = some (F (n+10) (k+2) m (r+3)) := by
  let e := env n k m r
  have h := decTransfer e
  have hi := subst_eq fWord decZ0.r decIn (by decide +kernel) e
  have ho := subst_eq fWord decGoal.r decOut (by decide +kernel) e
  rw [decIn_env n k m r] at hi
  rw [decOut_env n k m r] at ho
  change run0 table (clock 840 40 32 32 10076 e) ⟨1,[],decZ0.r.eval e⟩ = some ⟨1,[],decGoal.r.eval e⟩ at h
  rw [← hi,← ho] at h
  refine ⟨clock 840 40 32 32 10076 e,by unfold clock; omega,?_⟩
  exact h

end BB6Coverage.Agent16.Raw44Multi647Packed
