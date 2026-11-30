import Raw44Multi647PackedResetPart0
import Raw44Multi647PackedResetPart16
import Raw44Multi647PackedResetPart32
import Raw44Multi647PackedResetPart48
import Raw44Multi647PackedResetPart64
import Raw44Multi647PackedResetPart80
import Raw44Multi647PackedResetPart96
import Raw44Multi647PackedResetPart112
import Raw44Multi647PackedResetPart128
import Raw44Multi647PackedResetPart144
import Raw44Multi647PackedResetPart160
import Raw44Multi647PackedResetPart176
import Raw44Multi647PackedResetPart192
import Raw44Multi647PackedResetPart208
import Raw44Multi647PackedResetPart224
import Raw44Multi647PackedResetPart240
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi

theorem resetTransfer (e : Nat → Nat) : run0 table (clock 840 40 0 28 10084 e) (resetZ0.eval e) = some (resetGoal.eval e) := by
  have h : run0 table (clock 840 40 0 28 10084 e) (resetZ0.eval e) = some (resetZ247.eval e) :=
    (clockJoin (clockJoin (clockJoin (clockJoin (resetPart0 e) (resetPart16 e)) (clockJoin (resetPart32 e) (resetPart48 e))) (clockJoin (clockJoin (resetPart64 e) (resetPart80 e)) (clockJoin (resetPart96 e) (resetPart112 e)))) (clockJoin (clockJoin (clockJoin (resetPart128 e) (resetPart144 e)) (clockJoin (resetPart160 e) (resetPart176 e))) (clockJoin (clockJoin (resetPart192 e) (resetPart208 e)) (clockJoin (resetPart224 e) (resetPart240 e)))))
  have hn := same resetZ247.r resetGoal.r (by decide +kernel) e
  change run0 table (clock 840 40 0 28 10084 e) (resetZ0.eval e) = some ⟨1,[],resetZ247.r.eval e⟩ at h
  rw [hn] at h
  exact h

theorem reset (n k r : Nat) : ∃ s, 0 < s ∧ run0 table s (G n k r) = some (F (n+10) (k+2) (r+1) 2) := by
  let e := env n k 0 r
  have h := resetTransfer e
  have hi := subst_eq gWord resetZ0.r resetIn (by decide +kernel) e
  have ho := subst_eq fWord resetGoal.r resetOut (by decide +kernel) e
  rw [resetIn_env n k r] at hi
  rw [resetOut_env n k r] at ho
  change run0 table (clock 840 40 0 28 10084 e) ⟨1,[],resetZ0.r.eval e⟩ = some ⟨1,[],resetGoal.r.eval e⟩ at h
  rw [← hi,← ho] at h
  refine ⟨clock 840 40 0 28 10084 e,by unfold clock; omega,?_⟩
  exact h

end BB6Coverage.Agent16.Raw44Multi647Packed
