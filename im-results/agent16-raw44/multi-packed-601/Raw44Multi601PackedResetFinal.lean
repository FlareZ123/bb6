import Raw44Multi601PackedResetPart0
import Raw44Multi601PackedResetPart16
import Raw44Multi601PackedResetPart32
import Raw44Multi601PackedResetPart48
import Raw44Multi601PackedResetPart64
import Raw44Multi601PackedResetPart80
import Raw44Multi601PackedResetPart96
import Raw44Multi601PackedResetPart112
import Raw44Multi601PackedResetPart128
import Raw44Multi601PackedResetPart144
import Raw44Multi601PackedResetPart160
import Raw44Multi601PackedResetPart176
import Raw44Multi601PackedResetPart192
import Raw44Multi601PackedResetPart208
import Raw44Multi601PackedResetPart224
import Raw44Multi601PackedResetPart240
import Raw44Multi601PackedResetPart256
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi

theorem resetTransfer (e : Nat → Nat) : run0 table (clock 900 36 0 30 10438 e) (resetZ0.eval e) = some (resetGoal.eval e) := by
  have h : run0 table (clock 900 36 0 30 10438 e) (resetZ0.eval e) = some (resetZ272.eval e) :=
    (clockJoin (clockJoin (clockJoin (clockJoin (resetPart0 e) (resetPart16 e)) (clockJoin (resetPart32 e) (resetPart48 e))) (clockJoin (clockJoin (resetPart64 e) (resetPart80 e)) (clockJoin (resetPart96 e) (resetPart112 e)))) (clockJoin (clockJoin (clockJoin (resetPart128 e) (resetPart144 e)) (clockJoin (resetPart160 e) (resetPart176 e))) (clockJoin (clockJoin (resetPart192 e) (resetPart208 e)) (clockJoin (resetPart224 e) (clockJoin (resetPart240 e) (resetPart256 e))))))
  have hn := same resetZ272.r resetGoal.r (by decide +kernel) e
  change run0 table (clock 900 36 0 30 10438 e) (resetZ0.eval e) = some ⟨1,[],resetZ272.r.eval e⟩ at h
  rw [hn] at h
  exact h

theorem reset (n k r : Nat) : ∃ s, 0 < s ∧ run0 table s (G n k r) = some (F (n+10) (k+2) (r+1) 2) := by
  let e := env n k 0 r
  have h := resetTransfer e
  have hi := subst_eq gWord resetZ0.r resetIn (by decide +kernel) e
  have ho := subst_eq fWord resetGoal.r resetOut (by decide +kernel) e
  rw [resetIn_env n k r] at hi
  rw [resetOut_env n k r] at ho
  change run0 table (clock 900 36 0 30 10438 e) ⟨1,[],resetZ0.r.eval e⟩ = some ⟨1,[],resetGoal.r.eval e⟩ at h
  rw [← hi,← ho] at h
  refine ⟨clock 900 36 0 30 10438 e,by unfold clock; omega,?_⟩
  exact h

end BB6Coverage.Agent16.Raw44Multi601Packed
