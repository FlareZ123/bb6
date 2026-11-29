import Raw44Multi594PackedDecPart0
import Raw44Multi594PackedDecPart16
import Raw44Multi594PackedDecPart32
import Raw44Multi594PackedDecPart48
import Raw44Multi594PackedDecPart64
import Raw44Multi594PackedDecPart80
import Raw44Multi594PackedDecPart96
import Raw44Multi594PackedDecPart112
import Raw44Multi594PackedDecPart128
import Raw44Multi594PackedDecPart144
import Raw44Multi594PackedDecPart160
import Raw44Multi594PackedDecPart176
import Raw44Multi594PackedDecPart192
import Raw44Multi594PackedDecPart208
import Raw44Multi594PackedDecPart224
import Raw44Multi594PackedDecPart240
import Raw44Multi594PackedDecPart256
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi

theorem decTransfer (e : Nat → Nat) : run0 table (clock 780 36 28 28 9284 e) (decZ0.eval e) = some (decGoal.eval e) := by
  have h : run0 table (clock 780 36 28 28 9284 e) (decZ0.eval e) = some (decZ263.eval e) :=
    (clockJoin (clockJoin (clockJoin (clockJoin (decPart0 e) (decPart16 e)) (clockJoin (decPart32 e) (decPart48 e))) (clockJoin (clockJoin (decPart64 e) (decPart80 e)) (clockJoin (decPart96 e) (decPart112 e)))) (clockJoin (clockJoin (clockJoin (decPart128 e) (decPart144 e)) (clockJoin (decPart160 e) (decPart176 e))) (clockJoin (clockJoin (decPart192 e) (decPart208 e)) (clockJoin (decPart224 e) (clockJoin (decPart240 e) (decPart256 e))))))
  have hn := same decZ263.r decGoal.r (by decide +kernel) e
  change run0 table (clock 780 36 28 28 9284 e) (decZ0.eval e) = some ⟨1,[],decZ263.r.eval e⟩ at h
  rw [hn] at h
  exact h

theorem dec (n k m r : Nat) : ∃ s, 0 < s ∧ run0 table s (F n k (m+1) r) = some (F (n+10) (k+2) m (r+3)) := by
  let e := env n k m r
  have h := decTransfer e
  have hi := subst_eq fWord decZ0.r decIn (by decide +kernel) e
  have ho := subst_eq fWord decGoal.r decOut (by decide +kernel) e
  rw [decIn_env n k m r] at hi
  rw [decOut_env n k m r] at ho
  change run0 table (clock 780 36 28 28 9284 e) ⟨1,[],decZ0.r.eval e⟩ = some ⟨1,[],decGoal.r.eval e⟩ at h
  rw [← hi,← ho] at h
  refine ⟨clock 780 36 28 28 9284 e,by unfold clock; omega,?_⟩
  exact h

end BB6Coverage.Agent16.Raw44Multi594Packed
