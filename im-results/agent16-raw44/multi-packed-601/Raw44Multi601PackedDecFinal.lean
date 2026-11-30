import Raw44Multi601PackedDecPart0
import Raw44Multi601PackedDecPart16
import Raw44Multi601PackedDecPart32
import Raw44Multi601PackedDecPart48
import Raw44Multi601PackedDecPart64
import Raw44Multi601PackedDecPart80
import Raw44Multi601PackedDecPart96
import Raw44Multi601PackedDecPart112
import Raw44Multi601PackedDecPart128
import Raw44Multi601PackedDecPart144
import Raw44Multi601PackedDecPart160
import Raw44Multi601PackedDecPart176
import Raw44Multi601PackedDecPart192
import Raw44Multi601PackedDecPart208
import Raw44Multi601PackedDecPart224
import Raw44Multi601PackedDecPart240
import Raw44Multi601PackedDecPart256
import Raw44Multi601PackedDecPart272
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi

theorem decTransfer (e : Nat → Nat) : run0 table (clock 900 36 28 28 10416 e) (decZ0.eval e) = some (decGoal.eval e) := by
  have h : run0 table (clock 900 36 28 28 10416 e) (decZ0.eval e) = some (decZ280.eval e) :=
    (clockJoin (clockJoin (clockJoin (clockJoin (decPart0 e) (decPart16 e)) (clockJoin (decPart32 e) (decPart48 e))) (clockJoin (clockJoin (decPart64 e) (decPart80 e)) (clockJoin (decPart96 e) (clockJoin (decPart112 e) (decPart128 e))))) (clockJoin (clockJoin (clockJoin (decPart144 e) (decPart160 e)) (clockJoin (decPart176 e) (decPart192 e))) (clockJoin (clockJoin (decPart208 e) (decPart224 e)) (clockJoin (decPart240 e) (clockJoin (decPart256 e) (decPart272 e))))))
  have hn := same decZ280.r decGoal.r (by decide +kernel) e
  change run0 table (clock 900 36 28 28 10416 e) (decZ0.eval e) = some ⟨1,[],decZ280.r.eval e⟩ at h
  rw [hn] at h
  exact h

theorem dec (n k m r : Nat) : ∃ s, 0 < s ∧ run0 table s (F n k (m+1) r) = some (F (n+10) (k+2) m (r+3)) := by
  let e := env n k m r
  have h := decTransfer e
  have hi := subst_eq fWord decZ0.r decIn (by decide +kernel) e
  have ho := subst_eq fWord decGoal.r decOut (by decide +kernel) e
  rw [decIn_env n k m r] at hi
  rw [decOut_env n k m r] at ho
  change run0 table (clock 900 36 28 28 10416 e) ⟨1,[],decZ0.r.eval e⟩ = some ⟨1,[],decGoal.r.eval e⟩ at h
  rw [← hi,← ho] at h
  refine ⟨clock 900 36 28 28 10416 e,by unfold clock; omega,?_⟩
  exact h

end BB6Coverage.Agent16.Raw44Multi601Packed
