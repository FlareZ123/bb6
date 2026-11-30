import Raw44Multi647PackedZeroPart0
import Raw44Multi647PackedZeroPart16
import Raw44Multi647PackedZeroPart32
import Raw44Multi647PackedZeroPart48
import Raw44Multi647PackedZeroPart64
import Raw44Multi647PackedZeroPart80
import Raw44Multi647PackedZeroPart96
import Raw44Multi647PackedZeroPart112
import Raw44Multi647PackedZeroPart128
import Raw44Multi647PackedZeroPart144
import Raw44Multi647PackedZeroPart160
import Raw44Multi647PackedZeroPart176
import Raw44Multi647PackedZeroPart192
import Raw44Multi647PackedZeroPart208
import Raw44Multi647PackedZeroPart224
import Raw44Multi647PackedZeroPart240
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi

theorem zeroTransfer (e : Nat → Nat) : run0 table (clock 840 40 0 32 10044 e) (zeroZ0.eval e) = some (zeroGoal.eval e) := by
  have h : run0 table (clock 840 40 0 32 10044 e) (zeroZ0.eval e) = some (zeroZ248.eval e) :=
    (clockJoin (clockJoin (clockJoin (clockJoin (zeroPart0 e) (zeroPart16 e)) (clockJoin (zeroPart32 e) (zeroPart48 e))) (clockJoin (clockJoin (zeroPart64 e) (zeroPart80 e)) (clockJoin (zeroPart96 e) (zeroPart112 e)))) (clockJoin (clockJoin (clockJoin (zeroPart128 e) (zeroPart144 e)) (clockJoin (zeroPart160 e) (zeroPart176 e))) (clockJoin (clockJoin (zeroPart192 e) (zeroPart208 e)) (clockJoin (zeroPart224 e) (zeroPart240 e)))))
  have hn := same zeroZ248.r zeroGoal.r (by decide +kernel) e
  change run0 table (clock 840 40 0 32 10044 e) (zeroZ0.eval e) = some ⟨1,[],zeroZ248.r.eval e⟩ at h
  rw [hn] at h
  exact h

theorem zero (n k r : Nat) : ∃ s, 0 < s ∧ run0 table s (F n k 0 r) = some (G (n+10) (k+1) (r+3)) := by
  let e := env n k 0 r
  have h := zeroTransfer e
  have hi := subst_eq fWord zeroZ0.r zeroIn (by decide +kernel) e
  have ho := subst_eq gWord zeroGoal.r zeroOut (by decide +kernel) e
  rw [zeroIn_env n k r] at hi
  rw [zeroOut_env n k r] at ho
  change run0 table (clock 840 40 0 32 10044 e) ⟨1,[],zeroZ0.r.eval e⟩ = some ⟨1,[],zeroGoal.r.eval e⟩ at h
  rw [← hi,← ho] at h
  refine ⟨clock 840 40 0 32 10044 e,by unfold clock; omega,?_⟩
  exact h

end BB6Coverage.Agent16.Raw44Multi647Packed
