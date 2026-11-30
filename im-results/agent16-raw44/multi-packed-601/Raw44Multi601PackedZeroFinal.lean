import Raw44Multi601PackedZeroPart0
import Raw44Multi601PackedZeroPart16
import Raw44Multi601PackedZeroPart32
import Raw44Multi601PackedZeroPart48
import Raw44Multi601PackedZeroPart64
import Raw44Multi601PackedZeroPart80
import Raw44Multi601PackedZeroPart96
import Raw44Multi601PackedZeroPart112
import Raw44Multi601PackedZeroPart128
import Raw44Multi601PackedZeroPart144
import Raw44Multi601PackedZeroPart160
import Raw44Multi601PackedZeroPart176
import Raw44Multi601PackedZeroPart192
import Raw44Multi601PackedZeroPart208
import Raw44Multi601PackedZeroPart224
import Raw44Multi601PackedZeroPart240
import Raw44Multi601PackedZeroPart256
import Raw44Multi601PackedZeroPart272
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi

theorem zeroTransfer (e : Nat → Nat) : run0 table (clock 900 36 0 28 10388 e) (zeroZ0.eval e) = some (zeroGoal.eval e) := by
  have h : run0 table (clock 900 36 0 28 10388 e) (zeroZ0.eval e) = some (zeroZ273.eval e) :=
    (clockJoin (clockJoin (clockJoin (clockJoin (zeroPart0 e) (zeroPart16 e)) (clockJoin (zeroPart32 e) (zeroPart48 e))) (clockJoin (clockJoin (zeroPart64 e) (zeroPart80 e)) (clockJoin (zeroPart96 e) (clockJoin (zeroPart112 e) (zeroPart128 e))))) (clockJoin (clockJoin (clockJoin (zeroPart144 e) (zeroPart160 e)) (clockJoin (zeroPart176 e) (zeroPart192 e))) (clockJoin (clockJoin (zeroPart208 e) (zeroPart224 e)) (clockJoin (zeroPart240 e) (clockJoin (zeroPart256 e) (zeroPart272 e))))))
  have hn := same zeroZ273.r zeroGoal.r (by decide +kernel) e
  change run0 table (clock 900 36 0 28 10388 e) (zeroZ0.eval e) = some ⟨1,[],zeroZ273.r.eval e⟩ at h
  rw [hn] at h
  exact h

theorem zero (n k r : Nat) : ∃ s, 0 < s ∧ run0 table s (F n k 0 r) = some (G (n+10) (k+1) (r+3)) := by
  let e := env n k 0 r
  have h := zeroTransfer e
  have hi := subst_eq fWord zeroZ0.r zeroIn (by decide +kernel) e
  have ho := subst_eq gWord zeroGoal.r zeroOut (by decide +kernel) e
  rw [zeroIn_env n k r] at hi
  rw [zeroOut_env n k r] at ho
  change run0 table (clock 900 36 0 28 10388 e) ⟨1,[],zeroZ0.r.eval e⟩ = some ⟨1,[],zeroGoal.r.eval e⟩ at h
  rw [← hi,← ho] at h
  refine ⟨clock 900 36 0 28 10388 e,by unfold clock; omega,?_⟩
  exact h

end BB6Coverage.Agent16.Raw44Multi601Packed
