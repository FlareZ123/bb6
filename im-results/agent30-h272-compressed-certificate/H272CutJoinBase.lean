import H272CutShardBase
import H272CutUpper

namespace H272CutJoinBase
open H272CutCarry H272CutFinish H272CutFast H272CutShardBase H272CutCrossing H272CutUpper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The seven offset proofs are the only finite inputs. -/
theorem all_offsets
    (h1 : checkOffsetFast 1 (leaf 1)=true)
    (h3 : checkOffsetFast 3 (leaf 3)=true)
    (h5 : checkOffsetFast 5 (leaf 5)=true)
    (h7 : checkOffsetFast 7 (leaf 7)=true)
    (h9 : checkOffsetFast 9 (leaf 9)=true)
    (h11 : checkOffsetFast 11 (leaf 11)=true)
    (h13 : checkOffsetFast 13 (leaf 13)=true)
    (eps : Nat) (he : 1≤eps) (hh : eps≤13) (ho : eps%2=1) :
    checkOffsetFast eps (leaf eps)=true := by
  have h : eps=1 ∨ eps=3 ∨ eps=5 ∨ eps=7 ∨ eps=9 ∨ eps=11 ∨ eps=13 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h3
  · exact h5
  · exact h7
  · exact h9
  · exact h11
  · exact h13

theorem windows_of_fast_checks
    (checks : ∀ eps : Nat, 1≤eps → eps≤13 → eps%2=1 →
      checkOffsetFast eps (leaf eps)=true) : WindowSafe := by
  intro eps a s0 a0 t b es fs he ha ha0 hb hback hfor hes hfs
  let e := eps.toNat
  have hec : (e:Int)=eps := by dsimp [e]; omega
  have hen : 1≤e ∧ e≤13 ∧ e%2=1 := by omega
  rw [←hec] at hback hfor ⊢
  exact offset_fast_sound ⟨hen.1,hen.2.1⟩ ha ha0 hb hback hfor hes hfs
    (checks e hen.1 hen.2.1 hen.2.2)

#print axioms all_offsets
#print axioms windows_of_fast_checks
end H272CutJoinBase
