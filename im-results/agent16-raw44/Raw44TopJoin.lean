import Raw44Top
import Raw44B1LCClosedAssembled
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44TopJoin
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent16Raw44Top (parent slot child parent_root parent_hole)

/-- The exact original Raw44 literal table only uses introduced states A–D. -/
theorem support : TNFSupport parent 4 := by
  intro s t h
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  · have ht : parent (0, false) = some (some ⟨true,true,1⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (0, true) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (1, false) = some (some ⟨true,true,2⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (1, true) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (2, false) = some (some ⟨false,true,3⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (2, true) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (3, false) = some (some ⟨true,false,3⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (3, true) = some (some ⟨true,false,1⟩) := by decide +kernel
    rw [ht] at h
    cases h
    constructor
    · decide
    · intro v hv; cases hv; decide
  · have ht : parent (4, false) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (4, true) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (5, false) = none := by decide +kernel
    rw [ht] at h
    cases h
  · have ht : parent (5, true) = none := by decide +kernel
    rw [ht] at h
    cases h

/-- The 20 canonical ordinary outcomes are the four actions to each of A–E.
Five cycle outcomes and the source-accepted 1LC child are discharged here.
The four F outcomes are obtained by the fresh-label quotient, and halt is
bounded directly from the first B1 query. -/
def pending : List Move := [⟨false,false,0⟩, ⟨false,true,0⟩, ⟨true,false,0⟩, ⟨true,true,0⟩, ⟨false,false,1⟩, ⟨false,true,1⟩, ⟨true,false,1⟩, ⟨false,true,2⟩, ⟨true,true,2⟩, ⟨false,true,3⟩, ⟨false,false,4⟩, ⟨false,true,4⟩, ⟨true,false,4⟩, ⟨true,true,4⟩]

 theorem pending_count : pending.length = 14 := by decide +kernel
 theorem pending_distinct : pending.Nodup := by decide +kernel

 theorem eq_1LC : child (some ⟨true,false,2⟩) = BB6.Agent16Raw44B1LCClosed.parent := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

 theorem cover_1LC (B : Nat) (hB : 389 ≤ B) : Cover (WeightedBound B) (child (some ⟨true,false,2⟩)) := by
  apply Cover.leaf _
  intro m hm k d hk hd
  exact Nat.le_trans (BB6.Agent16Raw44B1LCClosed.complete m (eq_1LC ▸ hm) k d hk hd) hB

/-- A finite, composable top-level parent obligation. Every premise is a
literal B1 child of the original Raw44 parent, not a prepared configuration. -/
theorem complete (B : Nat) (hB : 389 ≤ B)
    (h : ∀ v ∈ pending, Cover (WeightedBound B) (child (some v))) :
    Cover (WeightedBound B) parent := by
  apply Cover.leaf parent
  apply tnf_branch_sound B 4 parent slot (by decide) support parent_hole (by decide) parent_root
  · intro m hm k d hk hd
    exact Nat.le_trans (BB6.Agent16Raw44Top.halt_bound m hm k d hk hd) (by omega)
  · intro v hv m hm
    rcases v with ⟨w,r,q⟩
    change q.val < 4 at hv
    have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
    rcases hq with rfl|rfl|rfl|rfl <;> cases w <;> cases r
    · exact (h ⟨false,false,0⟩ (by decide +kernel)).sound m hm
    · exact (h ⟨false,true,0⟩ (by decide +kernel)).sound m hm
    · exact (h ⟨true,false,0⟩ (by decide +kernel)).sound m hm
    · exact (h ⟨true,true,0⟩ (by decide +kernel)).sound m hm
    · exact (h ⟨false,false,1⟩ (by decide +kernel)).sound m hm
    · exact (h ⟨false,true,1⟩ (by decide +kernel)).sound m hm
    · exact (h ⟨true,false,1⟩ (by decide +kernel)).sound m hm
    · exact BB6.Agent16Raw44Top.B1RB_bound B m hm
    · exact BB6.Agent16Raw44Top.B0LC_bound B m hm
    · exact (h ⟨false,true,2⟩ (by decide +kernel)).sound m hm
    · exact (cover_1LC B hB).sound m hm
    · exact (h ⟨true,true,2⟩ (by decide +kernel)).sound m hm
    · exact BB6.Agent16Raw44Top.B0LD_bound B m hm
    · exact (h ⟨false,true,3⟩ (by decide +kernel)).sound m hm
    · exact BB6.Agent16Raw44Top.B1LD_bound B m hm
    · exact BB6.Agent16Raw44Top.B1RD_bound B m hm
  · intro q hq w r m hm
    have he : q=4 := by omega
    subst q
    cases w <;> cases r
    · exact (h ⟨false,false,4⟩ (by decide +kernel)).sound m hm
    · exact (h ⟨false,true,4⟩ (by decide +kernel)).sound m hm
    · exact (h ⟨true,false,4⟩ (by decide +kernel)).sound m hm
    · exact (h ⟨true,true,4⟩ (by decide +kernel)).sound m hm

/-- Remove a proved literal child from the pending list without altering the
parent theorem or enumerating physical F-label conjugates again. -/
theorem consume (B : Nat) (xs : List Move) (v : Move)
    (hchild : Cover (WeightedBound B) (child (some v)))
    (hrest : ∀ u ∈ xs.erase v, Cover (WeightedBound B) (child (some u))) :
    ∀ u ∈ xs, Cover (WeightedBound B) (child (some u)) := by
  intro u hu
  by_cases he : u = v
  · subst u; exact hchild
  · apply hrest u
    exact (List.mem_erase_of_ne he).2 hu

#check complete
#print axioms complete
#print axioms cover_1LC
#print axioms consume
end BB6.Agent16Raw44TopJoin
