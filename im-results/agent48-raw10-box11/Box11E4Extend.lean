import Box11E4Lift
import E4B12Cover
import E4B19Cover
import E4B20Cover
import E4B23Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48Box11E4Extend
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent48Box11E4Lift
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)

-- Preserve the source-accepted predecessor's exact residual list. New
-- weighted bounds need not be below its old ordinary traversal threshold.
def extraCheck (bs : List Nat) (ds : Array Nat) : Bool :=
  bs.any fun b => decide ((fromCodes ds) (1,true) = some (decode b))

def extendedResiduals (bs : List Nat) (tree : Tree) : List (Array Nat) :=
  (branchResidualsE4 tree).filter fun ds => !(extraCheck bs ds)

theorem source_branch_sound_extend (B : Nat) (bs : List Nat)
    (hB : 4266 ≤ B) (tree : Tree) (m : Machine)
    (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (hc : ∀ b ∈ bs, m (1,true) = decode b → WeightedBound B m)
    (h : ∀ ds ∈ extendedResiduals bs tree,
      compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  classical
  by_cases hgood : WeightedBound B m
  · exact hgood
  · have hold := source_branch_sound_e4 tree m hm he (by
      intro ds hds hcompat
      exfalso
      apply hgood
      by_cases hit : extraCheck bs ds = true
      · obtain ⟨b, hb, hbit⟩ := List.any_eq_true.mp hit
        have hp : (fromCodes ds) (1,true) = some (decode b) :=
          of_decide_eq_true hbit
        exact hc b hb (hcompat (1,true) (decode b) hp)
      · apply h ds _ hcompat
        apply List.mem_filter.mpr
        exact ⟨hds, by simp [hit]⟩)
    intro k d hk hd
    exact Nat.le_trans (hold k d hk hd) hB

def nextCodes : List Nat := [12,19,20,23]
def nextResiduals (tree : Tree) : List (Array Nat) :=
  extendedResiduals nextCodes tree

theorem source_branch_sound_next (tree : Tree) (m : Machine)
    (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (h : ∀ ds ∈ nextResiduals tree,
      compatible (fromCodes ds) m → WeightedBound 15310 m) :
    WeightedBound 15310 m := by
  apply source_branch_sound_extend 15310 nextCodes (by decide) tree m hm he _ h
  intro b hb hq
  simp only [nextCodes, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · intro k d hk hd
    have hh := BB6.Agent48E4B12.source_weighted m hm he hq k d hk hd
    omega
  · exact BB6.Agent48E4B19.source_weighted m hm he hq
  · intro k d hk hd
    have hh := BB6.Agent48E4B20.source_weighted m hm he hq k d hk hd
    omega
  · intro k d hk hd
    have hh := BB6.Agent48E4B23.source_weighted m hm he hq k d hk hd
    omega

def remaining := nextResiduals BB6.Agent48Box11Lift.liftedE4

-- Executable census, not an additional logical assumption of the theorem.
#eval do
  let n := remaining.length
  let mass := (remaining.map BB6.Agent48Box11Lift.mass).sum
  IO.println s!"E4 extension residual cylinders={n}, mass={mass}"
  if n != 89092 || mass != 67028500 then
    throw (IO.userError "E4 extension census differs from the accepted predecessor projection")

#print axioms source_branch_sound_extend
#print axioms source_branch_sound_next
end BB6.Agent48Box11E4Extend
