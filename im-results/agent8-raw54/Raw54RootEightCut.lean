import Raw54GliderLeaves
import Raw54RootCompose
import Raw54OneRDGraft
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent47PartialAudit
open BB6Coverage.Agent10ZipAudit

/-- The twelve Raw54 E1 child moves not in the four automatic cycles or
    the eight independently source-certified children. -/
def rootRemaining12 : List Move :=
  [⟨false,false,0⟩, ⟨true,false,0⟩, ⟨true,true,0⟩,
   ⟨false,false,1⟩, ⟨true,false,1⟩, ⟨true,true,1⟩,
   ⟨true,false,2⟩,
   ⟨true,true,3⟩,
   ⟨true,false,4⟩,
   ⟨false,false,5⟩, ⟨true,false,5⟩, ⟨true,true,5⟩]

theorem rootRemaining12_length : rootRemaining12.length = 12 := by decide

/-- This logical cut assumes the eight child bounds and exactly twelve
    additional covers. The consuming source bridge must supply all eight
    certified children; the twelve residual premises remain open. -/
theorem root_cover_of_eight_and_remaining12
    (h0LE : ∀ m, compatible (rootChild ⟨false,false,4⟩) m → WeightedBound 39447 m)
    (h0RA : ∀ m, compatible (rootChild ⟨false,true,0⟩) m → WeightedBound 39447 m)
    (h0RB : ∀ m, compatible (rootChild ⟨false,true,1⟩) m → WeightedBound 39447 m)
    (h0RC : ∀ m, compatible (rootChild ⟨false,true,2⟩) m → WeightedBound 39447 m)
    (h0RE : ∀ m, compatible (rootChild ⟨false,true,4⟩) m → WeightedBound 39447 m)
    (h0RF : ∀ m, compatible (rootChild ⟨false,true,5⟩) m → WeightedBound 39447 m)
    (h1RC : ∀ m, compatible (rootChild ⟨true,true,2⟩) m → WeightedBound 39447 m)
    (h1RE : ∀ m, compatible (rootChild ⟨true,true,4⟩) m → WeightedBound 39447 m)
    (hRemaining : ∀ mv, mv ∈ rootRemaining12 →
       ∀ m, compatible (rootChild mv) m → WeightedBound 39447 m) :
    ∀ m, compatible raw54 m → WeightedBound 39447 m := by
  apply root_cover_of_open_children 39447 (by decide)
  intro mv hnc
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  all_goals first
    | exact h0LE
    | exact h0RA
    | exact h0RB
    | exact h0RC
    | exact h0RE
    | exact h0RF
    | exact h1RC
    | exact h1RE
    | exact hRemaining _ (by decide)
    | simp [rootCycle] at hnc


/-- Monotonicity for the function-shaped child premises used by the root cut. -/
private theorem liftWeightedBound {p : PartialMachine} {a b : Nat}
    (h : a ≤ b)
    (c : ∀ m, compatible p m → WeightedBound a m) :
    ∀ m, compatible p m → WeightedBound b m := by
  intro m hm k d hk hd
  exact Nat.le_trans (c m hm k d hk hd) h

/-- The same eight certified children can be lifted to any larger common
    bound, while the twelve residual child covers are supplied at that bound.
    This is the reusable interface for integrating 100000-bound child
    certificates into the Raw54 root cut. -/
theorem root_cover_of_eight_and_remaining12_at
    (B : Nat) (hB : 39447 ≤ B)
    (h0LE : ∀ m, compatible (rootChild ⟨false,false,4⟩) m → WeightedBound 39447 m)
    (h0RA : ∀ m, compatible (rootChild ⟨false,true,0⟩) m → WeightedBound 39447 m)
    (h0RB : ∀ m, compatible (rootChild ⟨false,true,1⟩) m → WeightedBound 39447 m)
    (h0RC : ∀ m, compatible (rootChild ⟨false,true,2⟩) m → WeightedBound 39447 m)
    (h0RE : ∀ m, compatible (rootChild ⟨false,true,4⟩) m → WeightedBound 39447 m)
    (h0RF : ∀ m, compatible (rootChild ⟨false,true,5⟩) m → WeightedBound 39447 m)
    (h1RC : ∀ m, compatible (rootChild ⟨true,true,2⟩) m → WeightedBound 39447 m)
    (h1RE : ∀ m, compatible (rootChild ⟨true,true,4⟩) m → WeightedBound 39447 m)
    (hRemaining : ∀ mv, mv ∈ rootRemaining12 →
       ∀ m, compatible (rootChild mv) m → WeightedBound B m) :
    ∀ m, compatible raw54 m → WeightedBound B m := by
  apply root_cover_of_open_children B (by omega)
  intro mv hnc
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  all_goals first
    | exact liftWeightedBound hB h0LE
    | exact liftWeightedBound hB h0RA
    | exact liftWeightedBound hB h0RB
    | exact liftWeightedBound hB h0RC
    | exact liftWeightedBound hB h0RE
    | exact liftWeightedBound hB h0RF
    | exact liftWeightedBound hB h1RC
    | exact liftWeightedBound hB h1RE
    | exact hRemaining _ (by decide)
    | simp [rootCycle] at hnc

#print axioms root_cover_of_eight_and_remaining12_at

#print axioms rootRemaining12_length
#print axioms root_cover_of_eight_and_remaining12
open BB6.Agent8Raw54.OneRDGraft

/-- The ten remaining open Raw54 root children after E1=0LB and E1=1RB
    are supplied by exact child Covers. -/
def rootRemaining10 : List Move :=
  [⟨false,false,0⟩, ⟨true,false,0⟩, ⟨true,true,0⟩,
   ⟨true,false,1⟩,
   ⟨true,false,2⟩,
   ⟨true,true,3⟩,
   ⟨true,false,4⟩,
   ⟨false,false,5⟩, ⟨true,false,5⟩, ⟨true,true,5⟩]

theorem rootRemaining10_length : rootRemaining10.length = 10 := by decide

theorem rootRemaining12_cases (mv : Move) (hm : mv ∈ rootRemaining12) :
    mv = ⟨false,false,1⟩ ∨ mv = ⟨true,true,1⟩ ∨ mv ∈ rootRemaining10 := by
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r <;> simp [rootRemaining12, rootRemaining10] at hm ⊢

/-- The Raw54 root cut with the E1=0LB and E1=1RB child Covers consumed.
    The remaining conditional frontier has ten, rather than twelve, children.
    The 0LB input is the 2,000,000-bound child; 1RB is lifted from 100,000. -/
theorem root_cover_of_eight_and_remaining10_at
    (B : Nat) (hB : 2000000 ≤ B)
    (h0LE : ∀ m, compatible (rootChild ⟨false,false,4⟩) m → WeightedBound 39447 m)
    (h0RA : ∀ m, compatible (rootChild ⟨false,true,0⟩) m → WeightedBound 39447 m)
    (h0RB : ∀ m, compatible (rootChild ⟨false,true,1⟩) m → WeightedBound 39447 m)
    (h0RC : ∀ m, compatible (rootChild ⟨false,true,2⟩) m → WeightedBound 39447 m)
    (h0RE : ∀ m, compatible (rootChild ⟨false,true,4⟩) m → WeightedBound 39447 m)
    (h0RF : ∀ m, compatible (rootChild ⟨false,true,5⟩) m → WeightedBound 39447 m)
    (h1RC : ∀ m, compatible (rootChild ⟨true,true,2⟩) m → WeightedBound 39447 m)
    (h1RE : ∀ m, compatible (rootChild ⟨true,true,4⟩) m → WeightedBound 39447 m)
    (h0LB : Cover (WeightedBound 2000000) (rootChild ⟨false,false,1⟩))
    (h1RB : Cover (WeightedBound 100000) (rootChild ⟨true,true,1⟩))
    (hRemaining : ∀ mv, mv ∈ rootRemaining10 →
       ∀ m, compatible (rootChild mv) m → WeightedBound B m) :
    ∀ m, compatible raw54 m → WeightedBound B m := by
  have h0LB' : Cover (WeightedBound B) (rootChild ⟨false,false,1⟩) :=
    liftCover (by omega) h0LB
  have h1RB' : Cover (WeightedBound B) (rootChild ⟨true,true,1⟩) :=
    liftCover (by omega) h1RB
  apply root_cover_of_eight_and_remaining12_at B (by omega)
    h0LE h0RA h0RB h0RC h0RE h0RF h1RC h1RE
  intro mv hmv m hm
  rcases rootRemaining12_cases mv hmv with h | h | h
  · cases h
    exact h0LB'.sound m hm
  · cases h
    exact h1RB'.sound m hm
  · exact hRemaining mv h m hm

#print axioms rootRemaining10_length
#print axioms rootRemaining12_cases
#print axioms root_cover_of_eight_and_remaining10_at

/-- The nine root children still open after the 0LB, 1RB, and 1LC Covers. -/
def rootRemaining9 : List Move :=
  [⟨false,false,0⟩, ⟨true,false,0⟩, ⟨true,true,0⟩,
   ⟨true,false,1⟩,
   ⟨true,true,3⟩,
   ⟨true,false,4⟩,
   ⟨false,false,5⟩, ⟨true,false,5⟩, ⟨true,true,5⟩]

theorem rootRemaining9_length : rootRemaining9.length = 9 := by decide

theorem rootRemaining10_cases (mv : Move) (hm : mv ∈ rootRemaining10) :
    mv = ⟨true,false,2⟩ ∨ mv ∈ rootRemaining9 := by
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r <;> simp [rootRemaining10, rootRemaining9] at hm ⊢

/-- Consume 0LB, 1RB, and 1LC, leaving nine explicit root children. -/
theorem root_cover_of_eight_and_remaining9_at
    (B : Nat) (hB : 2000000 ≤ B)
    (h0LE : ∀ m, compatible (rootChild ⟨false,false,4⟩) m → WeightedBound 39447 m)
    (h0RA : ∀ m, compatible (rootChild ⟨false,true,0⟩) m → WeightedBound 39447 m)
    (h0RB : ∀ m, compatible (rootChild ⟨false,true,1⟩) m → WeightedBound 39447 m)
    (h0RC : ∀ m, compatible (rootChild ⟨false,true,2⟩) m → WeightedBound 39447 m)
    (h0RE : ∀ m, compatible (rootChild ⟨false,true,4⟩) m → WeightedBound 39447 m)
    (h0RF : ∀ m, compatible (rootChild ⟨false,true,5⟩) m → WeightedBound 39447 m)
    (h1RC : ∀ m, compatible (rootChild ⟨true,true,2⟩) m → WeightedBound 39447 m)
    (h1RE : ∀ m, compatible (rootChild ⟨true,true,4⟩) m → WeightedBound 39447 m)
    (h0LB : Cover (WeightedBound 2000000) (rootChild ⟨false,false,1⟩))
    (h1RB : Cover (WeightedBound 100000) (rootChild ⟨true,true,1⟩))
    (h1LC : Cover (WeightedBound 100000) (rootChild ⟨true,false,2⟩))
    (hRemaining : ∀ mv, mv ∈ rootRemaining9 →
       ∀ m, compatible (rootChild mv) m → WeightedBound B m) :
    ∀ m, compatible raw54 m → WeightedBound B m := by
  have h1LC' : Cover (WeightedBound B) (rootChild ⟨true,false,2⟩) :=
    liftCover (by omega) h1LC
  apply root_cover_of_eight_and_remaining10_at B hB
    h0LE h0RA h0RB h0RC h0RE h0RF h1RC h1RE h0LB h1RB
  intro mv hmv m hm
  rcases rootRemaining10_cases mv hmv with h | h
  · cases h
    exact h1LC'.sound m hm
  · exact hRemaining mv h m hm

#print axioms rootRemaining9_length
#print axioms rootRemaining10_cases
#print axioms root_cover_of_eight_and_remaining9_at

/-- The eight root children still open after the 0LB, 1RB, 1LC, and 1RD Covers. -/
def rootRemaining8 : List Move :=
  [⟨false,false,0⟩, ⟨true,false,0⟩, ⟨true,true,0⟩,
   ⟨true,false,1⟩,
   ⟨true,false,4⟩,
   ⟨false,false,5⟩, ⟨true,false,5⟩, ⟨true,true,5⟩]

theorem rootRemaining8_length : rootRemaining8.length = 8 := by decide

theorem rootRemaining9_cases (mv : Move) (hm : mv ∈ rootRemaining9) :
    mv = ⟨true,true,3⟩ ∨ mv ∈ rootRemaining8 := by
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r <;> simp [rootRemaining9, rootRemaining8] at hm ⊢

/-- Consume 0LB, 1RB, 1LC, and 1RD, leaving eight explicit root children. -/
theorem root_cover_of_eight_and_remaining8_at
    (B : Nat) (hB : 2000000 ≤ B)
    (h0LE : ∀ m, compatible (rootChild ⟨false,false,4⟩) m → WeightedBound 39447 m)
    (h0RA : ∀ m, compatible (rootChild ⟨false,true,0⟩) m → WeightedBound 39447 m)
    (h0RB : ∀ m, compatible (rootChild ⟨false,true,1⟩) m → WeightedBound 39447 m)
    (h0RC : ∀ m, compatible (rootChild ⟨false,true,2⟩) m → WeightedBound 39447 m)
    (h0RE : ∀ m, compatible (rootChild ⟨false,true,4⟩) m → WeightedBound 39447 m)
    (h0RF : ∀ m, compatible (rootChild ⟨false,true,5⟩) m → WeightedBound 39447 m)
    (h1RC : ∀ m, compatible (rootChild ⟨true,true,2⟩) m → WeightedBound 39447 m)
    (h1RE : ∀ m, compatible (rootChild ⟨true,true,4⟩) m → WeightedBound 39447 m)
    (h0LB : Cover (WeightedBound 2000000) (rootChild ⟨false,false,1⟩))
    (h1RB : Cover (WeightedBound 100000) (rootChild ⟨true,true,1⟩))
    (h1LC : Cover (WeightedBound 100000) (rootChild ⟨true,false,2⟩))
    (h1RD : Cover (WeightedBound 100000) (rootChild ⟨true,true,3⟩))
    (hRemaining : ∀ mv, mv ∈ rootRemaining8 →
       ∀ m, compatible (rootChild mv) m → WeightedBound B m) :
    ∀ m, compatible raw54 m → WeightedBound B m := by
  have h1RD' : Cover (WeightedBound B) (rootChild ⟨true,true,3⟩) :=
    liftCover (by omega) h1RD
  apply root_cover_of_eight_and_remaining9_at B hB
    h0LE h0RA h0RB h0RC h0RE h0RF h1RC h1RE h0LB h1RB h1LC
  intro mv hmv m hm
  rcases rootRemaining9_cases mv hmv with h | h
  · cases h
    exact h1RD'.sound m hm
  · exact hRemaining mv h m hm

#print axioms rootRemaining8_length
#print axioms rootRemaining9_cases
#print axioms root_cover_of_eight_and_remaining8_at
end BB6.Agent8Raw54
