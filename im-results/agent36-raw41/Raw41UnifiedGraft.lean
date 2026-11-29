import Raw41NewSixteenGraft
import Raw41BoundarySixGraft
import Raw41LC0RAClosed
import Raw41LB0LCClosed
import Raw41LD0LCClosed
import Raw41LB0RBClosed
import Raw41LC1LBClosed
import Raw41LC0LBClosed
import Raw41LB1RBClosed
import Raw41RB0RCClosed
import Raw41LB1LBClosed

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent47Raw41
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31FourHoleRoster BB6.Agent50TNFPilot

/-- The combined cut starts at the already accepted sixteen-bank complement. -/
def afterBoundaryOnSixteen := removeBoundarySix afterNewSixteen

def namedNine : List PartialMachine :=
  [Raw41LC0RA_p, Raw41LB0LC_p, Raw41LD0LC_p, Raw41LB0RB_p, Raw41LC1LB_p, Raw41LC0LB_p, Raw41LB1RB_p, Raw41RB0RC_p, Raw41LB1LB_p]

def removeLocalBank (ps : List PartialMachine) (xs : List (List Move × PartialMachine)) :=
  xs.filter fun e => !(ps.any fun p => sameTable e.2 p)

theorem removeLocalBank_sound (B : Nat) (m : Machine)
    (ps : List PartialMachine) (xs : List (List Move × PartialMachine))
    (hp : ∀ p ∈ ps, ∀ m, TNFQuotientCompatible p m → WeightedBound B m)
    (h : WeightedBound B m ∨ ∃ e ∈ xs, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ removeLocalBank ps xs, TNFQuotientCompatible e.2 m := by
  rcases h with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · cases ht : ps.any (fun p => sameTable e.2 p) with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [ht]⟩,hq⟩
    | true =>
      obtain ⟨p,hm,hmatch⟩ := List.any_eq_true.mp ht
      exact Or.inl (hp p hm m ((sameTable_sound hmatch) ▸ hq))

theorem namedNine_bound : ∀ p ∈ namedNine, ∀ m, TNFQuotientCompatible p m → WeightedBound 1500 m := by
  intro p hp
  simp only [namedNine,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun m hm k d hk hd => Nat.le_trans (Raw41LC0RA_bound m hm k d hk hd) (by decide)
  · exact fun m hm k d hk hd => Nat.le_trans (Raw41LB0LC_bound m hm k d hk hd) (by decide)
  · exact fun m hm k d hk hd => Nat.le_trans (Raw41LD0LC_bound m hm k d hk hd) (by decide)
  · exact fun m hm k d hk hd => Nat.le_trans (Raw41LB0RB_bound m hm k d hk hd) (by decide)
  · exact fun m hm k d hk hd => Nat.le_trans (Raw41LC1LB_bound m hm k d hk hd) (by decide)
  · exact fun m hm k d hk hd => Nat.le_trans (Raw41LC0LB_bound m hm k d hk hd) (by decide)
  · exact fun m hm k d hk hd => Nat.le_trans (Raw41LB1RB_bound m hm k d hk hd) (by decide)
  · exact fun m hm k d hk hd => Nat.le_trans (Raw41RB0RC_bound m hm k d hk hd) (by decide)
  · exact fun m hm k d hk hd => Nat.le_trans (Raw41LB1LB_bound m hm k d hk hd) (by decide)

def unifiedRemaining := removeLocalBank namedNine afterBoundaryOnSixteen

theorem boundary_in_sixteen :
    ([Raw41New049_p, Raw41New054_p, Raw41New055_p, Raw41New094_p, Raw41New096_p, Raw41New112_p] : List PartialMachine).all
      (fun p => decide ((afterNewSixteen.filter fun e => sameTable e.2 p).length = 1)) = true := by decide +kernel

theorem boundary_on_sixteen_count : afterBoundaryOnSixteen.length = 131 := by decide +kernel

theorem named_in_boundary :
    namedNine.all (fun p => decide ((afterBoundaryOnSixteen.filter fun e => sameTable e.2 p).length = 1)) = true := by decide +kernel

theorem unified_count : unifiedRemaining.length = 122 := by decide +kernel

/-- Fixed-width base-26 key, independent of enumeration order. -/
def unifiedTableKey (p : PartialMachine) : Nat :=
  ((([0,1,2,3,4,5] : List (Fin 6))).flatMap fun q => [p (q,false),p (q,true)]).foldl
    (fun a tr => 26*a + (match tr with
      | none => 0
      | some none => 1
      | some (some mv) => 2+12*mv.write.toNat+6*mv.right.toNat+mv.next.val)) 0

/-- Exact reference key census. No sort implementation is needed by the kernel:
each of the 122 distinct expected literal keys must occur exactly once. Together
with unified_count this exhausts the roster. -/
def expectedUnifiedKeys : List Nat := [
  77621317290998624, 77621526118063200, 77622779080450656, 77623614388708960, 77624032042838112,
  77625285005225568, 77761442104823776, 77761443958318432, 77761445193981536, 77761445811813088,
  77761446429644640, 77761447665307744, 77903860309369952, 77904695617628256, 77905113271757408,
  77905739752951136, 77906366234144864, 77907619196532320, 78043774442637224, 78043774442637900,
  78043774442638576, 78043774442639252, 78043774442639928, 78043774442640604, 78043774442641280,
  78043774442643984, 78043774442644660, 78043774442645336, 78043774442646012, 78043774442646688,
  78043774442648040, 78043774442648716, 78043774442649392, 78043774442650068, 78043774442652096,
  78043774442652772, 78468528691983456, 78469781654370912, 78471034616758368, 78472287579145824,
  78608444678744032, 78608446532238688, 78608448385733344, 78608450239228000, 78890777016559508,
  78890777016560184, 78890777016560860, 78890777016562888, 78890777016564240, 78890777016564916,
  78890777016565592, 78890777016566268, 78890777016568296, 78890777016568972, 78890777016571676,
  78890777016572352, 78890777016573028, 79173946516121184, 79174364170250336, 79175199478508640,
  79175617132637792, 79176243613831520, 79176452440896096, 79176870095025248, 79177705403283552,
  79178123057412704, 79314695957645408, 79315531265903712, 79316784228291168, 79317201882420320,
  79317410709484896, 79318037190678624, 79319290153066080, 79455446325916960, 79455447252664288,
  79455449106158944, 79455449723990496, 79455450959653600, 79455452813148256, 79737779590477736,
  79737779590478412, 79737779590479088, 79737779590479764, 79737779590480440, 79737779590481116,
  79737779590481792, 79737779590482468, 79737779590483144, 79737779590485172, 79737779590485848,
  79737779590486524, 79737779590488552, 79737779590489228, 79737779590490580, 79737779590491256,
  79737779590492608, 79737779590493284, 80162533839823968, 80163786802211424, 80164413283405152,
  80165039764598880, 80166292726986336, 80302449826584544, 80302451680079200, 80302453533573856,
  80302455387068512, 80584782164397992, 80584782164398668, 80584782164399344, 80584782164400696,
  80584782164401372, 80584782164403400, 80584782164404752, 80584782164405428, 80584782164406780,
  80584782164407456, 80584782164408132, 80584782164408808, 80584782164409484, 80584782164412188,
  80584782164412864, 80584782164413540]

def actualUnifiedKeys : List Nat :=
  unifiedRemaining.map fun e => unifiedTableKey e.2

theorem expected_key_count : expectedUnifiedKeys.length = 122 := by decide +kernel

theorem expected_keys_unique : expectedUnifiedKeys.Nodup := by decide +kernel

theorem unified_key_census :
    expectedUnifiedKeys.all
      (fun k => (actualUnifiedKeys.filter fun a => a == k).length == 1) = true := by decide +kernel

theorem unified_sound : ∀ m, TNFQuotientCompatible parent m →
    WeightedBound 1500 m ∨ ∃ e ∈ unifiedRemaining, TNFQuotientCompatible e.2 m := by
  intro m hm
  exact removeLocalBank_sound 1500 m namedNine afterBoundaryOnSixteen namedNine_bound
    (removeBoundarySix_sound 1500 (by decide) m afterNewSixteen (afterNewSixteen_sound m hm))

/-- Direct local parent adapter: no obsolete global roster replay. -/
theorem raw41_cover_from_122 (B : Nat) (hB : 1500 ≤ B)
    (hLeaves : ∀ e ∈ unifiedRemaining, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) parent := by
  refine Cover.leaf _ ?_
  intro m hm
  rcases unified_sound m (compatible_quotient hm) with hb | ⟨entry,hmem,e,he,hc⟩
  · exact fun k d hk hd => Nat.le_trans (hb k d hk hd) hB
  · exact weighted_rename_back B e m he (firstOne_terminal parent parent_root m hm)
      ((hLeaves entry hmem).sound _ hc)

#check raw41_cover_from_122
#print axioms removeLocalBank_sound
#print axioms namedNine_bound
#print axioms boundary_in_sixteen
#print axioms boundary_on_sixteen_count
#print axioms named_in_boundary
#print axioms unified_count
#print axioms expected_key_count
#print axioms expected_keys_unique
#print axioms unified_key_census
#print axioms unified_sound
#print axioms raw41_cover_from_122
end BB6.Agent47Raw41
