import Raw54OneRDBankAudit

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent8Raw54.OneRDGraft
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent50TNFPilot BB6.Agent8TNFPath
open BB6.Agent8Raw54.OneRDBankAudit

/-- Lift a certified bound without replaying the underlying machine. -/
theorem liftCover {p : PartialMachine} {a b : Nat} (h : a ≤ b)
    (c : Cover (WeightedBound a) p) : Cover (WeightedBound b) p :=
  Cover.leaf p (fun m hm k d hk hd => Nat.le_trans (c.sound m hm k d hk hd) h)

/-- Exact equality of the twelve slots is the sole external proof intake rule. -/
theorem transportCover {p q : PartialMachine} {a b : Nat} (h : a ≤ b)
    (he : tableOK p q = true) (c : Cover (WeightedBound a) q) :
    Cover (WeightedBound b) p := by
  rw [tableOK_sound p q he]
  exact liftCover h c

/-- A first-hole split can consume children at a larger uniform score, while
    retaining the already-checked local halt weight. No combined audit term or
    repeated replay of already certified children is required. -/
theorem splitAt {p : PartialMachine} {a b n : Nat} {s : Slot}
    (hab : a ≤ b) (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hquery : queryOK a p n s = true)
    (kids : ∀ mv : Move, Cover (WeightedBound b) (refine p s (some mv))) :
    Cover (WeightedBound b) p := by
  apply Cover.leaf
  intro m hm
  obtain ⟨hread,hhole,hw⟩ := queryOK_sound hquery
  cases ht : m s with
  | none =>
    cases hr : knownRun p n with
    | none => simp [hr] at hread
    | some c =>
      have hs : readSlot c = s := by simpa [hr] using hread
      have hc : compatible (refine p s none) m := by
        simpa [ht] using compatible_refine p m s hm
      have hbound := first_hole_weighted_halt a p n c hf hr
        (by simpa [hs] using hhole)
        (by simpa [hs] using weightOK_sound p s n a hw) m
        (by simpa [hs] using hc)
      intro k d hk hd
      exact Nat.le_trans (hbound k d hk hd) hab
  | some mv =>
    have hc : compatible (refine p s (some mv)) m := by
      simpa [ht] using compatible_refine p m s hm
    exact (kids mv).sound m hc

/-- Every value, including assigned halt versus unassigned, is distinguished. -/
def key (p : PartialMachine) : List (Option Transition) :=
  [p (0,false),p (0,true),p (1,false),p (1,true),p (2,false),p (2,true),
   p (3,false),p (3,true),p (4,false),p (4,true),p (5,false),p (5,true)]

def fromKey (xs : List (Option Transition)) : PartialMachine := fun s =>
  xs[2*s.1.val+s.2.toNat]?.getD none

@[simp] theorem fromKey_key (p : PartialMachine) : fromKey (key p) = p := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem key_injective : Function.Injective key := by
  intro p q h
  simpa only [fromKey_key] using congrArg fromKey h

/-- Kernel-checkable exact residual table keys, independent of expensive
    tape and FAR replay. Their order and multiplicity are retained. -/
def residualKeys (p : PartialMachine) (t : BankAudit) : List (List (Option Transition)) :=
  (bankResiduals p t).map (fun e => key e.2)

/-- This general closure consumes a previously accepted audit at its old
    score. Each unresolved table has a checked key in the new proof bank.
    It does not require any replay of a closed audit node at the new score. -/
theorem closeAtKeys {p : PartialMachine} {a b : Nat} {bank : List FarSpec}
    {t : BankAudit} {ks : List (List (Option Transition))}
    (hab : a ≤ b) (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p) (hc : bankCheck bank a p t = true)
    (hkeys : ∀ k ∈ residualKeys p t, k ∈ ks)
    (hres : ∀ k ∈ ks, Cover (WeightedBound b) (fromKey k)) :
    Cover (WeightedBound b) p := by
  apply Cover.leaf
  intro m hm
  rcases bankSound bank a p t hf hno hc m hm with h | ⟨e,he,hem⟩
  · intro k d hk hd
    exact Nat.le_trans (h k d hk hd) hab
  · have hk : key e.2 ∈ ks := hkeys _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    have cv := hres _ hk
    rw [fromKey_key] at cv
    exact cv.sound m hem

/-- The zero-residual case is especially cheap to reuse. -/
theorem closeAtEmpty {p : PartialMachine} {a b : Nat} {bank : List FarSpec}
    {t : BankAudit} (hab : a ≤ b)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p) (hc : bankCheck bank a p t = true)
    (hn : (bankResiduals p t).length = 0) : Cover (WeightedBound b) p := by
  apply liftCover hab
  apply bankClose bank a p t hf hno hc
  intro e he
  rw [List.length_eq_zero_iff.mp hn] at he
  simp at he

/-- A proof bank is a list of exact keys, with no trust in its discovery order. -/
def CoveredKeys (B : Nat) (ks : List (List (Option Transition))) : Prop :=
  ∀ k ∈ ks, Cover (WeightedBound B) (fromKey k)

theorem emptyCovered (B : Nat) : CoveredKeys B [] := by
  intro k hk
  simp at hk

theorem consCovered {B : Nat} {p : PartialMachine} {ks : List (List (Option Transition))}
    (h : Cover (WeightedBound B) p) (tail : CoveredKeys B ks) :
    CoveredKeys B (key p :: ks) := by
  intro k hk
  rcases List.mem_cons.mp hk with he | ht
  · subst k
    simpa only [fromKey_key] using h
  · exact tail k ht

theorem appendCovered {B : Nat} {xs ys : List (List (Option Transition))}
    (hx : CoveredKeys B xs) (hy : CoveredKeys B ys) :
    CoveredKeys B (xs ++ ys) := by
  intro k hk
  rcases List.mem_append.mp hk with h | h
  · exact hx k h
  · exact hy k h

/-- A roster key equality may be checked separately from certificate replay. -/
theorem subsetCovered {B : Nat} {xs ys : List (List (Option Transition))}
    (hs : ∀ k ∈ xs, k ∈ ys) (hy : CoveredKeys B ys) : CoveredKeys B xs :=
  fun k hk => hy k (hs k hk)

#print axioms liftCover
#print axioms transportCover
#print axioms splitAt
#print axioms fromKey_key
#print axioms key_injective
#print axioms closeAtKeys
#print axioms closeAtEmpty
#print axioms consCovered
#print axioms appendCovered
#print axioms subsetCovered
end BB6.Agent8Raw54.OneRDGraft
