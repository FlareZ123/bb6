import FirstHolePath
import MacroForestPart04
import MacroReverseClock

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent20ExactLeaf
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent8TNFPath
open BB6.RosterMacro

abbrev machine (s : String) : Machine :=
  BB6.CoverageAdapter.toAgent8Machine (BB6.RosterMerge.literal s)

/-- Lightweight form of Agent19's oneHalt_cover_iff: avoid importing the
    entire historical Canonical77 roster just to use a single leaf. -/
theorem leaf_iff (B : Nat) (m : Machine) (s : Slot)
    (hs : m s = none) (ho : ∀ t, t ≠ s → ∃ v, m t = some v) :
    Cover (WeightedBound B) (forgetHaltRows m) ↔ WeightedBound B m := by
  constructor
  · intro h
    have hc := weightedTNFDefaultCompletion_compatible (forgetHaltRows m)
    rw [forgetHaltRows_defaultCompletion] at hc
    exact h.sound m hc
  · intro hb
    apply Cover.leaf
    intro m' hm
    cases he : m' s with
    | none =>
      have heq : m' = m := by
        funext t
        by_cases ht : t = s
        · subst t; exact he.trans hs.symm
        · obtain ⟨v,hv⟩ := ho t ht
          exact (hm t _ (by simp [forgetHaltRows,hv])).trans hv.symm
      rwa [heq]
    | some v =>
      apply weighted_never
      apply all_ordinary_never
      intro t
      by_cases ht : t = s
      · subst t; exact ⟨v,he⟩
      · obtain ⟨w,hw⟩ := ho t ht
        exact ⟨w,hm t _ (by simp [forgetHaltRows,hw])⟩

def OneHalt (m : Machine) (s : Slot) : Prop :=
  ∀ q : Fin 6, ∀ b : Bool, m (q,b) = none ↔ (q,b) = s
instance (m : Machine) (s : Slot) : Decidable (OneHalt m s) := by
  unfold OneHalt
  infer_instance

theorem checked_leaf_iff (B : Nat) (m : Machine) (s : Slot)
    (h : OneHalt m s) : Cover (WeightedBound B) (forgetHaltRows m) ↔ WeightedBound B m := by
  apply leaf_iff B m s
  · exact (h s.1 s.2).mpr (Prod.eta s)
  · intro t ht
    cases he : m t with
    | none => exact False.elim (ht ((h t.1 t.2).mp (by simpa using he)))
    | some v => exact ⟨v,rfl⟩

/-- Source leaf Cover, not an assertion of a known source bound. -/
theorem transfer_leaf (B : Nat) (target source : Machine) (t s : Slot)
    (ht : OneHalt target t) (hs : OneHalt source s)
    (edge : WeightedBound B source → WeightedBound B target)
    (h : Cover (WeightedBound B) (forgetHaltRows source)) :
    Cover (WeightedBound B) (forgetHaltRows target) :=
  (checked_leaf_iff B target t ht).mpr (edge ((checked_leaf_iff B source s hs).mp h))

def literal (xs : List Transition) : Machine :=
  fun s => xs[2*s.1.val + (if s.2 then 1 else 0)]?.getD none

def P1 : Machine := literal [some ⟨true,true,1⟩, some ⟨true,true,3⟩, some ⟨false,false,2⟩, some ⟨true,true,0⟩, some ⟨true,false,0⟩, some ⟨true,false,2⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨true,true,5⟩, some ⟨false,false,3⟩, none, some ⟨false,true,4⟩]
def Sheep : Machine := literal [some ⟨true,true,1⟩, some ⟨true,false,0⟩, some ⟨false,false,2⟩, some ⟨false,true,2⟩, some ⟨true,false,4⟩, some ⟨true,true,3⟩, some ⟨true,true,4⟩, some ⟨true,true,2⟩, some ⟨true,false,5⟩, some ⟨false,false,0⟩, none, some ⟨true,false,4⟩]

def p1Sibling : Machine :=
  literal [some ⟨true,true,1⟩, some ⟨true,true,3⟩,
    some ⟨false,false,2⟩, some ⟨false,false,0⟩,
    some ⟨true,false,0⟩, some ⟨true,false,2⟩,
    some ⟨true,true,0⟩, some ⟨true,false,4⟩,
    some ⟨true,true,5⟩, some ⟨false,false,3⟩, none, some ⟨false,true,4⟩]

def sheep139 : Machine :=
  literal [some ⟨true,true,1⟩, some ⟨true,false,0⟩,
    some ⟨true,true,2⟩, some ⟨false,true,4⟩,
    some ⟨true,false,3⟩, some ⟨false,false,0⟩,
    none, some ⟨true,false,2⟩,
    some ⟨true,false,2⟩, some ⟨true,true,5⟩,
    some ⟨true,true,2⟩, some ⟨true,true,4⟩]

theorem p1_eq : machine G112_0_3.cert.first = P1 := by
  funext s
  rcases s with ⟨q,b⟩
  revert q b
  decide

theorem p1Sibling_eq : machine G112_0_3.cert.second = p1Sibling := by
  funext s
  rcases s with ⟨q,b⟩
  revert q b
  decide

theorem sheep_eq : machine G103_1_0.cert.second = Sheep := by
  funext s
  rcases s with ⟨q,b⟩
  revert q b
  decide

theorem sheep139_eq : machine G103_1_0.cert.first = sheep139 := by
  funext s
  rcases s with ⟨q,b⟩
  revert q b
  decide

def p1Sibling_schedule : List (Nat × Slot) :=
  [(1,(1,false)),(2,(2,true)),(3,(2,false)),(5,(1,true)),(6,(0,true)),
   (7,(3,false)),(23,(3,true)),(24,(4,true)),(44,(4,false)),(45,(5,true))]
def sheep139_schedule : List (Nat × Slot) :=
  [(1,(1,false)),(2,(2,false)),(3,(3,true)),(4,(2,true)),(8,(0,true)),
   (11,(1,true)),(12,(4,true)),(13,(5,false)),(34,(5,true)),(92,(4,false))]

theorem p1Sibling_path : FirstHolePath (forgetHaltRows p1Sibling) 6 :=
  checked_from_root _ p1Sibling_schedule (by decide)
theorem sheep139_path : FirstHolePath (forgetHaltRows sheep139) 6 :=
  checked_from_root _ sheep139_schedule (by decide)

theorem p1_from_sibling (B : Nat)
    (h : Cover (WeightedBound B) (forgetHaltRows p1Sibling)) :
    Cover (WeightedBound B) (forgetHaltRows P1) := by
  apply transfer_leaf B P1 p1Sibling (5,false) (5,false) (by decide) (by decide) _ h
  intro hb
  rw [← p1_eq]
  apply G112_0_3.WeightedTransfer B
  change WeightedBound B (machine G112_0_3.cert.second)
  rwa [p1Sibling_eq]

theorem sheep139_from_sheep (B : Nat)
    (h : Cover (WeightedBound B) (forgetHaltRows Sheep)) :
    Cover (WeightedBound B) (forgetHaltRows sheep139) := by
  apply transfer_leaf B sheep139 Sheep (3,false) (5,false) (by decide) (by decide) _ h
  intro hb
  rw [← sheep139_eq]
  apply G103_1_0.WeightedTransfer B
  change WeightedBound B (machine G103_1_0.cert.second)
  rwa [sheep_eq]

/-- Both directions at the unweighted decision level, independent of B. -/
theorem machine_halts_iff (c : Certificate) (h : RulesCheck c)
    (d₁ d₂ : Nat) (hr : RootCheck c d₁ d₂) :
    (∃ k, HaltsAfter (machine c.first) k) ↔
    (∃ k, HaltsAfter (machine c.second) k) := by
  have hh := certificate_halts_iff c h d₁ d₂ hr
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨n,hn⟩ := hh.mp ⟨k+1,
      (BB6.CoverageAdapter.halts_agree (BB6.RosterMerge.literal c.first) k).mpr hk⟩
    cases n with
    | zero => have dead := hn.1; simp [BB6.Coverage.run] at dead
    | succ n =>
      exact ⟨n,(BB6.CoverageAdapter.halts_agree (BB6.RosterMerge.literal c.second) n).mp hn⟩
  · rintro ⟨k,hk⟩
    obtain ⟨n,hn⟩ := hh.mpr ⟨k+1,
      (BB6.CoverageAdapter.halts_agree (BB6.RosterMerge.literal c.second) k).mpr hk⟩
    cases n with
    | zero => have dead := hn.1; simp [BB6.Coverage.run] at dead
    | succ n =>
      exact ⟨n,(BB6.CoverageAdapter.halts_agree (BB6.RosterMerge.literal c.first) n).mp hn⟩

theorem p1_decision_iff :
    (∃ k, HaltsAfter P1 k) ↔ (∃ k, HaltsAfter p1Sibling k) := by
  rw [← p1_eq, ← p1Sibling_eq]
  exact machine_halts_iff _ G112_0_3.rules 0 0 G112_0_3.root

theorem sheep_decision_iff :
    (∃ k, HaltsAfter sheep139 k) ↔ (∃ k, HaltsAfter Sheep k) := by
  rw [← sheep139_eq, ← sheep_eq]
  exact machine_halts_iff _ G103_1_0.rules 0 0 G103_1_0.root

#print axioms p1Sibling_path
#print axioms sheep139_path
#print axioms p1_from_sibling
#print axioms sheep139_from_sheep
#print axioms p1_decision_iff
#print axioms sheep_decision_iff
end BB6.Agent20ExactLeaf
