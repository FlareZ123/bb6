import Raw40TenFamilyE0SeventeenLFCount
import Raw40A0LEE01LCExact
import Raw40E1ThirtyEight

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent19Raw40.E0E1Joint
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

/-- One further exact E0 child, with no community-exhaustiveness assumption. -/
def prune1LC (frontier : List (List Move × PartialMachine)) :=
  BB6.Agent19FrontierPrune.prune E0Four.equalTable [Raw40A0LEE01LC.p] frontier

theorem prune1LC_sound (B : Nat) (hB : 15107 ≤ B)
    (frontier : List (List Move × PartialMachine)) (m : Machine)
    (h : WeightedBound B m ∨ ∃ e ∈ frontier, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ prune1LC frontier, TNFQuotientCompatible e.2 m := by
  apply BB6.Agent19FrontierPrune.sound E0Four.equalTable E0Four.equalTable_sound
    [Raw40A0LEE01LC.p] TNFQuotientCompatible (WeightedBound B) ?_ frontier m h
  intro p hp m hm
  have hp' : p = Raw40A0LEE01LC.p := by simpa using hp
  subst p
  intro n d hn hd
  exact Nat.le_trans (Raw40A0LEE01LC.all_quotient m hm n d hn hd) hB

def afterE0 (frontier : List (List Move × PartialMachine)) :=
  prune1LC (E0SeventeenLF.prune frontier)

def afterAll (frontier : List (List Move × PartialMachine)) :=
  BB6.Agent42Raw40E1TwentyCount.pruneExtra
    (BB6.Agent42Raw40E1EighteenCount.prune (afterE0 frontier))

def remaining : List (List Move × PartialMachine) :=
  afterAll BB6.Agent42Raw40TenFamilyCount.remaining

theorem count : remaining.length = 18 := by decide

theorem prune_sound (B : Nat) (hB : 41678 ≤ B)
    (frontier : List (List Move × PartialMachine)) (m : Machine)
    (h : WeightedBound B m ∨ ∃ e ∈ frontier, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ afterAll frontier, TNFQuotientCompatible e.2 m := by
  have h0 := E0SeventeenLF.prune_sound B (by omega) frontier m h
  have h1 := prune1LC_sound B (by omega) (E0SeventeenLF.prune frontier) m h0
  have h2 := BB6.Agent42Raw40E1Eighteen.prune_sound B (by omega) (afterE0 frontier) m h1
  exact BB6.Agent42Raw40E1Twenty.prune_sound B hB
    (BB6.Agent42Raw40E1EighteenCount.prune (afterE0 frontier)) m h2

/-- Direct refinement of the original local cut, independent of ten-family soundness. -/
def directRemaining : List (List Move × PartialMachine) :=
  afterAll BB6.Agent19Raw40.canonicalRemaining

theorem direct_count : directRemaining.length = 133 := by decide

theorem direct_sound (m : Machine) (hm : TNFQuotientCompatible BB6.Agent19Raw40.parent m) :
    WeightedBound 41678 m ∨ ∃ e ∈ directRemaining, TNFQuotientCompatible e.2 m := by
  apply prune_sound 41678 (by decide) BB6.Agent19Raw40.canonicalRemaining m
  rcases BB6.Agent19Raw40.canonical_local_sound m hm with hb | h
  · exact Or.inl (fun n d hn hd => Nat.le_trans (hb n d hn hd) (by decide))
  · exact Or.inr h

/-- Explicit remaining proof obligations after ten-family source soundness. -/
theorem parent_bound_from_18 (B : Nat) (hB : 41678 ≤ B)
    (hparent : ∀ m, TNFQuotientCompatible BB6.Agent19Raw40.parent m →
      WeightedBound B m ∨ ∃ e ∈ BB6.Agent42Raw40TenFamilyCount.remaining,
        TNFQuotientCompatible e.2 m)
    (hchildren : ∀ e ∈ remaining, ∀ m, TNFQuotientCompatible e.2 m → WeightedBound B m) :
    ∀ m, TNFQuotientCompatible BB6.Agent19Raw40.parent m → WeightedBound B m := by
  intro m hm
  rcases prune_sound B hB BB6.Agent42Raw40TenFamilyCount.remaining m (hparent m hm) with hb | ⟨e,he,hq⟩
  · exact hb
  · exact hchildren e he m hq

def encodeState (q : Fin 6) : String :=
  match q.val with
  | 0 => "A"
  | 1 => "B"
  | 2 => "C"
  | 3 => "D"
  | 4 => "E"
  | _ => "F"

def encodeMove (mv : Move) : String :=
  (if mv.write then "1" else "0") ++ (if mv.right then "R" else "L") ++ encodeState mv.next

def encodeTransition : Option (Option Move) → String
  | none => "---"
  | some none => "HALT"
  | some (some mv) => encodeMove mv

def encodeTable (p : PartialMachine) : String :=
  String.intercalate "_" ((List.finRange 6).map fun q =>
    encodeTransition (p (q, false)) ++ encodeTransition (p (q, true)))

def manifest : List (String × String) :=
  remaining.map fun e => (String.intercalate "/" (e.1.map encodeMove), encodeTable e.2)

/-- The expected ordered manifest, computed by exact subtraction of the pinned
    E0Eight-66.tsv blob 197efedc9ea07810534f125c88a37354d676322a; kernel acceptance remains required. -/
theorem exact_manifest : manifest = [
  ("0LE/0RA", "1RB0LE_1RC---_0RD---_1LD1LA_0RA---_------"),
  ("0LE/1RA", "1RB0LE_1RC---_0RD---_1LD1LA_1RA---_------"),
  ("0LE/1LF", "1RB0LE_1RC---_0RD---_1LD1LA_1LF---_------"),
  ("1LE/0LA", "1RB1LE_1RC---_0RD---_1LD1LA_0LA---_------"),
  ("1LE/1LA", "1RB1LE_1RC---_0RD---_1LD1LA_1LA---_------"),
  ("1LE/1RA", "1RB1LE_1RC---_0RD---_1LD1LA_1RA---_------"),
  ("1LE/0LB", "1RB1LE_1RC---_0RD---_1LD1LA_0LB---_------"),
  ("1LE/1LB", "1RB1LE_1RC---_0RD---_1LD1LA_1LB---_------"),
  ("1LE/1RB", "1RB1LE_1RC---_0RD---_1LD1LA_1RB---_------"),
  ("1LE/1LC", "1RB1LE_1RC---_0RD---_1LD1LA_1LC---_------"),
  ("1LE/1RC", "1RB1LE_1RC---_0RD---_1LD1LA_1RC---_------"),
  ("1LE/0RD", "1RB1LE_1RC---_0RD---_1LD1LA_0RD---_------"),
  ("1LE/1RE", "1RB1LE_1RC---_0RD---_1LD1LA_1RE---_------"),
  ("1LE/0LF", "1RB1LE_1RC---_0RD---_1LD1LA_0LF---_------"),
  ("1LE/0RF", "1RB1LE_1RC---_0RD---_1LD1LA_0RF---_------"),
  ("1LE/1LF", "1RB1LE_1RC---_0RD---_1LD1LA_1LF---_------"),
  ("1LE/1RF", "1RB1LE_1RC---_0RD---_1LD1LA_1RF---_------"),
  ("1RE/0LE", "1RB1RE_1RC---_0RD---_1LD1LA_---0LE_------")
  ] := by decide

#print axioms count
#print axioms direct_count
#print axioms direct_sound
#print axioms parent_bound_from_18
#print axioms exact_manifest
end BB6.Agent19Raw40.E0E1Joint
