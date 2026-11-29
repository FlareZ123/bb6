import Raw140BMarkerLow
import Raw140DoubleOnes
import Raw140BMarkerExceptional
import Raw14042CounterLocal

namespace Raw140BMarkerCover
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140BMarker
open Raw140SiblingBSeed Raw140BMarkerLow Raw140DoubleOnes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

/-- The two residual counter types that leave through the marked BL exit. -/
def exceptional : Nat → Tail → Bool
  | 0, .s62542 => true
  | 1, .s62 => true
  | _, _ => false

def lowJ : Nat → Tail → Nat
  | 0, .s62 => 2
  | 0, .s64 => 3
  | 0, .s6221 => 2
  | 0, .s6421 => 4
  | 0, .s6405 => 4
  | 0, .s62542 => 4
  | 1, .s62 => 4
  | 1, .s64 => 4
  | 1, .s6221 => 4
  | 1, .s6421 => 6
  | 1, .s6405 => 6
  | 1, .s62542 => 5
  | _, _ => 0

def lowA : Nat → Tail → Nat
  | 0, .s62 => 3
  | 0, .s64 => 4
  | 0, .s6221 => 3
  | 0, .s6421 => 5
  | 0, .s6405 => 5
  | 0, .s62542 => 0
  | 1, .s62 => 0
  | 1, .s64 => 5
  | 1, .s6221 => 5
  | 1, .s6421 => 7
  | 1, .s6405 => 7
  | 1, .s62542 => 6
  | _, _ => 0

def lowB : Nat → Tail → Nat
  | 0, .s62 => 0
  | 0, .s64 => 2
  | 0, .s6221 => 0
  | 0, .s6421 => 4
  | 0, .s6405 => 4
  | 0, .s62542 => 0
  | 1, .s62 => 0
  | 1, .s64 => 4
  | 1, .s6221 => 6
  | 1, .s6421 => 6
  | 1, .s6405 => 6
  | 1, .s62542 => 6
  | _, _ => 0

def lowTail : Nat → Tail → List Sym
  | 0, .s62 => [S 2, S 1, S 5]
  | 0, .s64 => [S 4, S 2]
  | 0, .s6221 => [S 2, S 2, S 2, S 2]
  | 0, .s6421 => [S 4, S 2]
  | 0, .s6405 => [S 4, S 2]
  | 0, .s62542 => []
  | 1, .s62 => []
  | 1, .s64 => [S 2, S 1, S 5]
  | 1, .s6221 => [S 4, S 2]
  | 1, .s6421 => [S 2, S 1, S 5]
  | 1, .s6405 => [S 2, S 1, S 5]
  | 1, .s62542 => [S 2, S 1, S 5]
  | _, _ => []


/-- The exceptional low exit carries the fixed C-counter 23 2^7 31. -/
def markedTail : List Sym := [S 2, S 3] ++ U 2 7 ++ [S 3, S 1]

/-- Exact output of the twelve low routes, before collecting a leading 5. -/
def lowRawTarget (p q k n : Nat) (s : Tail) (X : List Sym) : Prim :=
  if exceptional n s then
    boundary 1 false (U 3 p ++ S 1 :: (U 3 (q+3) ++ U 5 (k-3) ++ X)) markedTail
  else
    boundary 4 false (U 5 (k-lowJ n s) ++ X)
      (U 1 (q+lowA n s) ++ S 5 :: U 1 (p-1+lowB n s) ++ S 5 :: lowTail n s)

/-- Ten ordinary exits are a double-ones bank; two are marked BL counters. -/
def frontier (p q k n : Nat) (s : Tail) (X : List Sym) : Prim :=
  if exceptional n s then
    boundary 1 false (U 3 p ++ S 1 :: (U 3 (q+3) ++ U 5 (k-3) ++ X)) markedTail
  else
    boundary 4 true
      (S 1 :: S 1 :: (U 3 (p-1+lowB n s) ++
        S 1 :: (U 3 (q+lowA n s) ++ U 5 (k-lowJ n s-1) ++ X)))
      (lowTail n s)

theorem lowJ_le_six (n : Nat) (s : Tail) (hn : n < 2) : lowJ n s ≤ 6 := by
  cases n with
  | zero => cases s <;> simp [lowJ]
  | succ n =>
    cases n with
    | zero => cases s <;> simp [lowJ]
    | succ n => omega

/-- Kernel-checked finite reachability for every possible depleted counter. -/
theorem lowRaw (p q k n : Nat) (s : Tail) (X : List Sym)
    (hp : 0 < p) (hn : n < 2) (hk : 7 ≤ k) :
    Reach base (K p q k n s X) (lowRawTarget p q k n s X) := by
  cases n with
  | zero =>
    cases s with
    | s62 =>
      have hp' : p - 1 + 2 = p + 1 := by omega
      have hk' : 2 + (k - 2) = k := by omega
      refine ⟨_, ?_⟩
      simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
        K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
        Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
        List.replicate_succ, List.append_assoc, hp', hk'] using
        Raw140BMarkerLow.route62 (p - 1) q (U 5 (k - 2) ++ X)
    | s64 =>
      have hp' : p - 1 + 2 = p + 1 := by omega
      have hk' : 3 + (k - 3) = k := by omega
      refine ⟨_, ?_⟩
      simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
        K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
        Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
        List.replicate_succ, List.append_assoc, hp', hk'] using
        Raw140BMarkerLow.route64 (p - 1) q (U 5 (k - 3) ++ X)
    | s6221 =>
      have hp' : p - 1 + 2 = p + 1 := by omega
      have hk' : 2 + (k - 2) = k := by omega
      refine ⟨_, ?_⟩
      simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
        K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
        Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
        List.replicate_succ, List.append_assoc, hp', hk'] using
        Raw140BMarkerLow.route6221 (p - 1) q (U 5 (k - 2) ++ X)
    | s6421 =>
      have hp' : p - 1 + 2 = p + 1 := by omega
      have hk' : 4 + (k - 4) = k := by omega
      refine ⟨_, ?_⟩
      simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
        K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
        Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
        List.replicate_succ, List.append_assoc, hp', hk'] using
        Raw140BMarkerLow.route6421 (p - 1) q (U 5 (k - 4) ++ X)
    | s6405 =>
      have hp' : p - 1 + 2 = p + 1 := by omega
      have hk' : 4 + (k - 4) = k := by omega
      refine ⟨_, ?_⟩
      simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
        K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
        Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
        List.replicate_succ, List.append_assoc, hp', hk'] using
        Raw140BMarkerLow.route6405 (p - 1) q (U 5 (k - 4) ++ X)
    | s62542 =>
      have hp' : p - 1 + 2 = p + 1 := by omega
      have hk' : 4 + (k - 4) = k := by omega
      refine ⟨_, ?_⟩
      simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
        K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
        Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
        List.replicate_succ, List.append_assoc, hp', hk'] using
        Raw140BMarkerLow.route62542 (p - 1) q (U 5 (k - 4) ++ X)
  | succ n =>
    cases n with
    | zero =>
      cases s with
      | s62 =>
        have hp' : p - 1 + 2 = p + 1 := by omega
        have hk' : 4 + (k - 4) = k := by omega
        refine ⟨_, ?_⟩
        simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
          K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
          Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
          List.replicate_succ, List.append_assoc, hp', hk'] using
          Raw140BMarkerLow.route64462 (p - 1) q (U 5 (k - 4) ++ X)
      | s64 =>
        have hp' : p - 1 + 2 = p + 1 := by omega
        have hk' : 4 + (k - 4) = k := by omega
        refine ⟨_, ?_⟩
        simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
          K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
          Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
          List.replicate_succ, List.append_assoc, hp', hk'] using
          Raw140BMarkerLow.route64464 (p - 1) q (U 5 (k - 4) ++ X)
      | s6221 =>
        have hp' : p - 1 + 2 = p + 1 := by omega
        have hk' : 4 + (k - 4) = k := by omega
        refine ⟨_, ?_⟩
        simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
          K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
          Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
          List.replicate_succ, List.append_assoc, hp', hk'] using
          Raw140BMarkerLow.route6446221 (p - 1) q (U 5 (k - 4) ++ X)
      | s6421 =>
        have hp' : p - 1 + 2 = p + 1 := by omega
        have hk' : 6 + (k - 6) = k := by omega
        refine ⟨_, ?_⟩
        simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
          K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
          Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
          List.replicate_succ, List.append_assoc, hp', hk'] using
          Raw140BMarkerLow.route6446421 (p - 1) q (U 5 (k - 6) ++ X)
      | s6405 =>
        have hp' : p - 1 + 2 = p + 1 := by omega
        have hk' : 6 + (k - 6) = k := by omega
        refine ⟨_, ?_⟩
        simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
          K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
          Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
          List.replicate_succ, List.append_assoc, hp', hk'] using
          Raw140BMarkerLow.route6446405 (p - 1) q (U 5 (k - 6) ++ X)
      | s62542 =>
        have hp' : p - 1 + 2 = p + 1 := by omega
        have hk' : 5 + (k - 5) = k := by omega
        refine ⟨_, ?_⟩
        simpa [lowRawTarget, exceptional, lowJ, lowA, lowB, lowTail,
          K, left, Raw140SiblingBSeed.counter, Raw140Double.tailWord,
          Raw140Double.trips, Raw140Double.triple, Raw140Double.word, U, List.replicate_add,
          List.replicate_succ, List.append_assoc, hp', hk'] using
          Raw140BMarkerLow.route64462542 (p - 1) q (U 5 (k - 5) ++ X)
    | succ n => omega

/-- Collect one spare 5 into the two one-runs, exposing the ER bank. -/
theorem collectFrom (p q k n : Nat) (s : Tail) (X : List Sym)
    (hn : n < 2) (hk : 7 ≤ k) (he : exceptional n s = false) :
    Reach base (lowRawTarget p q k n s X) (frontier p q k n s X) := by
  have hj : lowJ n s < k := by
    have hle := lowJ_le_six n s hn
    omega
  have hsplit : U 5 (k - lowJ n s) = S 5 :: U 5 (k - lowJ n s - 1) := by
    have hstep : k - lowJ n s = (k - lowJ n s - 1) + 1 := by omega
    rw [hstep]
    simp [U]
  refine ⟨_, ?_⟩
  simpa [lowRawTarget, frontier, he, hsplit, List.append_assoc] using
    Raw140DoubleOnes.collect (q+lowA n s) (p-1+lowB n s)
      (U 5 (k-lowJ n s-1) ++ X) (lowTail n s)

/-- The complete low phase: every ordinary branch reaches a double-ones ER bank,
and the two exceptional branches reach the marked BL C-counter. -/
theorem low (p q k n : Nat) (s : Tail) (X : List Sym)
    (hp : 0 < p) (hn : n < 2) (hk : 7 ≤ k) :
    Reach base (K p q k n s X) (frontier p q k n s X) := by
  have hraw := lowRaw p q k n s X hp hn hk
  by_cases he : exceptional n s = true
  · simpa [lowRawTarget, frontier, he] using hraw
  · have he' : exceptional n s = false := by
      cases h : exceptional n s with
      | false => rfl
      | true => exact (he h).elim
    exact Reach.trans hraw (collectFrom p q k n s X hn hk he')

/-- High B-counter plus the low phase, for sibling 43. -/
theorem high43_frontier (p n : Nat) (s : Tail) (X : List Sym)
    (h : 3 * rounds n s + 7 ≤ p) :
    ∃ n' s', n' < 2 ∧
      6*n' + rank s' = 6*n + rank s - 11*rounds n s ∧
      Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 p ++ X) (counter (n+1) s))
        (frontier (1+6*rounds n s) (3*rounds n s)
          (p-3*rounds n s) n' s' X) := by
  obtain ⟨n',s',hn',hbal,hhigh⟩ :=
    Raw140BMarker.high43 p n s X (by omega)
  have hlow := low (1+6*rounds n s) (3*rounds n s)
    (p-3*rounds n s) n' s' X (by omega) hn' (by omega)
  exact ⟨n',s',hn',hbal,
    Reach.trans hhigh (Reach.ext (fill_extends _ _) hlow)⟩

/-- High B-counter plus the low phase, for sibling 74. -/
theorem high74_frontier (p n : Nat) (s : Tail) (X : List Sym)
    (h : 3 * rounds n s + 7 ≤ p) :
    ∃ n' s', n' < 2 ∧
      6*n' + rank s' = 6*n + rank s - 11*rounds n s ∧
      Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 p ++ X) (counter (n+1) s))
        (frontier (1+6*rounds n s) (3*rounds n s)
          (p-3*rounds n s) n' s' X) := by
  obtain ⟨n',s',hn',hbal,hhigh⟩ :=
    Raw140BMarker.high74 p n s X (by omega)
  have hlow := low (1+6*rounds n s) (3*rounds n s)
    (p-3*rounds n s) n' s' X (by omega) hn' (by omega)
  exact ⟨n',s',hn',hbal,
    Reach.trans hhigh (Reach.ext (fill_extends _ _) hlow)⟩


/-- The fixed C-counter bridge followed by the shared prep31 transducer. -/
theorem exceptionalPost (X : List Sym) :
    Reach base (boundary 1 false (S 3 :: X) markedTail)
      (boundary 1 false (U 6 7 ++ S 7 :: X) (S 2 :: S 2 :: S 3 :: S 2 :: [])) := by
  have h0 : Reach base (boundary 1 false (S 3 :: X) markedTail)
      (boundary 4 true (S 2 :: U 6 7 ++ S 7 :: X) (S 3 :: S 3 :: S 1 :: [])) :=
    ⟨143, Raw140BMarkerExceptional.cCounterToPrep31 X⟩
  have h1 : Reach base
      (boundary 4 true (S 2 :: U 6 7 ++ S 7 :: X) (S 3 :: S 3 :: S 1 :: []))
      (boundary 1 false (U 6 7 ++ S 7 :: X) (S 2 :: S 2 :: S 3 :: S 2 :: [])) := by
    refine ⟨54, ?_⟩
    simpa [Raw140VariantTransfer.Mbase] using
      Raw14042CounterLocal.prep31 (U 6 7 ++ S 7 :: X)
  exact Reach.trans h0 h1

/-- After the exceptional bridge, the two exceptional residuals share a
    normalized 6-bank BL frontier. -/
def frontier2 (p q k n : Nat) (s : Tail) (X : List Sym) : Prim :=
  if exceptional n s then
    boundary 1 false
      (U 6 7 ++ S 7 :: (U 3 (p-1) ++ S 1 :: (U 3 (q+3) ++ U 5 (k-3) ++ X)))
      (S 2 :: S 2 :: S 3 :: S 2 :: [])
  else
    frontier p q k n s X

theorem lowPost (p q k n : Nat) (s : Tail) (X : List Sym)
    (hp : 0 < p) (hn : n < 2) (hk : 7 ≤ k) :
    Reach base (K p q k n s X) (frontier2 p q k n s X) := by
  have hlow := low p q k n s X hp hn hk
  by_cases he : exceptional n s = true
  · have hp' : p = (p-1) + 1 := by omega
    have hsplit : U 3 p = S 3 :: U 3 (p-1) := by
      rw [hp']
      simp only [U, List.replicate_succ]
    have hpost := exceptionalPost
      (U 3 (p-1) ++ S 1 :: (U 3 (q+3) ++ U 5 (k-3) ++ X))
    exact Reach.trans hlow (by
      simpa [frontier, frontier2, he, hsplit, List.append_assoc] using hpost)
  · have he' : exceptional n s = false := by
      cases exceptional n s <;> simp_all
    simpa [frontier, frontier2, he'] using hlow

/-- High B-counter plus the normalized low frontier, for sibling 43. -/
theorem high43_post (p n : Nat) (s : Tail) (X : List Sym)
    (h : 3 * rounds n s + 7 ≤ p) :
    ∃ n' s', n' < 2 ∧
      6*n' + rank s' = 6*n + rank s - 11*rounds n s ∧
      Reach Raw140VariantTransfer.M43 (boundary 1 true (U 5 p ++ X) (counter (n+1) s))
        (frontier2 (1+6*rounds n s) (3*rounds n s)
          (p-3*rounds n s) n' s' X) := by
  obtain ⟨n',s',hn',hbal,hhigh⟩ :=
    Raw140BMarker.high43 p n s X (by omega)
  have hlow := lowPost (1+6*rounds n s) (3*rounds n s)
    (p-3*rounds n s) n' s' X (by omega) hn' (by omega)
  exact ⟨n',s',hn',hbal,
    Reach.trans hhigh (Reach.ext (fill_extends _ _) hlow)⟩

/-- High B-counter plus the normalized low frontier, for sibling 74. -/
theorem high74_post (p n : Nat) (s : Tail) (X : List Sym)
    (h : 3 * rounds n s + 7 ≤ p) :
    ∃ n' s', n' < 2 ∧
      6*n' + rank s' = 6*n + rank s - 11*rounds n s ∧
      Reach Raw140VariantTransfer.M74 (boundary 1 true (U 5 p ++ X) (counter (n+1) s))
        (frontier2 (1+6*rounds n s) (3*rounds n s)
          (p-3*rounds n s) n' s' X) := by
  obtain ⟨n',s',hn',hbal,hhigh⟩ :=
    Raw140BMarker.high74 p n s X (by omega)
  have hlow := lowPost (1+6*rounds n s) (3*rounds n s)
    (p-3*rounds n s) n' s' X (by omega) hn' (by omega)
  exact ⟨n',s',hn',hbal,
    Reach.trans hhigh (Reach.ext (fill_extends _ _) hlow)⟩


#print axioms lowRaw
#print axioms low
#print axioms high43_frontier
#print axioms high74_frontier
#print axioms exceptionalPost
#print axioms lowPost
#print axioms high43_post
#print axioms high74_post
end Raw140BMarkerCover
