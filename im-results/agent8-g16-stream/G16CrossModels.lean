import G16OrbitBridge
import OrbitInvariant
import G16Finite

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Transport both existing arithmetic research interfaces into the exact
    source-clock theorem. No new numerical replay is needed. -/
namespace G16CrossModels
open G16Bridge G16OrbitBridge

theorem top27_eq (fuel p : Nat) : Agent27.G16.top fuel p = G16Bridge.top fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases he : p%2=0 <;>
      simp [Agent27.G16.top,G16Bridge.top,he,ih]

theorem top33_eq (fuel p : Nat) : G16.top fuel p = Agent27.G16.top fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases he : p%2=0 <;>
      simp [G16.top,Agent27.G16.top,he,ih]

theorem carry27_eq (r : Nat) (xs : List Nat) :
    specCarry r xs = (Agent27.G16.carrySource r xs,Agent27.G16.carryPSource r xs) := by
  induction xs generalizing r with
  | nil => rfl
  | cons a ys ih =>
    cases ys with
    | nil =>
      by_cases he : r%2=0 <;>
        simp [specCarry,Agent27.G16.carrySource,Agent27.G16.carryPSource,he,top27_eq]
    | cons b zs =>
      by_cases he : r%2=0
      · have h := ih (a+r/2-2)
        rw [specCarry, if_pos he]
        change (((r/2+2) :: (specCarry (a+r/2-2) (b::zs)).1, (specCarry (a+r/2-2) (b::zs)).2)) = _
        rw [h]
        simp [Agent27.G16.carrySource,Agent27.G16.carryPSource,he]
      · simp [specCarry,Agent27.G16.carrySource,Agent27.G16.carryPSource,he]

theorem carry33_eq (r : Nat) (xs : List Nat) :
    G16.carry r xs=Agent27.G16.carrySource r xs ∧
      G16.carryP r xs=Agent27.G16.carryPSource r xs := by
  induction xs generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ys ih =>
    cases ys with
    | nil =>
      by_cases he : r%2=0 <;>
        simp [G16.carry,G16.carryP,Agent27.G16.carrySource,Agent27.G16.carryPSource,he,top33_eq]
    | cons b zs =>
      have h := ih (a+r/2-2)
      by_cases he : r%2=0 <;>
        simp [G16.carry,G16.carryP,Agent27.G16.carrySource,Agent27.G16.carryPSource,he,h.1,h.2]

theorem step27_eq (xs : List Nat) :
    specStep xs=(Agent27.G16.sourceStep xs,Agent27.G16.sourceTopP xs) := by
  cases xs with
  | nil => rfl
  | cons x t => exact carry27_eq (x+2) t

theorem step33_eq (xs : List Nat) :
    specStep xs=(G16.step xs,G16.topP xs) := by
  cases xs with
  | nil => rfl
  | cons x t =>
    have h := carry33_eq (x+2) t
    rw [step27_eq]
    exact Prod.ext h.1.symm h.2.symm

theorem orbit27_eq (n : Nat) : sAt n=Agent27.G16.sourceOrbit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sAt,Agent27.G16.sourceOrbit,ih,step27_eq]

theorem orbit33_snoc (xs : List Nat) (n : Nat) :
    G16.orbit xs (n+1)=G16.step (G16.orbit xs n) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    exact ih (G16.step xs)

theorem orbit33_eq (n : Nat) : sAt n=G16.orbit [9,10] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sAt,orbit33_snoc,ih,step33_eq]

theorem safe27_eq (xs : List Nat) :
    safe (specStep xs).2 ↔ Agent27.G16.Safe xs := by
  rw [step27_eq]
  change safe (Agent27.G16.sourceTopP xs) ↔ _
  unfold Agent27.G16.Safe
  cases hp : Agent27.G16.sourceTopP xs with
  | none => simp [safe]
  | some p =>
    simp only [safe,Option.some.injEq,forall_eq',Agent27.G16.NonhitP,noPower]
    constructor
    · intro h k hk
      exact h ⟨k,hk⟩
    · intro h hh
      obtain ⟨k,hk⟩ := hh
      exact h k hk

theorem allSafe_iff_weightedPowerAvoidance :
    AllSafe ↔ ∀ n j : Nat, Agent27.G16.weighted (Agent27.G16.sourceOrbit n)+6≠2^j := by
  rw [← Agent27.G16.global_safe_iff_power_avoidance]
  constructor
  · intro h n
    have hs := (safe27_eq (sAt n)).mp (h n)
    rwa [orbit27_eq] at hs
  · intro h n
    apply (safe27_eq (sAt n)).mpr
    rw [orbit27_eq]
    exact h n

theorem prefixSafe_of_checker (n repeatFuel topFuel fuel : Nat)
    (h : G16.checkRWord repeatFuel topFuel fuel [9,10] (G16.initialWord n)=true) :
    PrefixSafe n := by
  intro k hk
  have hh := G16.finite_nonhit n repeatFuel topFuel fuel h k hk
  rw [orbit33_eq,step33_eq]
  change safe (G16.topP (G16.orbit [9,10] k))
  cases hp : G16.topP (G16.orbit [9,10] k) with
  | none => trivial
  | some p => exact hh p hp

#print axioms allSafe_iff_weightedPowerAvoidance
#print axioms prefixSafe_of_checker
end G16CrossModels
