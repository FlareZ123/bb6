import G16Quotient
import G16CanonicalSuffix

namespace G16AdjacentSuffix
open G16Period G16CanonicalSuffix

/-- Little-endian code of carry (even) phases along an arbitrary reference
trajectory. Unlike the residue representative in G16Quotient.model,
the reference can start at any digit. -/
def carryCode : List Nat → Nat → Nat
  | [], _ => 0
  | s::ss, a =>
    (if (a+s)%2=0 then 1 else 0)+2*carryCode ss (active s a)

theorem code_bound (ss : List Nat) (a : Nat) :
    carryCode ss a < 2^ss.length := by
  induction ss generalizing a with
  | nil => simp [carryCode]
  | cons s ss ih =>
    have h := ih (active s a)
    simp only [carryCode,List.length_cons,Nat.pow_succ]
    split <;> omega

/-- Exact displacement from a chosen reference, not merely a gap bound.
The word's reference parity bits alone determine the displacement. -/
theorem reference_gap (ss : List Nat) (a d : Nat) :
    word ss (a+5*d) =
      word ss a+5*((d+carryCode ss a)/2^ss.length) := by
  induction ss generalizing a d with
  | nil => simp [word,carryCode]
  | cons s ss ih =>
    simp only [word,G16Quotient.active_shift s a d]
    rw [ih]
    simp only [carryCode,List.length_cons,Nat.pow_succ]
    rw [← Nat.add_mul_div_right _ _ (by decide : 0<2),Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm 2 (2^ss.length)]
    rw [Nat.mul_comm (carryCode ss (active s a)) 2,Nat.add_assoc]

/-- On adjacent inputs a,a+5, a lower carry is an upper addition of
exactly the same mass, and the five-gap survives. -/
theorem pass_step (s a : Nat) (h : (a+s)%2=0) :
    active s (a+5)=active s a+5 ∧
    emit s a=(true,(a+s)/2+4) ∧
    emit s (a+5)=(false,(a+s)/2+4) := by
  have h' : (a+5+s)%2≠0 := by omega
  simp [active,emit,h,h'] <;> omega

/-- At the first lower addition the trajectories merge. The upper
signal is a carry of mass exactly five greater. -/
theorem merge_step (s a : Nat) (h : (a+s)%2≠0) :
    active s (a+5)=active s a ∧
    emit s a=(false,(a+s+3)/2) ∧
    emit s (a+5)=(true,(a+s+3)/2+5) := by
  have h' : (a+5+s)%2=0 := by omega
  simp [active,emit,h,h'] <;> omega

/-- Given the lower raw output, change its leading carries to additions,
then change its first addition to a carry and add five to that mass.
The Boolean is true precisely when the gap survives the whole word. -/
def upperEdit : List (Bool × Nat) → Bool × List (Bool × Nat)
  | [] => (true,[])
  | (c,m)::xs =>
    if c then
      let r := upperEdit xs
      (r.1,(false,m)::r.2)
    else (false,(true,m+5)::xs)

/-- Symmetric edit of the upper reference. A leading addition becomes a
carry of the same mass; the first carry loses five and becomes an addition. -/
def lowerEdit : List (Bool × Nat) → Bool × List (Bool × Nat)
  | [] => (true,[])
  | (c,m)::xs =>
    if c then (false,(false,m-5)::xs)
    else
      let r := lowerEdit xs
      (r.1,(true,m)::r.2)

theorem adjacent_upper (ss : List Nat) (a : Nat) :
    run ss (a+5) =
      ((run ss a).1+(if (upperEdit (run ss a).2).1 then 5 else 0),
        (upperEdit (run ss a).2).2) := by
  induction ss generalizing a with
  | nil => simp [run,upperEdit]
  | cons s ss ih =>
    by_cases h : (a+s)%2=0
    · obtain ⟨hy,hl,hu⟩ := pass_step s a h
      simp [run,hy,hl,hu,upperEdit,ih]
    · obtain ⟨hy,hl,hu⟩ := merge_step s a h
      simp [run,hy,hl,hu,upperEdit]

theorem adjacent_lower (ss : List Nat) (a : Nat) :
    run ss a =
      ((run ss (a+5)).1-(if (lowerEdit (run ss (a+5)).2).1 then 5 else 0),
        (lowerEdit (run ss (a+5)).2).2) := by
  induction ss generalizing a with
  | nil => simp [run,lowerEdit]
  | cons s ss ih =>
    by_cases h : (a+s)%2=0
    · obtain ⟨hy,hl,hu⟩ := pass_step s a h
      have hrec := ih (active s a)
      simp [run,hy,hl,hu,lowerEdit,hrec]
    · obtain ⟨hy,hl,hu⟩ := merge_step s a h
      simp [run,hy,hl,hu,lowerEdit]

/-- A single reference for a residue suffices after a logarithmic prefix.
Its tail is either exact, one adjacent upper edit, or one adjacent lower
edit. The gap cases use genuine Nat states, never clipped subtraction. -/
theorem adjacent_selection (ss : List Nat) (a b M : Nat)
    (ha : a≤M) (hb : b≤M) (hr : a%5=b%5)
    (hM : M≤5*2^ss.length) :
    word ss a=word ss b ∨
    word ss a=word ss b+5 ∨ word ss b=word ss a+5 := by
  by_cases h : b≤a
  · let d := (a-b)/5
    have hd : a=b+5*d := by dsimp [d]; omega
    obtain ⟨e,he,heq⟩ := long_gap ss b d (by omega)
    rw [←hd] at heq
    omega
  · let d := (b-a)/5
    have hd : b=a+5*d := by dsimp [d]; omega
    obtain ⟨e,he,heq⟩ := long_gap ss a d (by omega)
    rw [←hd] at heq
    omega

#print axioms reference_gap
#print axioms adjacent_upper
#print axioms adjacent_lower
#print axioms adjacent_selection
end G16AdjacentSuffix
