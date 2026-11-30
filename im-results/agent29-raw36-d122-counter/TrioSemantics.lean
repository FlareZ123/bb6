import TrioWindows
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent29D122Trio
/-- The exact normalized C-call. This universally quantifies the untouched
left ray, and is stronger than a finite list of prepared tape tests. -/
def HCall (v : Variant) (s t : Ray) (n : Nat) : Prop :=
  ∀ L, run v n (cutR 2 (push true L) s) = some (cutL (f v) L (push false t))
def KCall (v : Variant) (s t : Ray) (n : Nat) : Prop :=
  ∃ m k u, HCall v s u m ∧ HCall v u t k ∧ n = m+k

theorem h00 (v : Variant) (R : Ray) : HCall v (pre (w "00") R) (pre (w "10") R) 6 :=
  fun L => base00 v L R
theorem h010 (v : Variant) (R : Ray) : HCall v (pre (w "010") R) (pre (w "101") R) 6 :=
  fun L => base010 v L R
theorem h110 (v : Variant) (R : Ray) : HCall v (pre (w "110") R) (pre (w "100") R) (zCost v) :=
  fun L => base110 v L R

theorem h100 {v : Variant} {R S : Ray} {n : Nat} (h : HCall v R S n) :
    HCall v (pre (w "100") R) (pre (w "010") S) (aCost v+n) := by
  intro L
  have h1 := enter0 v L R
  have h2 := h (pre (w "011") L)
  have h3 := exit0 v L S
  have h123 := join (join h1 h2) h3
  rw [show 5+n+(aCost v-5) = aCost v+n by cases v <;> simp [aCost] <;> omega] at h123
  exact h123

theorem h1010 {v : Variant} {R S : Ray} {n : Nat} (h : KCall v R S n) :
    HCall v (pre (w "1010") R) (pre (w "0010") S) (bCost v+n) := by
  obtain ⟨m,k,U,h,g,rfl⟩ := h
  intro L
  have h1 := enter1 v L R
  have h2 := h (pre (w "0011") L)
  have h3 := reenter1 v L U
  have h4 := g (pre (w "0111") L)
  have h5 := exit1 v L S
  have H := join (join (join (join h1 h2) h3) h4) h5
  rw [show 6+m+4+k+(bCost v-10) = bCost v+(m+k) by cases v <;> simp [bCost] <;> omega] at H
  exact H

theorem h10110 {v : Variant} {R S : Ray} {n : Nat} (h : KCall v R S n) :
    HCall v (pre (w "10110") R) (pre (w "01010") S) (cCost v+n) := by
  obtain ⟨m,k,U,h,g,rfl⟩ := h
  intro L
  have h1 := enter2 v L R
  have h2 := h (pre (w "00011") L)
  have h3 := reenter2 v L U
  have h4 := g (pre (w "01011") L)
  have h5 := exit2 v L S
  have H := join (join (join (join h1 h2) h3) h4) h5
  rw [show 7+m+4+k+(cCost v-11) = cCost v+(m+k) by cases v <;> simp [cCost] <;> omega] at H
  exact H

/-- Tokens 0,1,2 denote 0,10,110 respectively. Finite prefixes end
at an arbitrary bit-ray boundary; an eventual-zero token stream is
represented by appending the zero bit ray. -/
inductive Digit where | zero | one | two deriving DecidableEq, Repr
open Digit
def e : Digit → Ray → Ray
  | zero => pre (w "0")
  | one => pre (w "10")
  | two => pre (w "110")
def enc : List Digit → Ray → Ray
  | [], R => R
  | d::ds, R => e d (enc ds R)

-- H and K rules as a finite, structurally recursive derivation grammar.
-- `U` (raise-first-output mode) is handled through an explicit leading
-- digit in the K10 rule, rather than an unguarded partial map.
mutual
inductive H : Ray → Ray → Prop where
  | h00 (R : Ray) : H (enc [zero,zero] R) (enc [one] R)
  | h010 (R : Ray) : H (enc [zero,one,zero] R) (enc [one,one] R)
  | h011 (R : Ray) : H (enc [zero,one,one] R) (enc [one,two] R)
  | h2 (R : Ray) : H (enc [two] R) (enc [one,zero] R)
  | h10 {R S : Ray} : H R S → H (enc [one,zero] R) (enc [zero,one] S)
  | h11 {R S : Ray} : K R S → H (enc [one,one] R) (enc [zero,zero,one] S)
  | h12 {R S : Ray} : K R S → H (enc [one,two] R) (enc [zero,one,one] S)
inductive K : Ray → Ray → Prop where
  | k000 {R S : Ray} : H R S → K (enc [zero,zero,zero] R) (enc [zero,one] S)
  | k001 {R S : Ray} : K R S → K (enc [zero,zero,one] R) (enc [zero,zero,one] S)
  | k002 {R S : Ray} : K R S → K (enc [zero,zero,two] R) (enc [zero,one,one] S)
  | k010 {R S : Ray} : K R S → K (enc [zero,one,zero] R) (enc [zero,zero,one] S)
  | k011 {R S : Ray} : K R S → K (enc [zero,one,one] R) (enc [zero,one,one] S)
  | k2 {R S : Ray} : H R S → K (enc [two] R) (enc [zero,one] S)
  | k10z {R S : Ray} : H R (e zero S) → K (enc [one,zero] R) (enc [one,one] S)
  | k10o {R S : Ray} : H R (e one S) → K (enc [one,zero] R) (enc [one,two] S)
  | k11 {R S : Ray} : K R S → K (enc [one,one] R) (enc [one,one] S)
  | k12 {R S : Ray} : K R S → K (enc [one,two] R) (enc [one,two] S)
end

-- K is semantically two H calls. The two calls have the same unchanged
-- left context; their output ray is exactly the next call's input ray.
theorem k_intro {v : Variant} {R S U : Ray} {m n : Nat}
    (h : HCall v R S m) (g : HCall v S U n) : KCall v R U (m+n) :=
  ⟨m,n,S,h,g,rfl⟩

-- These exact bit identities also prove token row semantics for every
-- arbitrary context, including the 0/1 distinction in the raise flag.
theorem H.sound {R S : Ray} (h : H R S) (v : Variant) : ∃ n, HCall v R S n := by
  refine H.rec (motive_1 := fun R S _ => ∃ n, HCall v R S n)
    (motive_2 := fun R S _ => ∃ n, KCall v R S n)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro R; exact ⟨6,BB6.Agent29D122Trio.h00 v _⟩
  · intro R; exact ⟨6,BB6.Agent29D122Trio.h010 v (e zero _)⟩
  · intro R; exact ⟨6,BB6.Agent29D122Trio.h010 v (e one _)⟩
  · intro R; exact ⟨zCost v,h110 v _⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨aCost v+n,h100 hn⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨bCost v+n,h1010 hn⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨cCost v+n,h10110 hn⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(aCost v+n),k_intro (BB6.Agent29D122Trio.h00 v _) (h100 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(bCost v+n),k_intro (BB6.Agent29D122Trio.h00 v _) (h1010 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(cCost v+n),k_intro (BB6.Agent29D122Trio.h00 v _) (h10110 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(bCost v+n),k_intro (BB6.Agent29D122Trio.h010 v _) (h1010 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(cCost v+n),k_intro (BB6.Agent29D122Trio.h010 v _) (h10110 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨zCost v+(aCost v+n),k_intro (h110 v _) (h100 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨(aCost v+n)+6,k_intro (h100 hn) (BB6.Agent29D122Trio.h010 v _)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨(aCost v+n)+6,k_intro (h100 hn) (BB6.Agent29D122Trio.h010 v _)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨(bCost v+n)+6,k_intro (h1010 hn) (BB6.Agent29D122Trio.h00 v _)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨(cCost v+n)+6,k_intro (h10110 hn) (BB6.Agent29D122Trio.h010 v _)⟩
theorem K.sound {R S : Ray} (h : K R S) (v : Variant) : ∃ n, KCall v R S n := by
  refine K.rec (motive_1 := fun R S _ => ∃ n, HCall v R S n)
    (motive_2 := fun R S _ => ∃ n, KCall v R S n)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro R; exact ⟨6,BB6.Agent29D122Trio.h00 v _⟩
  · intro R; exact ⟨6,BB6.Agent29D122Trio.h010 v (e zero _)⟩
  · intro R; exact ⟨6,BB6.Agent29D122Trio.h010 v (e one _)⟩
  · intro R; exact ⟨zCost v,h110 v _⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨aCost v+n,h100 hn⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨bCost v+n,h1010 hn⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨cCost v+n,h10110 hn⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(aCost v+n),k_intro (BB6.Agent29D122Trio.h00 v _) (h100 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(bCost v+n),k_intro (BB6.Agent29D122Trio.h00 v _) (h1010 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(cCost v+n),k_intro (BB6.Agent29D122Trio.h00 v _) (h10110 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(bCost v+n),k_intro (BB6.Agent29D122Trio.h010 v _) (h1010 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨6+(cCost v+n),k_intro (BB6.Agent29D122Trio.h010 v _) (h10110 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨zCost v+(aCost v+n),k_intro (h110 v _) (h100 hn)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨(aCost v+n)+6,k_intro (h100 hn) (BB6.Agent29D122Trio.h010 v _)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨(aCost v+n)+6,k_intro (h100 hn) (BB6.Agent29D122Trio.h010 v _)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨(bCost v+n)+6,k_intro (h1010 hn) (BB6.Agent29D122Trio.h00 v _)⟩
  · intro R S h ih
    obtain ⟨n,hn⟩ := ih
    exact ⟨(cCost v+n)+6,k_intro (h10110 hn) (BB6.Agent29D122Trio.h010 v _)⟩
#print axioms H.sound
#print axioms K.sound
end BB6.Agent29D122Trio
