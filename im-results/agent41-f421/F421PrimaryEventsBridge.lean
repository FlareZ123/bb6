import F421PairedProjection
import F421NextSecondarySeed
import F421PrimaryEvents

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard (drain)

/-- Cross-encoding commutes with a strict-finish carry.  This is the
    algebraic bridge between the source-level tertiary recurrence and the
    A-input primary-event representation. -/
theorem crossDirect_strictFinish_shift
    (b bB x B : Nat) (z : PC) (zs : List PC) (hB : 1 ≤ B) :
    crossDirect b x (strictFinish B (crossDirect bB z.p zs)) =
      ⟨z.p - 1 + B, x - 1⟩ ::
        F421PrimaryEvents.shift (2 * B) zs ++
        [⟨b, bB - (2 * B) * 2 ^ zs.length⟩] := by
  induction zs generalizing z B x with
  | nil =>
      simp [crossDirect, strictFinish, F421PrimaryEvents.shift]
      omega
  | cons c cs ih =>
      have h2B : 1 ≤ 2 * B := by omega
      simp only [crossDirect, strictFinish, F421PrimaryEvents.shift]
      rw [ih (z := c) (B := 2 * B) (x := c.q - (2 * B - 1)) h2B]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      simp only [List.length_cons, Nat.pow_succ]
      rw [show c.q-(B*2-1)-1=c.q-B*2 by omega]
      simp only [Nat.mul_comm (2^cs.length) 2, List.cons_append]

/-- The one-scale specialization used at a tertiary zero crossing. -/
theorem crossDirect_strictFinish_one
    (b bB : Nat) (z : PC) (zs : List PC) :
    crossDirect b 4 (strictFinish 1 (crossDirect bB z.p zs)) =
      F421PrimaryEvents.resetFar (F421PrimaryEvents.shift 1 (z :: zs)) ++
        [⟨b, bB - 2 ^ (zs.length + 1)⟩] := by
  have h := crossDirect_strictFinish_shift b bB 4 1 z zs (by omega)
  simpa [F421PrimaryEvents.resetFar, F421PrimaryEvents.shift,
    Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- The event-model transition corresponding to the source zero crossing. -/
def zeroEventStep (a : Nat) (xs : List PC) : Nat × List PC :=
  let (as, A, rA) := drain 0 0 xs
  let N := 2 ^ as.length
  (2 * N - 1,
    F421PrimaryEvents.resetFar (F421PrimaryEvents.shift 1 as) ++
      [⟨N + 2 * A + 1, a + 1 + A + rA - N⟩])

/-- The exact source zero crossing is the one-drain event transition after
    cross-encoding. -/
theorem tZeroNext_eventStep
    (a b : Nat) (cs : List PC)
    (has : (drain 0 0 (crossDirect b 4 cs)).1 ≠ []) :
    let (a', b', ds) := tZeroNext a b cs
    zeroEventStep a (crossDirect b 4 cs) =
      (a', crossDirect b' 4 ds) := by
  rcases hA : drain 0 0 (crossDirect b 4 cs) with ⟨as, A, rA⟩
  have has' : as ≠ [] := by simpa [hA] using has
  cases as with
  | nil => contradiction
  | cons z zs =>
      let N := 2 ^ (zs.length + 1)
      let bA := a + 1 + A + rA
      have hnext :
          tZeroNext a b cs =
            (2 * N - 1, N + 2 * A + 1,
              strictFinish 1 (crossDirect bA z.p zs)) := by
        have hn : 0<2^(zs.length+1) := Nat.pow_pos (by decide)
        simp [tZeroNext, hA, N, bA] <;> omega
      have hzero :
          zeroEventStep a (crossDirect b 4 cs) =
            (2 * N - 1,
              F421PrimaryEvents.resetFar (F421PrimaryEvents.shift 1 (z :: zs)) ++
                [⟨N + 2 * A + 1, bA - N⟩]) := by
        simp [zeroEventStep, hA, N, bA] <;> omega
      have hcross :
          crossDirect (N + 2 * A + 1) 4
            (strictFinish 1 (crossDirect bA z.p zs)) =
          F421PrimaryEvents.resetFar (F421PrimaryEvents.shift 1 (z :: zs)) ++
            [⟨N + 2 * A + 1, bA - N⟩] := by
        have h := crossDirect_strictFinish_shift
          (N + 2 * A + 1) bA 4 1 z zs (by omega)
        simpa [N, Nat.pow_succ, F421PrimaryEvents.resetFar,
          F421PrimaryEvents.shift, Nat.mul_assoc, Nat.mul_left_comm,
          Nat.mul_comm] using h
      simp [hnext, hzero, hcross]

/-- The positive tertiary cycle, expressed in the primary-event coordinates. -/
theorem tNext_eventStep
    (a b : Nat) (cs : List PC)
    (hbs : (drain 0 0
      (dec (drain 0 0 (crossDirect b 4 cs)).1)).1 ≠ []) :
    let (a', b', ds) := tNext a b cs
    F421PrimaryEvents.step a (crossDirect b 4 cs) =
      (a', crossDirect b' 4 ds) := by
  rcases hA : drain 0 0 (crossDirect b 4 cs) with ⟨as, A, rA⟩
  rcases hB : drain 0 0 (dec as) with ⟨bs, B, rB⟩
  have hbs' : bs ≠ [] := by simpa [hA, hB] using hbs
  cases bs with
  | nil => contradiction
  | cons z zs =>
      let N := 2 ^ (zs.length + 1)
      let bB := a + 2 + A + B + rA + rB
      have hrem : F421PrimaryEvents.remark as = dec as := by rfl
      have hnext :
          tNext a b cs =
            (2 * N - 1, N + 3 + 2 * (A + B),
              strictFinish 1 (crossDirect bB z.p zs)) := by
        have hn : 0<2^(zs.length+1) := Nat.pow_pos (by decide)
        simp [tNext, hA, hB, N, bB]
        exact ⟨by omega, by omega, by congr 2; omega⟩
      have hstep :
          F421PrimaryEvents.step a (crossDirect b 4 cs) =
            (2 * N - 1,
              F421PrimaryEvents.resetFar (F421PrimaryEvents.shift 1 (z :: zs)) ++
                [⟨N + 3 + 2 * (A + B), bB - N⟩]) := by
        simp [F421PrimaryEvents.step, hA, hB, hrem, N, bB] <;> omega
      have hcross :
          crossDirect (N + 3 + 2 * (A + B)) 4
            (strictFinish 1 (crossDirect bB z.p zs)) =
          F421PrimaryEvents.resetFar (F421PrimaryEvents.shift 1 (z :: zs)) ++
            [⟨N + 3 + 2 * (A + B), bB - N⟩] := by
        have h := crossDirect_strictFinish_shift
          (N + 3 + 2 * (A + B)) bB 4 1 z zs (by omega)
        simpa [N, Nat.pow_succ, F421PrimaryEvents.resetFar,
          F421PrimaryEvents.shift, Nat.mul_assoc, Nat.mul_left_comm,
          Nat.mul_comm] using h
      simp [hnext, hstep, hcross]

/-- One source primary cycle preserves the primary invariant.  The
    harmless dummy tail lets us reuse the exact source-cycle theorem. -/
theorem tNext_primary
    (k a b : Nat) (cs : List PC)
    (hg : primary (k + 1) a b cs) :
    let (a', b', ds) := tNext a b cs
    primary k a' b' ds := by
  have hcycle := primaryCycleExact k a b 3 2 cs [] [] ⟨1, 1, true⟩ [] hg
    (by omega) (by omega) (by simp [tailValid]) (by simp [clear])
    rfl (by decide)
  exact hcycle.1

/-- The source primary invariant guarantees that the second drain is nonempty. -/
theorem tNext_drain_nonempty
    (k a b : Nat) (cs : List PC)
    (hg : primary (k + 1) a b cs) :
    (drain 0 0 (dec (drain 0 0 (crossDirect b 4 cs)).1)).1 ≠ [] := by
  have hprim := tNext_primary k a b cs hg
  intro hnil
  have hbad : primary k 0 0 [] := by
    simpa [tNext, hnil] using hprim
  simp [primary] at hbad

/-- Under the source invariant, one exact tertiary cycle is precisely one
    primary-event step. -/
theorem tNext_eventStep_of_primary
    (k a b : Nat) (cs : List PC)
    (hg : primary (k + 1) a b cs) :
    let (a', b', ds) := tNext a b cs
    F421PrimaryEvents.step a (crossDirect b 4 cs) =
      (a', crossDirect b' 4 ds) := by
  apply tNext_eventStep
  exact tNext_drain_nonempty k a b cs hg

/-- Iterating the source recurrence and iterating the event model give
    exactly the same A-input state. -/
theorem tIter_eventIter
    (k a b : Nat) (cs : List PC)
    (hg : primary k a b cs) :
    let (_a', b', ds) := tIter k (a, b, cs)
    F421PrimaryEvents.birthIterate k a (crossDirect b 4 cs) =
      crossDirect b' 4 ds := by
  induction k generalizing a b cs with
  | zero =>
      simp [tIter, F421PrimaryEvents.birthIterate]
  | succ k ih =>
      have hstep := tNext_eventStep_of_primary k a b cs hg
      have hprim := tNext_primary k a b cs hg
      rcases hnext : tNext a b cs with ⟨a1, b1, cs1⟩
      have hstep' :
          F421PrimaryEvents.step a (crossDirect b 4 cs) =
            (a1, crossDirect b1 4 cs1) := by
        simpa [hnext] using hstep
      have hprim' : primary k a1 b1 cs1 := by
        simpa [hnext] using hprim
      have hi := ih a1 b1 cs1 hprim'
      simpa [tIter, F421PrimaryEvents.birthIterate, hnext, hstep'] using hi

#print axioms crossDirect_strictFinish_shift
#print axioms tNext_eventStep
#print axioms tZeroNext_eventStep
#print axioms tIter_eventIter

end BB6Coverage.Agent41F421.EpochWords
