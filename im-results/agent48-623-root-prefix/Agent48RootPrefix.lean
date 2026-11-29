import ThreeStepStripSource
import RootExclusion
import Lean.Elab.Tactic.Omega

/-!
# Composable kernel-checked blank-root prefix for #623

The structural-fuel evaluators below are used only on successful computations.
Every success refines the pinned original Cryptids source equations. Fuel
exhaustion or a failed guard is never interpreted as a machine decision.
A certified prefix excludes the accepted thin-strip criterion at every
earlier root state, for every compatible ternary scale, using a conservative
local binary-log depth bound. Monotone source mass then excludes all later
root states in a finite range of ternary scales.
-/

namespace BB6.Agent48RootPrefix

open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49ParitySource
open BB6.Agent27ThreeStepStripSource
open BB6.Agent48TerminalBudgetCounterexample

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def safe : HighLevelState → Bool
| .D a d =>
  let m := min a d
  let L := max a d
  let K := (m+3).log2+1
  decide (m < 19680 ∨
    ((L > 13*m + (35*K+89) ∨ 13*m > L + (35*K+89)) ∧
     (4*L > 7*m + (23*K+51) ∨ 7*m > 4*L + (23*K+51))))

/-- Structural fuel evaluator. A successful result is checked against the
original well-founded source; exhausted fuel makes no assertion. -/
def evalAFuel : Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
| 0, _, _, _ => none
| f+1, a, k, m =>
  if k % 3 = 2 then some (a+1,k/3,m)
  else if a = 0 then if k % 3 = 0 then none else some (0,k/3,m)
  else if k % 3 = 0 then some (a-1,k/3,m+2)
  else evalAFuel f (a-1) (k/3) (m+2*(k/3)+3)

theorem evalAFuel_sound (f a k m : Nat) (p : Nat × Nat × Nat)
    (h : evalAFuel f a k m = some p) : evalA a k m = some p := by
  induction f generalizing a k m with
  | zero => simp [evalAFuel] at h
  | succ f ih =>
    rw [evalAFuel] at h
    rw [evalA]
    by_cases h2 : k % 3 = 2
    · simpa only [if_pos h2] using h
    · simp only [if_neg h2] at h ⊢
      by_cases ha : a = 0
      · simpa only [if_pos ha] using h
      · simp only [if_neg ha] at h ⊢
        by_cases h0 : k % 3 = 0
        · simpa only [if_pos h0] using h
        · simp only [if_neg h0] at h ⊢
          exact ih (a-1) (k/3) (m+2*(k/3)+3) h

def drainFuel (F : Nat) : Nat → Nat → Nat → Nat → Option HighLevelState
| 0, _, _, _ => none
| f+1, a, b, d =>
  if b = 0 then some (.D a d)
  else (evalAFuel F a (b-1) (d+2*b+3)).bind fun p =>
    if p.2.1 < b then drainFuel F f p.1 p.2.1 p.2.2 else none

theorem drainFuel_sound (F f a b d : Nat) (z : HighLevelState)
    (h : drainFuel F f a b d = some z) : drainB a b d = some z := by
  induction f generalizing a b d with
  | zero => simp [drainFuel] at h
  | succ f ih =>
    rw [drainFuel] at h
    rw [drainB]
    by_cases hb : b = 0
    · simpa only [if_pos hb] using h
    · simp only [if_neg hb, Option.bind_eq_some_iff] at h
      obtain ⟨p,hp,hd⟩ := h
      have hs := evalAFuel_sound F a (b-1) (d+2*b+3) p hp
      simp only [if_neg hb, hs, Option.bind_some]
      by_cases hlt : p.2.1 < b
      · simp only [if_pos hlt] at hd ⊢
        exact ih p.1 p.2.1 p.2.2 hd
      · simp [hlt] at hd

def nextFuel (F : Nat) : HighLevelState → Option HighLevelState
| .D a d =>
    if a = 0 then
      if d % 2 = 1 then drainFuel F F (d+1) 2 2 else some (.D d 7)
    else if d % 2 = 1 ∧ a ≥ d+5 then drainFuel F F (a-d-5) (d+3) 5
    else if d % 2 = 0 ∧ a ≥ d+3 then drainFuel F F (a-d-2) (d+2) 2
    else if a % 2 = 1 then none
    else if a = d+2 then drainFuel F F 0 a 2
    else if d % 2 = 1 then drainFuel F F (d+4-a) (a-1) 3
    else (evalAFuel F (d+1-a) a (2*a+5)).bind fun p =>
      drainFuel F F p.1 p.2.1 p.2.2

theorem nextFuel_sound (F : Nat) (s z : HighLevelState)
    (h : nextFuel F s = some z) : highLevelNext s = some z := by
  rcases s with ⟨a,d⟩
  simp only [nextFuel, highLevelNext] at h ⊢
  by_cases h0 : a = 0
  · simp only [if_pos h0] at h ⊢
    by_cases hd : d % 2 = 1
    · simp only [if_pos hd] at h ⊢
      exact drainFuel_sound F F _ _ _ z h
    · simpa only [if_neg hd] using h
  · simp only [if_neg h0] at h ⊢
    by_cases h1 : d % 2 = 1 ∧ a ≥ d+5
    · simp only [if_pos h1] at h ⊢
      exact drainFuel_sound F F _ _ _ z h
    · simp only [if_neg h1] at h ⊢
      by_cases h2 : d % 2 = 0 ∧ a ≥ d+3
      · simp only [if_pos h2] at h ⊢
        exact drainFuel_sound F F _ _ _ z h
      · simp only [if_neg h2] at h ⊢
        by_cases h3 : a % 2 = 1
        · simp [h3] at h
        · simp only [if_neg h3] at h ⊢
          by_cases h4 : a = d+2
          · simp only [if_pos h4] at h ⊢
            exact drainFuel_sound F F _ _ _ z h
          · simp only [if_neg h4] at h ⊢
            by_cases h5 : d % 2 = 1
            · simp only [if_pos h5] at h ⊢
              exact drainFuel_sound F F _ _ _ z h
            · simp only [if_neg h5, Option.bind_eq_some_iff] at h ⊢
              obtain ⟨p,hp,hd⟩ := h
              exact ⟨p,evalAFuel_sound F _ _ _ p hp,drainFuel_sound F F _ _ _ z hd⟩

def checkedFrom (F : Nat) : Nat → HighLevelState → Option HighLevelState
| 0, s => some s
| k+1, s => if safe s then (nextFuel F s).bind (checkedFrom F k) else none

def certifiedPrefix (t : Nat) (s : HighLevelState) : Prop :=
  run t = some s ∧ ∀ i a d, i < t → run i = some (.D a d) → safe (.D a d) = true

theorem prefix_zero : certifiedPrefix 0 (.D 0 7) := by
  constructor
  · rfl
  · intro i a d hi; omega

theorem checkedFrom_sound (F k t : Nat) (s z : HighLevelState)
    (hr : run t = some s) (hc : checkedFrom F k s = some z) :
    run (t+k) = some z ∧ ∀ i a d, t ≤ i → i < t+k → run i = some (.D a d) → safe (.D a d) = true := by
  induction k generalizing t s with
  | zero =>
    simp only [checkedFrom, Option.some.injEq] at hc
    subst s
    constructor
    · simpa using hr
    · intro i a d hti hi; omega
  | succ k ih =>
    simp only [checkedFrom] at hc
    split at hc
    next hs =>
      simp only [Option.bind_eq_some_iff] at hc
      obtain ⟨p,hp,hck⟩ := hc
      have hrp : run (t+1) = some p := by simpa [run, hr] using nextFuel_sound F s p hp
      obtain ⟨hrz, hsafe⟩ := ih (t+1) p hrp hck
      constructor
      · simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrz
      · intro i a d hti hi hri
        by_cases hit : i = t
        · subst i
          have he := hr.symm.trans hri
          cases he
          exact hs
        · exact hsafe i a d (by omega) (by omega) hri
    next _ => contradiction

theorem prefix_advance {F t k : Nat} {s z : HighLevelState}
    (h : certifiedPrefix t s) (hc : checkedFrom F k s = some z) :
    certifiedPrefix (t+k) z := by
  obtain ⟨hr,hs⟩ := h
  obtain ⟨hrz,hsafe⟩ := checkedFrom_sound F k t s z hr hc
  refine ⟨hrz,?_⟩
  intro i a d hi hri
  by_cases hlt : i < t
  · exact hs i a d hlt hri
  · exact hsafe i a d (by omega) hi hri

theorem safe_excludes_strip (n a d : Nat) (hn : 10 ≤ n)
    (hlo : 3^(n-1)-3 ≤ min a d) (hs : safe (.D a d) = true)
    (ht : thinStrip a d n) : False := by
  have hp : 3^9 ≤ 3^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h9 : 3^9 = 19683 := by decide
  have hm : 19680 ≤ min a d := by omega
  have h2 : 2^(n-1) ≤ 3^(n-1) := Nat.pow_le_pow_left (by decide) _
  have hk : n-1 ≤ (min a d+3).log2 :=
    (Nat.le_log2 (by omega)).2 (by omega)
  simp only [safe, decide_eq_true_eq] at hs
  unfold thinStrip at ht
  dsimp at ht
  rcases hs with hsmall | ⟨hf,hg⟩
  · omega
  · rcases ht with h | h
    · rcases hf with h' | h' <;> omega
    · rcases hg with h' | h' <;> omega

theorem strip_mass_le (N n a d : Nat) (hn : n ≤ N)
    (hhi : min a d + 3 < 3^n) (hs : thinStrip a d n) :
    a+d ≤ 14*3^N + 35*N+89 := by
  have hp : 3^n ≤ 3^N := Nat.pow_le_pow_right (by decide) hn
  have hsum : min a d + max a d = a+d := by omega
  unfold thinStrip at hs
  dsimp at hs
  rcases hs with h | h <;> omega

theorem cutoff_sound (N T x y : Nat) (hp : certifiedPrefix T (.D x y))
    (hcut : 14*3^N + 35*N+89 < x+y)
    (t a d n : Nat) (hroot : run t = some (.D a d))
    (hn : 10 ≤ n) (hnN : n ≤ N)
    (hlo : 3^(n-1)-3 ≤ min a d) (hhi : min a d+3 < 3^n)
    (hs : thinStrip a d n) : False := by
  obtain ⟨hr,hsafe⟩ := hp
  by_cases ht : t < T
  · exact safe_excludes_strip n a d hn hlo (hsafe t a d ht hroot) hs
  · have hmono := run_mass_mono T t x y a d (by omega) hr hroot
    have hmass := strip_mass_le N n a d hnN hhi hs
    omega

/-- Finite-depth exclusion composed with the authentic machine's accepted
all-scale halting criterion. No arbitrary-precision oracle is needed. -/
theorem target_halt_implies_deeper {N T x y : Nat}
    (hp : certifiedPrefix T (.D x y))
    (hcut : 14*3^N + 35*N+89 < x+y)
    (hh : BusyBeaver.IsHalt target) :
    ∃ t u v n, run t = some (.D u v) ∧ N+1 ≤ n ∧
      3^(n-1)-3 ≤ min u v ∧ min u v+3 < 3^n ∧ thinStrip u v n := by
  obtain ⟨t,u,v,n,hroot,hn,hlo,hhi,hs⟩ := target_halt_implies_thin_strip hh
  by_cases hnN : n ≤ N
  · exact (cutoff_sound N T x y hp hcut t u v n hroot hn hnN hlo hhi hs).elim
  · exact ⟨t,u,v,n,hroot,by omega,hlo,hhi,hs⟩

#print axioms evalAFuel_sound
#print axioms drainFuel_sound
#print axioms nextFuel_sound
#print axioms prefix_zero
#print axioms prefix_advance
#print axioms safe_excludes_strip
#print axioms cutoff_sound
#print axioms target_halt_implies_deeper

end BB6.Agent48RootPrefix
