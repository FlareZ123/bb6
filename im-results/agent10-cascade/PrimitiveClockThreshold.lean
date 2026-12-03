import PrimitiveClockPotential
namespace BB6.Agent10.PrimitiveClock
open BB6Coverage

/-- The arithmetic-only residual obligation. It allows arbitrary reachable
    fatal heights at or below K, without requiring the machine to halt. -/
def LateFatalExcluded (K : Nat) : Prop :=
  ∀ H N, Reach 2 H → Band H N → Fatal H N → N≤K

def scoreEnvelope (N : Nat) := 48*(N+6)*4^N

theorem scoreEnvelope_mono {N K : Nat} (h : N≤K) : scoreEnvelope N≤scoreEnvelope K := by
  unfold scoreEnvelope
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 48 (by omega)) (Nat.pow_le_pow_right (by decide) h)

theorem literal_score_bound {K B : Nat} (hc : LateFatalExcluded K) (hB : scoreEnvelope K≤B)
    (n : Nat) (hh : HaltsAfter machine n) : n+2≤B := by
  obtain ⟨H,N,hr,hband,hf,hscore⟩ := blank_fatal_bound n hh
  exact Nat.le_trans hscore (Nat.le_trans (scoreEnvelope_mono (hc H N hr hband hf)) hB)

theorem pow_linear_five (a : Nat) (ha : 3≤a) : a+5≤2^a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : 3≤a
    · have h' := ih h
      rw [Nat.pow_succ]
      omega
    · have : a=2 := by omega
      subst a
      decide

/-- If the champion contains a stage of cost at least 4^(2^a-1), this
    threshold is sufficient; it is a symbolic integer, never evaluated. -/
def threshold (a : Nat) : Nat := 2^a-1-(a+8)/2

theorem threshold_score (a : Nat) (ha : 3≤a) : scoreEnvelope (threshold a)≤4^(2^a-1) := by
  let d := (a+8)/2
  let K := threshold a
  have hp := pow_linear_five a ha
  have hK : K+d=2^a-1 := by unfold K threshold d; omega
  have hgap : a+7≤2*d := by unfold d; omega
  have he : 4^d=2^(2*d) := by rw [Nat.pow_mul]
  have hp2 := Nat.pow_le_pow_right (n:=2) (by decide) hgap
  have hcoef : 48*(K+6)≤2^(a+7) := by
    rw [Nat.pow_add]
    omega
  have hcoef' : 48*(K+6)≤4^d := by rw [he]; omega
  unfold scoreEnvelope
  change 48*(K+6)*4^K≤4^(2^a-1)
  rw [← hK,Nat.pow_add]
  calc
    _≤4^d*4^K := Nat.mul_le_mul_right _ hcoef'
    _=4^K*4^d := Nat.mul_comm ..

theorem literal_score_bound_at_champion_stage {a B : Nat} (ha : 3≤a)
    (hc : LateFatalExcluded (threshold a)) (hB : 4^(2^a-1)≤B)
    (n : Nat) (hh : HaltsAfter machine n) : n+2≤B :=
  literal_score_bound hc (Nat.le_trans (threshold_score a ha) hB) n hh

/-- Every finite run that fails has a first failure, and thus an exact
    halting time. This is purely logical: no halting oracle is asserted. -/
theorem halts_of_not_never (m : Machine) (h : ¬ NeverHalts m) : ∃ n, HaltsAfter m n := by
  classical
  have hex : ∃ k, run m k blank=none := by
    by_cases h' : ∃ k, run m k blank=none
    · exact h'
    · exfalso
      apply h
      intro n
      cases hr : run m n blank with
      | none => exact False.elim (h' ⟨n,hr⟩)
      | some c => rfl
  obtain ⟨k,hk⟩ := hex
  have hmin : ∀ k, run m k blank=none → ∃ n, HaltsAfter m n := by
    intro k
    induction k with
    | zero => intro hz; simp [run] at hz
    | succ k ih =>
      intro hz
      cases hr : run m k blank with
      | none => exact ih hr
      | some c => exact ⟨k,by simp [HaltsAfter,hr,hz]⟩
  exact hmin k hk

def literalTable : PartialMachine := fun s => some (machine s)

theorem literal_cover {K B : Nat} (hc : LateFatalExcluded K) (hB : scoreEnvelope K≤B) :
    Cover (DecidedBelow B) literalTable := by
  apply Cover.leaf
  intro m hm
  have he : m=machine := funext (fun s => hm s (machine s) rfl)
  subst m
  by_cases hn : NeverHalts machine
  · exact Or.inl hn
  · obtain ⟨n,hh⟩ := halts_of_not_never machine hn
    have hb := literal_score_bound hc hB n hh
    exact Or.inr ⟨n,by omega,hh⟩

-- The one-hole cylinder may also have an ordinary move in D0. Such
-- completions have no halting rows, hence no finite halting time.
def oneHole : PartialMachine := fun s => (machine s).map some

theorem machine_none_iff (s : Slot) : machine s=none ↔ s=(3,false) := by
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

theorem oneHole_no_halt_else (m : Machine) (hm : compatible oneHole m) (hs : m (3,false)≠none) :
    ∀ s, m s≠none := by
  intro s
  by_cases he : s=(3,false)
  · rwa [he]
  · have hn : machine s≠none := by intro hf; exact he ((machine_none_iff s).mp hf)
    cases h : machine s with
    | none => contradiction
    | some mv =>
      have hr : oneHole s=some (some mv) := by simp [oneHole,h]
      rw [hm s _ hr]
      simp

theorem never_of_no_halt_rows (m : Machine) (hm : ∀ s, m s≠none) : NeverHalts m := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hr : run m n blank with
    | none => simp [hr] at ih
    | some c =>
      have hn := hm (readSlot c)
      cases hs : m (readSlot c) with
      | none => contradiction
      | some mv => simp [run,hr,rawStep,hs]

theorem oneHole_default (m : Machine) (hm : compatible oneHole m) (hs : m (3,false)=none) : m=machine := by
  funext s
  cases h : machine s with
  | none => rwa [(machine_none_iff s).mp h]
  | some mv => exact hm s _ (by simp [oneHole,h])

theorem oneHole_cover {K B : Nat} (hc : LateFatalExcluded K) (hB : scoreEnvelope K≤B) :
    Cover (DecidedBelow B) oneHole := by
  apply Cover.leaf
  intro m hm
  by_cases hs : m (3,false)=none
  · rw [oneHole_default m hm hs]
    exact (literal_cover hc hB).sound machine (by intro s t h; exact Option.some.inj h)
  · exact Or.inl (never_of_no_halt_rows m (oneHole_no_halt_else m hm hs))

#print axioms threshold_score
#print axioms literal_score_bound_at_champion_stage
#print axioms oneHole_cover
end BB6.Agent10.PrimitiveClock
