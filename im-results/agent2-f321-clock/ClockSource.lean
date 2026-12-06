import ClockBulk
import F321BackwardBarrier

namespace BB6.Agent2F321Clock
open BB6.Agent31F321Density

theorem Edge.toSource {a d k A D : Nat} (h : Edge a d k A D) : CounterMove a d A D := by
  cases h with
  | high =>
    have h := CounterMove.high (A+d+2) d (by omega)
    have he : A+d+2-d-2=A := by omega
    simpa [he] using h
  | equal => exact .equal a
  | far => exact .far a d (by omega) (by omega)
  | middle =>
    by_cases hp : (d-a)%2=0
    · simpa [hp] using CounterMove.middleEven a d (by omega) (by omega) hp
    · have hq : (d-a)%2=1 := by omega
      simpa [hp] using CounterMove.middleOdd a d (by omega) (by omega) hq

theorem CounterMove.toEdge {a d A D : Nat} (h : CounterMove a d A D) :
    ∃ k, Edge a d k A D := by
  cases h with
  | high hg =>
    have he : a-d-2+d+2=a := by omega
    exact ⟨_,he ▸ Edge.high (a-d-2) d⟩
  | equal => exact ⟨_,.equal a⟩
  | far => exact ⟨_,.far a d (by omega) (by omega)⟩
  | middleEven =>
    have hp : (d-a)%2=0 := by omega
    exact ⟨_,by simpa [hp] using Edge.middle a d (by omega) (by omega)⟩
  | middleOdd =>
    have hp : (d-a)%2=1 := by omega
    exact ⟨_,by simpa [hp] using Edge.middle a d (by omega) (by omega)⟩

theorem source_prepend {a d b e A D j : Nat}
    (h : CounterMove a d b e) (g : CounterReach b e j A D) :
    CounterReach a d (j+1) A D := by
  induction g with
  | nil => exact .step .nil h
  | step g hs ih => exact .step ih hs

theorem Trace.toSource {a d t A D : Nat} (h : Trace a d t A D) :
    ∃ j, CounterReach a d j A D := by
  induction h with
  | nil => exact ⟨0,.nil⟩
  | cons he ht ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j+1,source_prepend he.toSource hj⟩

theorem source_toTrace {a d j A D : Nat} (h : CounterReach a d j A D) :
    ∃ t, Trace a d t A D := by
  induction h with
  | nil => exact ⟨0,.nil _ _⟩
  | step hr he ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨k,hk⟩ := CounterMove.toEdge he
    exact ⟨t+k,ht.append (.cons hk (.nil _ _))⟩

/-- All previously proved source-counter exclusions apply to physical halts,
    with exact ordinary and attempted primitive clocks. -/
theorem literal_halt_source_terminal {n : Nat} (h : BB6Coverage.HaltsAfter literal n) :
    ∃ D j, CounterReach 1 1 j (D+1) D ∧
      6*D*D+20*D+95≤n+1 ∧
      15*(n+1)≤2*(2*D+6)^3+120*D*D+372*D+715 := by
  obtain ⟨D,t,ht,hn,hp⟩ := literal_terminal_sharp h
  obtain ⟨j,hj⟩ := ht.toSource
  refine ⟨D,j,hj,?_,hp⟩
  unfold haltCost at hn
  omega

def upper15 (D : Nat) := 2*(2*D+6)^3+120*D*D+372*D+715

theorem upper15_mono {D E : Nat} (h : D≤E) : upper15 D≤upper15 E := by
  have h1 : 2*D+6≤2*E+6 := by omega
  have h2 := Nat.pow_le_pow_left h1 3
  have h3 := Nat.mul_le_mul h h
  unfold upper15
  simp only [Nat.mul_assoc]
  omega

/-- A score-B proof needs only exclude source terminal parameters above the
    supplied cutoff, not prove all terminal parameters unreachable. -/
theorem literal_decided_of_source_cutoff (B L : Nat) (hB : upper15 L≤15*B)
    (h : ∀ D j, CounterReach 1 1 j (D+1) D → D≤L) :
    BB6Coverage.DecidedBelow B literal := by
  classical
  by_cases hn : BB6Coverage.NeverHalts literal
  · exact Or.inl hn
  · right
    unfold BB6Coverage.NeverHalts at hn
    obtain ⟨k,hk⟩ := Classical.not_forall.mp hn
    have hs : ∃ n, BB6Coverage.HaltsAfter literal n := by
      induction k with
      | zero => simp [BB6Coverage.run] at hk
      | succ k ih =>
        cases hr : BB6Coverage.run literal k BB6Coverage.blank with
        | none => exact ih (by simp [hr])
        | some c =>
          exact ⟨k,by simp [BB6Coverage.HaltsAfter,hr]; cases he : BB6Coverage.run literal (k+1) BB6Coverage.blank <;> simp_all⟩
    obtain ⟨n,hs⟩ := hs
    obtain ⟨D,j,hj,hl,hu⟩ := literal_halt_source_terminal hs
    have hm := upper15_mono (h D j hj)
    change 15*(n+1)≤upper15 D at hu
    exact ⟨n,by omega,hs⟩

/-- Exact source reachability is sufficient as well as necessary. -/
theorem source_terminal_halts {D j : Nat} (h : CounterReach 1 1 j (D+1) D) :
    ∃ n, BB6Coverage.HaltsAfter literal n ∧
      6*D*D+20*D+95≤n+1 ∧ 15*(n+1)≤upper15 D := by
  obtain ⟨t,ht⟩ := source_toTrace h
  let n := 70+t+haltCost D
  have hn : BB6Coverage.HaltsAfter literal n :=
    (literal_clock n).mpr ⟨D,t,ht,rfl⟩
  refine ⟨n,hn,?_,terminal_score_sharp ht rfl⟩
  unfold n haltCost
  omega

#print axioms literal_halt_source_terminal
#print axioms literal_decided_of_source_cutoff
#print axioms source_terminal_halts
end BB6.Agent2F321Clock
