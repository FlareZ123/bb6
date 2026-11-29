import SignedDrift
import SignedInfinitePeriodNoGo

namespace Signed429
open SignedPairMacroBridge

theorem first_hit_exists (P : Nat → Prop) (k : Nat)
    (h : ∃ i, k≤i ∧ P i) : ∃ i, k≤i ∧ P i ∧ ∀ j, k≤j → j<i → ¬P j := by
  classical
  obtain ⟨i,hi,hP⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hmin : ∃ j, k≤j ∧ j<i ∧ P j
    · obtain ⟨j,hj,hji,hPj⟩ := hmin
      exact ih j hji hj hPj
    · exact ⟨i,hi,hP,fun j hj hji hPj => hmin ⟨j,hj,hji,hPj⟩⟩

noncomputable def firstHit (P : Nat → Prop) (h : ∀ k, ∃ i, k≤i ∧ P i) (k : Nat) : Nat :=
  Classical.choose (first_hit_exists P k (h k))

theorem firstHit_spec (P : Nat → Prop) (h : ∀ k, ∃ i, k≤i ∧ P i) (k : Nat) :
    k≤firstHit P h k ∧ P (firstHit P h k) ∧ ∀ j, k≤j → j<firstHit P h k → ¬P j :=
  Classical.choose_spec (first_hit_exists P k (h k))

noncomputable def pairIndices (P : Nat → Prop) (h : ∀ k, ∃ i, k≤i ∧ P i) : Nat → Nat
  | 0 => firstHit P h 0
  | n+1 => firstHit P h (pairIndices P h n + 1)

theorem pairIndices_step (P : Nat → Prop) (h : ∀ k, ∃ i, k≤i ∧ P i) (n : Nat) :
    pairIndices P h n < pairIndices P h (n+1) ∧ P (pairIndices P h (n+1)) ∧
      ∀ j, pairIndices P h n < j → j < pairIndices P h (n+1) → ¬P j := by
  have hspec := firstHit_spec P h (pairIndices P h n+1)
  change _ ∧ _ ∧ _
  rw [pairIndices]
  exact ⟨by omega,hspec.2.1,fun j hj hj' => hspec.2.2 j (by omega) hj'⟩

theorem pairIndices_hit (P : Nat → Prop) (h : ∀ k, ∃ i, k≤i ∧ P i) (n : Nat) : P (pairIndices P h n) := by
  cases n with
  | zero => exact (firstHit_spec P h 0).2.1
  | succ n => exact (pairIndices_step P h n).2.1

theorem pairIndices_gaps (P : Nat → Prop) (h : ∀ k, ∃ i, k≤i ∧ P i)
    (hf : ∀ k, ∃ i, k≤i ∧ ¬P i) :
    ∀ n, ∃ i, n≤i ∧ pairIndices P h i+1 < pairIndices P h (i+1) := by
  intro n
  classical
  by_cases hex : ∃ i, n≤i ∧ pairIndices P h i+1 < pairIndices P h (i+1)
  · exact hex
  exfalso
  have hn : ∀ i, n≤i → pairIndices P h (i+1) ≤ pairIndices P h i+1 := by
    intro i hi
    by_cases hh : pairIndices P h i+1 < pairIndices P h (i+1)
    · exact False.elim (hex ⟨i,hi,hh⟩)
    · omega
  have he : ∀ k, pairIndices P h (n+k)=pairIndices P h n+k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hl := (pairIndices_step P h (n+k)).1
      have hr := hn (n+k) (by omega)
      rw [Nat.add_succ]
      change pairIndices P h (n+k) < pairIndices P h (n+k+1) at hl
      change pairIndices P h (n+k+1) = pairIndices P h n+(k+1)
      omega
  obtain ⟨i,hi,hnot⟩ := hf (pairIndices P h n)
  have he' := he (i-pairIndices P h n)
  have hp := pairIndices_hit P h (n+(i-pairIndices P h n))
  exact hnot (by rwa [he',show pairIndices P h n+(i-pairIndices P h n)=i by omega] at hp)

theorem int_f_to_nat {u D v E : Int} (hs : Safe u D) (hs' : Safe v E)
    (h : Block u D v E) (hf : 2*v=u) :
    u.toNat%2=0 ∧ v.toNat=u.toNat/2 ∧ E.toNat=D.toNat+3*u.toNat+3 := by
  rcases hs with ⟨hu,hD,_⟩
  rcases hs' with ⟨hv,hE,_⟩
  cases h <;> omega

theorem int_pair_to_nat {u D v E : Int} (hs : Safe u D) (hs' : Safe v E)
    (h : Block u D v E) (hp : 2*v≠u) :
    (u.toNat%2=1 ∧ D.toNat%8=0 ∧ v.toNat=u.toNat+(D.toNat+8)/8 ∧ E.toNat=D.toNat/4+4) ∨
    (u.toNat%2=0 ∧ D.toNat%8=4 ∧ v.toNat=u.toNat+(D.toNat+20)/8 ∧ E.toNat=D.toNat/4-1) := by
  rcases hs with ⟨hu,hD,_⟩
  rcases hs' with ⟨hv,hE,_⟩
  cases h with
  | f _ h _ _ => contradiction
  | ef _ _ _ _ => left; omega
  | sf _ _ _ _ => right; omega

theorem frun_parity_local {m u d v E : Nat} (h : FRun m u d v E) : E%2=(d+m)%2 := by
  induction h with
  | zero => simp
  | step hu _ ih => omega

theorem interval_frun (u D : Nat → Int) (hs : ∀ n, Safe (u n) (D n))
    (h : ∀ n, Block (u n) (D n) (u (n+1)) (D (n+1))) (k m : Nat)
    (hf : ∀ i, k≤i → i<k+m → 2*u (i+1)=u i) :
    FRun m (u k).toNat (D k).toNat (u (k+m)).toNat (D (k+m)).toNat := by
  induction m generalizing k with
  | zero => simpa using FRun.zero (u k).toNat (D k).toNat
  | succ m ih =>
    obtain ⟨hu,hv,hE⟩ := int_f_to_nat (hs k) (hs (k+1)) (h k) (hf k (by omega) (by omega))
    have hr := ih (k+1) (fun i hi hi' => hf i (by omega) (by omega))
    rw [hv,hE,show k+1+m=k+(m+1) by omega] at hr
    exact FRun.step hu hr

theorem pair_input_even {u D v E : Int} (hs : Safe u D) (hs' : Safe v E)
    (h : Block u D v E) (hp : 2*v≠u) : D.toNat%2=0 := by
  rcases int_pair_to_nat hs hs' h hp with he|he <;> omega

theorem pair_output_even {u D v E : Int} (hs : Safe u D) (hs' : Safe v E)
    (h : Block u D v E) (hp : 2*v≠u) : E.toNat%2=0 := by
  rcases int_pair_to_nat hs hs' h hp with he|he <;> omega

theorem pair_interval (u D : Nat → Int) (hs : ∀ n, Safe (u n) (D n))
    (h : ∀ n, Block (u n) (D n) (u (n+1)) (D (n+1))) (k l : Nat)
    (hkl : k<l) (hp : 2*u (k+1)≠u k) (hp' : 2*u (l+1)≠u l)
    (hf : ∀ i, k<i → i<l → 2*u (i+1)=u i) :
    PairRun (decide ((u k).toNat%2=1)) ((l-(k+1))/2+1)
      (u k).toNat (D k).toNat (u l).toNat (D l).toNat := by
  let m := l-(k+1)
  have hm : k+1+m=l := by omega
  have hr := interval_frun u D hs h (k+1) m (fun i hi hi' => hf i (by omega) (by omega))
  rw [hm] at hr
  have hpar := frun_parity_local hr
  have he := pair_output_even (hs k) (hs (k+1)) (h k) hp
  have he' := pair_input_even (hs l) (hs (l+1)) (h l) hp'
  have hm2 : 2*((m/2+1)-1)=m := by omega
  change PairRun _ (m/2+1) _ _ _ _
  rcases int_pair_to_nat (hs k) (hs (k+1)) (h k) hp with ⟨hu,hD,hv,hE⟩|⟨hu,hD,hv,hE⟩
  · rw [hv,hE,←hm2] at hr
    have ht : decide ((u k).toNat%2=1)=true := by simp [hu]
    rw [ht]
    exact PairRun.e (by omega) hu hD hr
  · rw [hv,hE,←hm2] at hr
    have ht : decide ((u k).toNat%2=1)=false := by simp [hu]
    rw [ht]
    exact PairRun.s (by omega) hu hD hr

/-- Every infinite safe signed block path yields an exact pair-indexed path,
with a positive F gap arbitrarily far along it. -/
theorem infinite_pair_extraction (u D : Nat → Int) (hs0 : Safe (u 0) (D 0))
    (h : ∀ n, Block (u n) (D n) (u (n+1)) (D (n+1))) :
    ∃ p : Nat → Nat, (∀ n, p n<p (n+1)) ∧
      (∀ n, 2*u (p n+1)≠u (p n)) ∧
      (∀ n i, p n<i → i<p (n+1) → 2*u (i+1)=u i) ∧
      (∀ n, PairRun (decide ((u (p n)).toNat%2=1)) ((p (n+1)-(p n+1))/2+1)
        (u (p n)).toNat (D (p n)).toNat (u (p (n+1))).toNat (D (p (n+1))).toNat) ∧
      ∀ n, ∃ i, n≤i ∧ 1<(p (i+1)-(p i+1))/2+1 := by
  classical
  have hs : ∀ n, Safe (u n) (D n) := by
    intro n
    induction n with
    | zero => exact hs0
    | succ n ih => exact safe_block ih (h n)
  let P := fun i => 2*u (i+1)≠u i
  obtain ⟨hf,hp⟩ := infinite_mixed u D hs0 h
  let p := pairIndices P hp
  have hstep := pairIndices_step P hp
  have hhit := pairIndices_hit P hp
  have hrun : ∀ n, PairRun (decide ((u (p n)).toNat%2=1)) ((p (n+1)-(p n+1))/2+1)
        (u (p n)).toNat (D (p n)).toNat (u (p (n+1))).toNat (D (p (n+1))).toNat := by
    intro n
    exact pair_interval u D hs h (p n) (p (n+1)) (hstep n).1 (hhit n) (hhit (n+1))
      (fun i hi hi' => by have hn := (hstep n).2.2 i hi hi'; exact Classical.not_not.mp hn)
  have hbetween : ∀ n i, p n<i → i<p (n+1) → 2*u (i+1)=u i := by
    intro n i hi hi'
    exact Classical.not_not.mp ((hstep n).2.2 i hi hi')
  refine ⟨p,fun n => (hstep n).1,hhit,hbetween,hrun,?_⟩
  intro n
  obtain ⟨i,hi,hgap⟩ := pairIndices_gaps P hp (fun k => by
    obtain ⟨j,hj,hF⟩ := hf k
    exact ⟨j,hj,fun hn => hn hF⟩) n
  change p i+1<p (i+1) at hgap
  have hgap' : 2 ≤ p (i+1)-(p i+1) := by
    -- A nonempty F run has even length because both pair endpoints have even D.
    have hlt : p i < p (i+1) := (hstep i).1
    have hr := interval_frun u D hs h (p i+1) (p (i+1)-(p i+1)) (fun j hj hj' => by
      have hj1 : p i < j := by omega
      have hj2 : j < p (i+1) := by omega
      have hn := (hstep i).2.2 j hj1 hj2
      exact Classical.not_not.mp hn)
    have heq : p i+1+(p (i+1)-(p i+1))=p (i+1) := by omega
    rw [heq] at hr
    have hpar := frun_parity_local hr
    have he := pair_output_even (hs (p i)) (hs (p i+1)) (h (p i)) (hhit i)
    have he' := pair_input_even (hs (p (i+1))) (hs (p (i+1)+1)) (h (p (i+1))) (hhit (i+1))
    omega
  exact ⟨i,hi,by omega⟩

/-- No infinite safe signed block orbit has eventually periodic pair gaps.
The indices are consecutive pairs, with no skipped pair, by construction. -/
theorem infinite_safe_block_gap_aperiodic (u D : Nat → Int) (hs0 : Safe (u 0) (D 0))
    (h : ∀ n, Block (u n) (D n) (u (n+1)) (D (n+1))) :
    ∃ p : Nat → Nat, (∀ n, p n < p (n+1)) ∧
      (∀ n, 2*u (p n+1)≠u (p n)) ∧
      (∀ n i, p n<i → i<p (n+1) → 2*u (i+1)=u i) ∧
      ∀ N q, 0<q → ¬ (∀ n, N≤n →
        (p (n+q+1)-(p (n+q)+1))/2+1 = (p (n+1)-(p n+1))/2+1) := by
  obtain ⟨p,hstep,hhit,hbetween,hrun,hlarge⟩ := infinite_pair_extraction u D hs0 h
  let g := fun n => (p (n+1)-(p n+1))/2+1
  let t := fun n => decide ((u (p n)).toNat%2=1)
  let U := fun n => (u (p n)).toNat
  let E := fun n => (D (p n)).toNat
  refine ⟨p,hstep,hhit,hbetween,?_⟩
  intro N q hq hper
  exact source_no_eventually_periodic_pair_orbit g t U E hrun hlarge N q hq
    (fun i => by
      have he := hper (N+i) (by omega)
      simpa [g, Nat.add_assoc] using he)

/-- The branch-29 feeder's actual raw inverse trajectories, if infinite,
carry the same nonperiodic gap sequence in the source compression. -/
theorem feeder_raw_gap_aperiodic (a b : Nat → Int) (c : Int) (hc : 4≤c)
    (ha : a 0=29-32*c) (hb : b 0=55-64*c)
    (h : ∀ n, Raw (a n) (b n) (a (n+1)) (b (n+1))) :
    let u := fun n => cu (a (indices a b n))
    let D := fun n => cd (a (indices a b n)) (b (indices a b n))
    ∃ p : Nat → Nat, (∀ n, p n < p (n+1)) ∧
      (∀ n, 2*u (p n+1)≠u (p n)) ∧
      (∀ n i, p n<i → i<p (n+1) → 2*u (i+1)=u i) ∧
      ∀ N q, 0<q → ¬ (∀ n, N≤n →
        (p (n+q+1)-(p (n+q)+1))/2+1 = (p (n+1)-(p n+1))/2+1) := by
  dsimp only
  have hs := (feeder_infinite_mixed a b c hc ha hb h).1 0
  exact infinite_safe_block_gap_aperiodic _ _ hs
    (fun n => nextIndex_block a b h (indices a b n))

#print axioms infinite_pair_extraction
#print axioms infinite_safe_block_gap_aperiodic
#print axioms feeder_raw_gap_aperiodic

end Signed429
