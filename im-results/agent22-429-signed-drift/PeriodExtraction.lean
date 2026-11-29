import Lean

namespace BB429PeriodExtraction

/-- A forward period on the whole one-sided tail. -/
def Period {α : Type} (f : Nat → α) (p : Nat) : Prop :=
  0 < p ∧ ∀ i, f (i+p) = f i

theorem least_period {α : Type} (f : Nat → α) (p : Nat) (hp : Period f p) :
    ∃ n, Period f n ∧ ∀ d, 0 < d → d < n → ¬ Period f d := by
  classical
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hs : ∃ d, d < p ∧ Period f d
    · obtain ⟨d, hdp, hd⟩ := hs
      exact ih d hdp hd
    · exact ⟨p, hp, fun d _ hlt hd => hs ⟨d,hlt,hd⟩⟩

theorem period_mul {α : Type} {f : Nat → α} {p : Nat}
    (hp : Period f p) (i : Nat) : ∀ k, f (i+p*k) = f i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hp.2, ih]

theorem value_mod {α : Type} {f : Nat → α} {p : Nat}
    (hp : Period f p) (i : Nat) : f i = f (i%p) := by
  have he := Nat.mod_add_div i p
  have h := period_mul hp (i%p) (i/p)
  rwa [he] at h

/-- Translation modulo p is injective on the canonical residues. -/
theorem residue_translate_inj {p a b k : Nat} (ha : a < p) (hb : b < p)
    (h : (a+k)%p = (b+k)%p) : a = b := by
  have hk := Nat.mod_lt k (by omega : 0 < p)
  rw [← Nat.add_mod_mod a k p, ← Nat.add_mod_mod b k p] at h
  let r := k%p
  change (a+r)%p=(b+r)%p at h
  have hr : r<p := hk
  by_cases h1 : a+r < p
  · rw [Nat.mod_eq_of_lt h1] at h
    by_cases h2 : b+r < p
    · rw [Nat.mod_eq_of_lt h2] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : b+r≥p), Nat.mod_eq_of_lt (by omega : b+r-p<p)] at h
      omega
  · rw [Nat.mod_eq_sub_mod (by omega : a+r≥p), Nat.mod_eq_of_lt (by omega : a+r-p<p)] at h
    by_cases h2 : b+r < p
    · rw [Nat.mod_eq_of_lt h2] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : b+r≥p), Nat.mod_eq_of_lt (by omega : b+r-p<p)] at h
      omega

/-- Any backward-index operation satisfying the modular predecessor identity
    separates every pair of distinct phases of a least positive period. -/
theorem least_period_separates {α : Type} {f : Nat → α} {p : Nat}
    (hp : Period f p) (hmin : ∀ d, 0<d → d<p → ¬ Period f d)
    (back : Nat → Fin p → Fin p)
    (hb : ∀ k a, ((back k a).val+k)%p = a.val)
    (a b : Fin p) (hab : a ≠ b) :
    ∃ k, 0<k ∧ k≤p ∧ f (back k a).val ≠ f (back k b).val := by
  classical
  by_cases hn : ∃ k, 0<k ∧ k≤p ∧ f (back k a).val ≠ f (back k b).val
  · exact hn
  exfalso
  have heq : ∀ k, 0<k → k≤p → f (back k a).val = f (back k b).val := by
    intro k hk1 hk2
    by_cases he : f (back k a).val = f (back k b).val
    · exact he
    · exact False.elim (hn ⟨k,hk1,hk2,he⟩)
  have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have makePeriod (a b : Fin p) (hlt : a.val < b.val)
      (hall : ∀ k, 0<k → k≤p → f (back k a).val = f (back k b).val) : False := by
    let d := b.val-a.val
    have hd : 0<d := by dsimp [d]; omega
    have hdp : d<p := by dsimp [d]; omega
    apply hmin d hd hdp
    refine ⟨hd, ?_⟩
    intro i
    let r := i%p
    have hr : r<p := Nat.mod_lt _ hp.1
    let k := if r<a.val then a.val-r else p+a.val-r
    have hk : 0<k ∧ k≤p := by dsimp [k]; split <;> omega
    have hka : (r+k)%p=a.val := by
      dsimp [k]
      split
      · have h : r+(a.val-r)=a.val := by omega
        rw [h,Nat.mod_eq_of_lt a.isLt]
      · have h : r+(p+a.val-r)=a.val+p := by omega
        rw [h,Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt]
    have hleft : (back k a).val=r :=
      residue_translate_inj (back k a).isLt hr ((hb k a).trans hka.symm)
    have hkb : ((r+d)%p+k)%p=b.val := by
      rw [Nat.mod_add_mod, Nat.add_right_comm r d k, ← Nat.mod_add_mod, hka]
      have h : a.val+d=b.val := by dsimp [d]; omega
      rw [h,Nat.mod_eq_of_lt b.isLt]
    have hright : (back k b).val=(r+d)%p :=
      residue_translate_inj (back k b).isLt (Nat.mod_lt _ hp.1) ((hb k b).trans hkb.symm)
    have hs := hall k hk.1 hk.2
    rw [hleft,hright] at hs
    rw [value_mod hp (i+d),value_mod hp i]
    rw [← Nat.mod_add_mod]
    exact hs.symm
  by_cases hlt : a.val < b.val
  · exact makePeriod a b hlt heq
  · exact makePeriod b a (by omega) (fun k h1 h2 => (heq k h1 h2).symm)

/-- A Boolean type whose transition is determined by the periodic gap
    sequence must repeat after one period, or globally flip after one period.
    The latter implies that two periods give a typed period. -/
theorem type_period_or_flip {g : Nat → Nat} {t : Nat → Bool} {p : Nat}
    (hp : Period g p)
    (ht : ∀ i, t (i+1) = if g i%2=0 then t i else !(t i)) :
    (∀ i, t (i+p)=t i) ∨ (∀ i, t (i+p)= !(t i)) := by
  by_cases h : t p=t 0
  · left
    intro i
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [Nat.succ_add, ht, ht, hp.2, ih]
  · right
    have h0 : t p= !(t 0) := by cases h1:t p <;> cases h2:t 0 <;> simp_all
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      rw [Nat.succ_add, ht, ht, hp.2, ih]
      split <;> simp_all

theorem flip_double_period {t : Nat → Bool} {p : Nat}
    (h : ∀ i, t (i+p)= !(t i)) : ∀ i, t (i+(p+p))=t i := by
  intro i
  rw [← Nat.add_assoc,h,h]
  simp

/-- A fixed finite threshold is always eventually beaten by the scale
    power of a nonempty word with positive exponents. -/
theorem exists_power_above {M B : Nat} (hM : 2≤M) : ∃ n, B<M^n :=
  ⟨B, Nat.lt_pow_self (by omega)⟩

#print axioms least_period
#print axioms least_period_separates
#print axioms type_period_or_flip
#print axioms flip_double_period
#print axioms exists_power_above

end BB429PeriodExtraction
