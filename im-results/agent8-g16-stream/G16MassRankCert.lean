import G16MassCompressed

namespace G16MassRankCert
open G16MassWords G16MassBridge G16MassRoot G16MassFinite G16MassPeriodicCert G16MassLengthCert G16MassCompressed

/-- Two prefixes of one ultimately periodic stream, of equal finite
length, have equal contents. This does not evaluate the stream. -/
theorem represented_eq {p q w z : List Nat} (hw : Represents p q w)
    (hz : Represents p q z) (hl : w.length=z.length) : w=z := by
  obtain ⟨t,ht⟩ := represented_compare hw hz (by omega)
  have he := congrArg List.length ht
  simp only [List.length_append] at he
  have hn : t.length=0 := by omega
  have ht0 : t=[] := List.length_eq_zero_iff.mp hn
  simpa [ht0] using ht.symm

/-- Exact rank propagation through a checked seed, a symbolic number
of cycles, and a checked partial cycle. -/
theorem output_length_exact {p q p' q' w rem out : List Nat}
    {s c m x a y b : Nat}
    (hseed : G16MassWords.run 0 0 (p++repeatWord q s)=(x,a,p'))
    (hcycle : G16MassWords.run x a (repeatWord q c)=(x,a,q'))
    (hrem : G16MassWords.run x a rem=(y,b,out))
    (hr : Pref rem (repeatWord q c))
    (hw : Represents p q w)
    (hl : w.length=p.length+s*q.length+m*(c*q.length)+rem.length) :
    (massNext w).length=p'.length+m*q'.length+out.length := by
  let v := (p++repeatWord q s)++repeatWord (repeatWord q c) m++rem
  have hv : Represents p q v := partial_repr p q s c m rem hr
  have hvlen : w.length=v.length := by
    simpa [v,List.length_append,repeat_length,Nat.add_assoc] using hl
  have he := represented_eq hw hv hvlen
  rw [he]
  have hc := cycle_repeat x a (repeatWord q c) q' hcycle m
  have hrun : G16MassWords.run 0 0 v=(y,b,p'++repeatWord q' m++out) := by
    dsimp [v]
    rw [G16MassWords.run_append,G16MassWords.run_append,hseed]
    simp only [hc,hrem]
  unfold massNext
  rw [hrun]
  simp [List.length_append,repeat_length,Nat.add_assoc]

theorem short_length_exact {p q w rem out : List Nat} {s x a : Nat}
    (hr : Pref rem (p++repeatWord q s))
    (hrem : G16MassWords.run 0 0 rem=(x,a,out))
    (hw : Represents p q w) (hl : w.length=rem.length) :
    (massNext w).length=out.length := by
  rw [represented_eq hw ⟨s,hr⟩ hl]
  unfold massNext
  rw [hrem]

theorem iter_length_mono (d k j : Nat) (h : k≤j) :
    (iter d (rootPrefix k)).length≤(iter d (rootPrefix j)).length :=
  pref_length (iter_pref d (root_prefix_le k j h))

theorem sixAvoid_succ_end (d : Nat) (w : List Nat) :
    sixAvoid (d+1) w ↔ sixAvoid d w ∧ (iter d w).head?≠some 6 := by
  induction d generalizing w with
  | zero => simp [sixAvoid,iter]
  | succ d ih =>
    change (w.head?≠some 6 ∧ sixAvoid (d+1) (massNext w)) ↔
      (w.head?≠some 6 ∧ sixAvoid d (massNext w)) ∧ (iter d (massNext w)).head?≠some 6
    rw [ih]
    constructor
    · rintro ⟨h,hs,hh⟩
      exact ⟨⟨h,hs⟩,hh⟩
    · rintro ⟨⟨h,hs⟩,hh⟩
      exact ⟨h,hs,hh⟩

/-- Increment a universal depth certificate by checking just one
nonempty witness of the new head. The witness need not be periodic. -/
theorem next_depth_of_head (d k h : Nat)
    (hs : ∀j,sixAvoid d (rootPrefix j))
    (hh : (iter d (rootPrefix k)).head?=some h) (hn : h≠6) :
    ∀j,sixAvoid (d+1) (rootPrefix j) := by
  intro j
  apply (sixAvoid_succ_end d _).mpr
  refine ⟨hs j,?_⟩
  by_cases hj : j≤k
  · have hp := iter_pref d (root_prefix_le j k hj)
    obtain ⟨t,ht⟩ := hp
    intro he
    cases hw : iter d (rootPrefix j) with
    | nil => simp [hw] at he
    | cons u us =>
      simp [hw] at he
      simp only [hw,List.cons_append] at ht
      rw [ht] at hh
      simp at hh
      omega
  · have hp := iter_pref d (root_prefix_le k j (by omega))
    obtain ⟨t,ht⟩ := hp
    intro he
    cases hw : iter d (rootPrefix k) with
    | nil => simp [hw] at hh
    | cons u us =>
      simp [hw] at hh
      simp only [hw,List.cons_append] at ht
      rw [ht] at he
      simp at he
      omega

/-- The first nonempty prefix index of the d-th layer is unique and
is certified by adjacent finite rank witnesses. -/
def FirstLive (d k : Nat) : Prop :=
  iter d (rootPrefix k)≠[] ∧ ∀j<k,iter d (rootPrefix j)=[]

theorem firstLive_of_adjacent (d k : Nat)
    (he : iter d (rootPrefix k)=[])
    (hp : iter d (rootPrefix (k+1))≠[]) :
    FirstLive d (k+1) := by
  refine ⟨hp,?_⟩
  intro j hj
  have h := iter_length_mono d j k (by omega)
  rw [he] at h
  exact List.length_eq_zero_iff.mp (by simpa using h)

theorem firstLive_unique {d k j : Nat} (hk : FirstLive d k)
    (hj : FirstLive d j) : k=j := by
  by_cases h : k=j
  · exact h
  · exfalso
    by_cases h' : k<j
    · exact hk.1 (hj.2 k h')
    · exact hj.1 (hk.2 j (by omega))

/-- If all earlier heads are universally safe and this depth is born
at k+1, the preceding k-prefix is safe at every depth. If the newborn
head is six, the next sampled source prefix is provably unsafe. -/
theorem firstLive_hit_boundary (d k : Nat)
    (hs : ∀j,sixAvoid d (rootPrefix j))
    (he : iter d (rootPrefix k)=[])
    (hh : (iter d (rootPrefix (k+1))).head?=some 6) :
    prefixSafe (15+8*k) ∧ ¬ prefixSafe (15+8*(k+1)) := by
  refine ⟨root_prefixSafe_of_empty k d (hs k) he,?_⟩
  intro h
  have hb := (prefixSafe_iff_bounded_six (k+1)).mp h
  -- A finite word is safe iff all its depths are safe.
  have hb' : sixAvoid ((rootPrefix (k+1)).sum/3) (rootPrefix (k+1)) := by simpa [rootPrefix_sum] using hb
  have hf := (all_sixAvoid_iff_bounded (rootPrefix (k+1)) (rootPrefix_good _)).mpr hb'
  exact ((sixAvoid_succ_end d _).mp (hf (d+1))).2 hh

/-- Nonempty finite prefixes of an ultimately periodic stream with a
nonempty seed have exactly its first mass. -/
theorem represented_head_exact {p q w : List Nat} {u : Nat}
    (hp : p.head?=some u) (hw : Represents p q w) (hn : w≠[]) :
    w.head?=some u := by
  obtain ⟨k,t,ht⟩ := hw
  cases p with
  | nil => simp at hp
  | cons v vs =>
    cases w with
    | nil => exact False.elim (hn rfl)
    | cons a as =>
      simp only [List.head?_cons,Option.some.injEq] at hp ⊢
      simp only [List.cons_append,List.cons.injEq] at ht
      omega

/-- At the first-live input index, the exact head of the new layer
suffices for the next universal safety depth or for the adjacent
unsafe source interval. -/
theorem birth_head_safe_or_hit {d k u : Nat} {p q : List Nat}
    (hs : ∀j,sixAvoid d (rootPrefix j))
    (hf : FirstLive d (k+1))
    (hr : Represents p q (iter d (rootPrefix (k+1))))
    (hu : p.head?=some u) :
    (u≠6 → ∀j,sixAvoid (d+1) (rootPrefix j)) ∧
    (u=6 → prefixSafe (15+8*k) ∧ ¬ prefixSafe (15+8*(k+1))) := by
  have hh := represented_head_exact hu hr hf.1
  constructor
  · intro hn
    exact next_depth_of_head d (k+1) u hs hh hn
  · intro he
    subst u
    exact firstLive_hit_boundary d k hs (hf.2 k (by omega)) hh

#print axioms represented_head_exact
#print axioms birth_head_safe_or_hit
#print axioms output_length_exact
#print axioms next_depth_of_head
#print axioms firstLive_of_adjacent
#print axioms firstLive_hit_boundary
end G16MassRankCert
