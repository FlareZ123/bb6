import AppendHazard

namespace Agent27.G16.AppendCharge
open Agent27.G16 G16MassWords G16MassBridge G16MassRoot G16MassFinite

theorem good_append (w : List Nat) (u : Nat) (hg : GoodWord w)
    (hu : 6≤u) : GoodWord (w++[u]) := by
  cases w with
  | nil =>
    exact ⟨by omega,by simp⟩
  | cons a as =>
    refine ⟨hg.1,?_⟩
    intro v hv
    change v∈as++[u] at hv
    simp only [List.mem_append,List.mem_singleton] at hv
    rcases hv with hv|rfl
    · exact hg.2 v hv
    · exact hu

theorem good_through (w : List Nat) (hg : GoodWord w) (d : Nat)
    (hs : ∀ j<d,(liftN j w).head?≠some 6) :
    GoodWord (liftN d w) := by
  induction d generalizing w with
  | zero => exact hg
  | succ d ih =>
    cases w with
    | nil => simp [liftN_nil,GoodWord]
    | cons u us =>
      have hn : u≠6 := by
        intro he
        exact hs 0 (by omega) (by simp [liftN,he])
      exact ih _ (run_virgin_good u us hg.1 hn hg.2)
        (fun j hj => hs (j+1) (by omega))

theorem append_good_at_empty (w : List Nat) (a D : Nat)
    (hg : GoodWord w) (ha : 4≤a) (hs : ¬ HasSix w)
    (hd : LeastEmpty w D) : GoodWord (liftN D (w++[a+2])) := by
  apply good_through _ (good_append w _ hg (by omega))
  intro j hj
  rw [append_head_same j w a (hd.2 j hj)]
  intro h
  exact hs ⟨j,h⟩

theorem last_charge_lower (w : List Nat) (d : Nat)
    (hg : GoodWord w) (hs : ¬ HasSix w)
    (hn : liftN d w≠[]) :
    3*2^d≤weighted (charges (d+1) w) := by
  have hw := good_at w hg hs d
  have hp : 3≤oneCharge (liftN d w) := by
    cases he : liftN d w with
    | nil => exact False.elim (hn he)
    | cons u us =>
      have hu : u≠6 := by
        intro h
        exact hs ⟨d,by simp [he,h]⟩
      have hx := virgin_final_pos u us (by simpa only [he] using hw) hu
      unfold oneCharge
      omega
  rw [weighted_split d 1 w]
  have hc : weighted (charges 1 (liftN d w))=oneCharge (liftN d w) := by
    simp [charges,weighted]
  rw [hc]
  have hh := Nat.mul_le_mul_left ((2:Nat)^d) hp
  omega

theorem power_exponent_large (w : List Nat) (a D m : Nat)
    (hg : GoodWord w) (ha : 4≤a) (hs : ¬ HasSix w)
    (hd : LeastEmpty w D)
    (h : a+weighted (charges D w)=2^m) : D+2≤m := by
  have hDm : D≤m := by
    cases D with
    | zero => omega
    | succ d =>
      by_cases hm : d+1≤m
      · exact hm
      · have hmd : m≤d := by omega
        have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hmd
        have hc := last_charge_lower w d hg hs (hd.2 d (by omega))
        have hpos : 0<(2:Nat)^d := Nat.pow_pos (by decide)
        omega
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hDm
  have hB : a+weighted (charges D w)=2^D*2^e := by
    rw [h,he,Nat.pow_add]
  have hword := append_at_divisible_depth D w a (2^e) hB
  have hgood := append_good_at_empty w a D hg ha hs hd
  rw [hword,hd.1] at hgood
  have hmin : 5≤2^e+2 := hgood.1
  have he2 : 2≤e := by
    by_cases hn : 2≤e
    · exact hn
    · have hh : e=0 ∨ e=1 := by omega
      rcases hh with rfl|rfl <;> omega
  omega

/-- No side condition on the power exponent is needed for a good, safe
    prefix extended by a group of mass at least six. -/
theorem hasSix_iff_power (w : List Nat) (a D : Nat)
    (hg : GoodWord w) (ha : 4≤a) (hs : ¬ HasSix w)
    (hd : LeastEmpty w D) :
    HasSix (w++[a+2]) ↔ ∃ m,a+weighted (charges D w)=2^m := by
  rw [hasSix_iff_ray w a D hs hd]
  constructor
  · rintro ⟨j,_,hj⟩
    exact ⟨j+2,by simpa [Nat.pow_add] using hj⟩
  · rintro ⟨m,hm⟩
    have hp := power_exponent_large w a D m hg ha hs hd hm
    refine ⟨m-2,by omega,?_⟩
    have hme : m=(m-2)+2 := by omega
    rw [hm,hme,Nat.pow_add]
    rfl

/-- A computable bounded charge, avoiding any minimum-search definition.
    On a safe good word, it equals the charge of the least-empty profile. -/
def boundedCharge (w : List Nat) : Nat := weighted (charges (w.sum/3) w)

theorem boundedCharge_eq (w : List Nat) (D : Nat)
    (hg : GoodWord w) (hs : ¬ HasSix w) (hd : LeastEmpty w D) :
    boundedCharge w=weighted (charges D w) := by
  have he := safe_mass_bound_empty (w.sum/3) w hg hs (by omega)
  have hle : D≤w.sum/3 := by
    by_cases hn : D≤w.sum/3
    · exact hn
    · exact False.elim (hd.2 _ (by omega) he)
  exact weighted_stops w D _ hd.1 hle

theorem append_hasSix_iff_bounded_power (w : List Nat) (a : Nat)
    (hg : GoodWord w) (ha : 4≤a) (hs : ¬ HasSix w) :
    HasSix (w++[a+2]) ↔ ∃ m,a+boundedCharge w=2^m := by
  obtain ⟨D,hd⟩ := exists_leastEmpty w hg hs
  rw [boundedCharge_eq w D hg hs hd]
  exact hasSix_iff_power w a D hg ha hs hd

theorem root_zero_safe : ¬ HasSix (rootPrefix 0) := by
  apply (all_avoid_iff_no_hit _).mp
  apply (all_sixAvoid_iff_bounded _ (rootPrefix_good 0)).mpr
  apply (checkSix_iff _ _).mp
  decide

/-- An exact inductive criterion over the authentic constant-64 suffix.
    This is still a conditional reduction, not a proof of its premise. -/
theorem global_iff_root_charge :
    (∀ n,Safe (sourceOrbit n)) ↔
      ∀ k, (¬ HasSix (rootPrefix k)) →
        ∀ m, 62+boundedCharge (rootPrefix k)≠2^m := by
  rw [global_safe_iff_first_six]
  constructor
  · intro h k hk m hm
    have hn := (all_avoid_iff_no_hit _).mp (h (k+1))
    have hh := (append_hasSix_iff_bounded_power
      (rootPrefix k) 62 (rootPrefix_good k) (by decide) hk).mpr ⟨m,hm⟩
    exact hn hh
  · intro h k
    apply (all_avoid_iff_no_hit _).mpr
    induction k with
    | zero => exact root_zero_safe
    | succ k ih =>
      intro hh
      have hh' : HasSix (rootPrefix k++[62+2]) := hh
      obtain ⟨m,hm⟩ := (append_hasSix_iff_bounded_power
        (rootPrefix k) 62 (rootPrefix_good k) (by decide) ih).mp hh'
      exact h k ih m hm

end Agent27.G16.AppendCharge

namespace Agent27.G16.SampleClock
open Agent27.G16 G16MassWords G16MassBridge G16MassRoot

theorem plateau_tail (s : Nat) (hs : s<8) :
    (G16MassWords.run 14 0
      (G16MassWords.run 7 0 (List.replicate s 8)).2.2).2.2=[] := by
  have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst s <;> decide

theorem massSeed_plateau (k s : Nat) (hs : s<8) :
    massSeed (15+8*k+s)=rootPrefix k := by
  unfold massSeed
  rw [replicate_plus,G16MassWords.run_append,firstPrefix_exact]
  rcases hr : G16MassWords.run 7 0 (List.replicate s 8) with ⟨x,b,v⟩
  simp only [hr]
  rw [G16MassWords.run_append,secondPrefix_exact]
  have he := plateau_tail s hs
  rw [hr] at he
  rcases hr' : G16MassWords.run 14 0 v with ⟨y,c,z⟩
  simp [hr'] at he
  simp [hr',he]

theorem plateau_prefixSafe_iff (k s : Nat) (hs : s<8) :
    prefixSafe (15+8*k+s) ↔ prefixSafe (15+8*k) := by
  let D := 2*(19+8*(15+8*k+s))+1
  have ha := prefixSafe_iff_mass (15+8*k+s) D (by dsimp [D]; omega)
  have hb := prefixSafe_iff_mass (15+8*k) D (by dsimp [D]; omega)
  rw [massSeed_plateau k s hs] at ha
  rw [massSeed_exact] at hb
  exact ha.trans hb.symm

/-- Adjacent sampled safe/unsafe prefixes identify the exact first
    unsafe zero-based source row, not just an eight-row window. -/
theorem exact_source_first_hit (k : Nat)
    (h0 : prefixSafe (15+8*k)) (h1 : ¬ prefixSafe (15+8*(k+1))) :
    prefixSafe (22+8*k) ∧ ¬ Safe (sourceOrbit (22+8*k)) := by
  have hp := (plateau_prefixSafe_iff k 7 (by decide)).mpr h0
  have he : 15+8*k+7=22+8*k := by omega
  rw [he] at hp
  refine ⟨hp,?_⟩
  intro hs
  have hh := (prefixSafe_step _).mpr ⟨hp,hs⟩
  apply h1
  have he' : 22+8*k+1=15+8*(k+1) := by omega
  simpa [he'] using hh

#print axioms Agent27.G16.AppendCharge.hasSix_iff_power
#print axioms Agent27.G16.AppendCharge.append_hasSix_iff_bounded_power
#print axioms Agent27.G16.AppendCharge.global_iff_root_charge
#print axioms Agent27.G16.SampleClock.massSeed_plateau
#print axioms Agent27.G16.SampleClock.exact_source_first_hit
end Agent27.G16.SampleClock
