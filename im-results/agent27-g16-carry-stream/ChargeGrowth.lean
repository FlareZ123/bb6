import AppendRoot

namespace Agent27.G16.ChargeGrowth
open Agent27.G16 G16MassWords G16MassBridge G16MassRoot G16MassFinite
open Agent27.G16.AppendCharge

/-- Relaxed domain remains closed even after a first-six. This is a
mathematical continuation of the grouped map, not a physical TM after halt. -/
def MinThree (w : List Nat) : Prop := ∀ u∈w, 3≤u

theorem step_minThree (x u : Nat) (hu : 3≤u) :
    1≤(step x u).1 ∧
    (step x u).1+(step x u).2.2=x+u ∧
    ((step x u).2.1=false → 3≤(step x u).2.2) := by
  by_cases he : (x+u)%2=0
  · unfold step
    simp [he]
    omega
  · have ho : (x+u)%2=1 := by omega
    unfold step
    simp [ho]
    omega

theorem run_minThree (x b : Nat) (w : List Nat) (hw : MinThree w) :
    ((w≠[] ∨ 1≤x) → 1≤(G16MassWords.run x b w).1) ∧
    (G16MassWords.run x b w).1+(G16MassWords.run x b w).2.1+
      (G16MassWords.run x b w).2.2.sum=x+b+w.sum ∧
    MinThree (G16MassWords.run x b w).2.2 := by
  induction w generalizing x b with
  | nil => simp [G16MassWords.run,MinThree]
  | cons u us ih =>
    have hu := step_minThree x u (hw u (by simp))
    have ht : MinThree us := fun v hv => hw v (by simp [hv])
    rcases he : step x u with ⟨y,e,m⟩
    rw [he] at hu
    simp only at hu
    cases e
    · have hrec := ih y 0 ht
      rcases hr : G16MassWords.run y 0 us with ⟨z,c,vs⟩
      rw [hr] at hrec
      simp only [G16MassWords.run,he,Bool.false_eq_true,if_false,hr]
      refine ⟨fun _ => hrec.1 (Or.inr hu.1),?_,?_⟩
      · simp only [List.sum_cons] at *
        omega
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl|hv
        · have hm := hu.2.2 rfl
          omega
        · exact hrec.2.2 v hv
    · have hrec := ih y (b+m) ht
      simp only [G16MassWords.run,he,if_true]
      refine ⟨fun _ => hrec.1 (Or.inr hu.1),?_,hrec.2.2⟩
      simp only [List.sum_cons]
      omega

theorem minThree_next (w : List Nat) (hw : MinThree w) : MinThree (massNext w) :=
  (run_minThree 0 0 w hw).2.2

theorem relaxed_mass_drop (w : List Nat) (hw : MinThree w) (hn : w≠[]) :
    (massNext w).sum+1≤w.sum := by
  have hh := run_minThree 0 0 w hw
  have hp := hh.1 (Or.inl hn)
  unfold massNext
  omega

theorem relaxed_empty (f : Nat) (w : List Nat) (hw : MinThree w)
    (hf : w.sum≤f) : liftN f w=[] := by
  induction f generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons u us =>
      have hu := hw u (by simp)
      simp only [List.sum_cons] at hf
      omega
  | succ f ih =>
    by_cases hn : w=[]
    · simp [hn,liftN_nil]
    · have hd := relaxed_mass_drop w hw hn
      exact ih _ (minThree_next w hw) (by omega)

/-- This charge is defined and finite for all words in the relaxed
domain; no safety hypothesis is needed to evaluate it. -/
def totalCharge (w : List Nat) : Nat := AppendCharge.weighted (charges w.sum w)

theorem totalCharge_at_empty (w : List Nat) (d : Nat)
    (hw : MinThree w) (he : liftN d w=[]) :
    totalCharge w=AppendCharge.weighted (charges d w) := by
  by_cases hd : d≤w.sum
  · exact weighted_stops w d w.sum he hd
  · exact (weighted_stops w w.sum d (relaxed_empty _ w hw (by omega)) (by omega)).symm

theorem minThree_append (w : List Nat) (a : Nat) (hw : MinThree w) (ha : 1≤a) :
    MinThree (w++[a+2]) := by
  intro u hu
  simp only [List.mem_append,List.mem_singleton] at hu
  rcases hu with hu|rfl
  · exact hw _ hu
  · omega

/-- The state and pending-mass update, with no safety hypothesis. -/
theorem append_charge_even (w : List Nat) (a : Nat)
    (h : (a+oneCharge w)%2=0) :
    2*oneCharge (w++[a+2]) =
      (G16MassWords.run 0 0 w).1+a := by
  rcases hr : G16MassWords.run 0 0 w with ⟨x,b,v⟩
  have hp : (x+(a+2))%2=0 := by
    simp [oneCharge,hr] at h
    omega
  have hs : step x (a+2)=((x+a)/2,false,(x+a)/2+2) := by
    unfold step
    simp [hp]
    omega
  unfold oneCharge
  rw [G16MassWords.run_append,hr]
  simp [G16MassWords.run,hs]
  omega

theorem append_charge_odd (w : List Nat) (a : Nat)
    (ha : 1≤a) (h : (a+oneCharge w)%2≠0) :
    2*oneCharge (w++[a+2]) =
      2*oneCharge w+(G16MassWords.run 0 0 w).1+3*a+3 := by
  rcases hr : G16MassWords.run 0 0 w with ⟨x,b,v⟩
  have hp : (x+(a+2))%2=1 := by
    simp [oneCharge,hr] at h
    omega
  have hs : step x (a+2)=((x+a+5)/2,true,(x+a-1)/2) := by
    unfold step
    simp [hp]
    omega
  unfold oneCharge
  rw [G16MassWords.run_append,hr]
  simp [G16MassWords.run,hs]
  omega

/-- Quantitative monotonicity, proved for an arbitrary common depth
which extinguishes the longer word, even if an earlier head was six. -/
theorem charge_growth_at_empty (d : Nat) (w : List Nat) (a : Nat)
    (ha : 1≤a) (he : liftN d (w++[a+2])=[]) :
    2*AppendCharge.weighted (charges d w)+3*a+3 ≤
      2*AppendCharge.weighted (charges d (w++[a+2])) := by
  induction d generalizing w a with
  | zero => simp [liftN] at he
  | succ d ih =>
    simp only [liftN] at he
    simp only [charges,AppendCharge.weighted]
    by_cases hp : (a+oneCharge w)%2=0
    · have hs := append_charge_even w a hp
      have hn := massNext_append_centered w a
      rw [if_pos hp] at hn
      rw [hn] at he ⊢
      have ha' : 1≤(a+oneCharge w)/2 := by omega
      have hg := ih (massNext w) ((a+oneCharge w)/2) ha' he
      unfold oneCharge at *
      omega
    · have hs := append_charge_odd w a ha hp
      have hn := massNext_append_centered w a
      rw [if_neg hp] at hn
      rw [hn]
      omega

theorem total_charge_growth (w : List Nat) (a : Nat) (hw : MinThree w)
    (ha : 1≤a) : 2*totalCharge w+3*a+3≤2*totalCharge (w++[a+2]) := by
  let d := (w++[a+2]).sum
  have hv := minThree_append w a hw ha
  have he := relaxed_empty d _ hv (Nat.le_refl _)
  have he' := relaxed_empty d w hw (by dsimp [d]; simp [List.sum_append])
  rw [totalCharge_at_empty w d hw he',totalCharge_at_empty _ d hv he]
  exact charge_growth_at_empty d w a ha he

theorem good_minThree (w : List Nat) (hg : GoodWord w) : MinThree w := by
  cases w with
  | nil => simp [MinThree]
  | cons u us =>
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|hv
    · have h := hg.1
      omega
    · have h := hg.2 v hv
      omega

theorem total_eq_bounded (w : List Nat) (hg : GoodWord w) (hs : ¬ HasSix w) :
    totalCharge w=boundedCharge w := by
  unfold boundedCharge
  exact totalCharge_at_empty w (w.sum/3) (good_minThree w hg)
    (safe_mass_bound_empty _ w hg hs (by omega))

def rootCharge (k : Nat) : Nat := totalCharge (rootPrefix k)

theorem rootCharge_step (k : Nat) : rootCharge k+95≤rootCharge (k+1) := by
  have h := total_charge_growth (rootPrefix k) 62 (good_minThree _ (rootPrefix_good k)) (by decide)
  change 2*rootCharge k+3*62+3≤2*rootCharge (k+1) at h
  omega

theorem rootCharge_zero : rootCharge 0=302 := by
  unfold rootCharge
  rw [totalCharge_at_empty (rootPrefix 0) 3 (good_minThree _ (rootPrefix_good 0)) (by decide)]
  decide

theorem rootCharge_gap (k n : Nat) : rootCharge k+95*n≤rootCharge (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := rootCharge_step (k+n)
    change rootCharge k+95*(n+1)≤rootCharge (k+n+1)
    rw [Nat.mul_succ]
    omega

theorem rootCharge_lower (k : Nat) : 302+95*k≤rootCharge k := by
  simpa [rootCharge_zero] using rootCharge_gap 0 k

theorem rootCharge_strict (k l : Nat) (h : k<l) : rootCharge k<rootCharge l := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show k≤l by omega)
  have hp := rootCharge_gap k n
  rw [hn]
  omega

/-- Removes the safety-premise dependency of the charge test. An abstract
continuation after a hit is only used to define a monotone total function. -/
theorem global_iff_total_charge :
    (∀ n,Safe (sourceOrbit n)) ↔ ∀ k m,62+rootCharge k≠2^m := by
  constructor
  · intro h k m
    have hs := (all_avoid_iff_no_hit _).mp ((global_safe_iff_first_six.mp h) k)
    have hh := (global_iff_root_charge.mp h) k hs m
    simpa [rootCharge,total_eq_bounded _ (rootPrefix_good k) hs] using hh
  · intro h
    apply global_iff_root_charge.mpr
    intro k hs m
    simpa [rootCharge,total_eq_bounded _ (rootPrefix_good k) hs] using h k m

theorem root_target_bound (k m : Nat) (h : 62+rootCharge k=2^m) :
    364+95*k≤2^m := by
  have hl := rootCharge_lower k
  omega

/-- Two adjacent values bracketing a power exclude that exponent for
ALL root-prefix lengths, regardless of earlier safety. -/
theorem root_target_gap (k m : Nat)
    (hl : 62+rootCharge k<2^m) (hr : 2^m<62+rootCharge (k+1)) :
    ∀ l,62+rootCharge l≠2^m := by
  intro l he
  by_cases h : l≤k
  · by_cases hh : l=k
    · subst l
      omega
    · have hs := rootCharge_strict l k (by omega)
      omega
  · by_cases hh : l=k+1
    · subst l
      omega
    · have hs := rootCharge_strict (k+1) l (by omega)
      omega

#print axioms global_iff_total_charge
#print axioms rootCharge_strict
#print axioms root_target_gap
#print axioms total_charge_growth
end Agent27.G16.ChargeGrowth
