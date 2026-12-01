import G16MassRoot

namespace G16MassFinite
open Agent27.G16 G16MassWords G16MassBridge G16MassRoot

theorem step_flux (x u : Nat) (hu : 5≤u) :
    (step x u).1+(step x u).2.2=x+u := by
  by_cases he : (x+u)%2=0
  · rw [even_step x u hu he]
    simp
    omega
  · rw [odd_step x u hu (by omega)]
    simp
    omega

theorem run_flux (x a : Nat) (w : List Nat) (hw : ∀ u∈w,5≤u) :
    (G16MassWords.run x a w).1+(G16MassWords.run x a w).2.1+
      (G16MassWords.run x a w).2.2.sum=x+a+w.sum := by
  induction w generalizing x a with
  | nil => simp [G16MassWords.run]
  | cons u us ih =>
    have h := step_flux x u (hw u (by simp))
    have ht : ∀ v∈us,5≤v := fun v hv => hw v (by simp [hv])
    rcases he : step x u with ⟨y,e,m⟩
    rw [he] at h
    change y+m=x+u at h
    cases e
    · have hrec := ih y 0 ht
      rcases hr : G16MassWords.run y 0 us with ⟨z,b,vs⟩
      rw [hr] at hrec
      simp only [G16MassWords.run,he,Bool.false_eq_true,if_false,hr,List.sum_cons]
      simp only at hrec
      omega
    · have hrec := ih y (a+m) ht
      simp only [G16MassWords.run,he,if_true,List.sum_cons]
      omega

theorem virgin_final_pos (u : Nat) (us : List Nat) (hg : GoodWord (u::us))
    (hn : u≠6) : 3≤(G16MassWords.run 0 0 (u::us)).1 := by
  have hh := first_good u hg.1 hn
  rcases he : step 0 u with ⟨y,e,m⟩
  rw [he] at hh
  have hy : 3≤y := hh.1
  cases e
  · have hrec := run_later_good y 0 us hy hg.2
    rcases hr : G16MassWords.run y 0 us with ⟨z,b,vs⟩
    rw [hr] at hrec
    simpa [G16MassWords.run,he,hr] using hrec.1
  · have hrec := run_later_good y m us hy hg.2
    simpa [G16MassWords.run,he] using hrec.1

theorem virgin_mass_drop (u : Nat) (us : List Nat)
    (hg : GoodWord (u::us)) (hn : u≠6) :
    (massNext (u::us)).sum+3≤(u::us).sum := by
  have hw : ∀ v∈(u::us),5≤v := by
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|hv
    · exact hg.1
    · have hh := hg.2 v hv
      omega
  have hf := run_flux 0 0 (u::us) hw
  have hp := virgin_final_pos u us hg hn
  change (G16MassWords.run 0 0 (u::us)).2.2.sum+3≤(u::us).sum
  omega

theorem sixAvoid_nil (d : Nat) : sixAvoid d [] := by
  induction d with
  | zero => trivial
  | succ d ih => simpa [sixAvoid,massNext,G16MassWords.run] using ih

/-- A safe finite word loses at least three units of total mass per
nonempty lift. Therefore a finite budget of mass/3 tests suffices. -/
theorem sixAvoid_saturates (f : Nat) (w : List Nat)
    (hg : GoodWord w) (hm : w.sum<3*(f+1)) (hs : sixAvoid f w) :
    ∀ d,sixAvoid d w := by
  induction f generalizing w with
  | zero =>
    cases w with
    | nil => exact sixAvoid_nil
    | cons u us =>
      have hu := hg.1
      simp only [List.sum_cons] at hm
      omega
  | succ f ih =>
    cases w with
    | nil => exact sixAvoid_nil
    | cons u us =>
      have hn : u≠6 := by
        intro he
        exact hs.1 (by simp [he])
      have hdrop := virgin_mass_drop u us hg hn
      have hgood : GoodWord (massNext (u::us)) := run_virgin_good u us hg.1 hn hg.2
      have hall := ih _ hgood (by omega) hs.2
      intro d
      cases d with
      | zero => trivial
      | succ d => exact ⟨hs.1,hall d⟩

theorem all_sixAvoid_iff_bounded (w : List Nat) (hg : GoodWord w) :
    (∀ d,sixAvoid d w) ↔ sixAvoid (w.sum/3) w := by
  constructor
  · intro h
    exact h _
  · intro h
    exact sixAvoid_saturates _ w hg (by omega) h

theorem rootPrefix_sum (k : Nat) : (rootPrefix k).sum=118+64*k := by
  induction k with
  | zero => decide
  | succ k ih => simp [rootPrefix,List.sum_append,ih,Nat.mul_succ]; omega

/-- A single finite arithmetic test characterizes each 15+8k-row source
prefix. No periodicity hypothesis or infinite-word object is needed. -/
theorem prefixSafe_iff_bounded_six (k : Nat) :
    prefixSafe (15+8*k) ↔ sixAvoid ((118+64*k)/3) (rootPrefix k) := by
  let D := 2*(19+8*(15+8*k))+1
  have hh := prefixSafe_iff_mass (15+8*k) D (by dsimp [D]; omega)
  rw [massSeed_exact] at hh
  have hg := rootPrefix_good k
  constructor
  · intro hs
    have hm := hh.mp hs
    have hn := massSafe_mono ((118+64*k)/3+1) D _ (by dsimp [D]; omega) hm
    exact (sixAvoid_iff_massSafe _ _ hg).mp hn
  · intro hs
    have h := (all_sixAvoid_iff_bounded _ hg).mpr (by simpa [rootPrefix_sum] using hs)
    apply hh.mpr
    cases hD : D with
    | zero => trivial
    | succ d => exact (sixAvoid_iff_massSafe d _ hg).mpr (h d)

def checkSix : Nat → List Nat → Bool
  | 0,_ => true
  | f+1,w => if w.head?==some 6 then false else checkSix f (massNext w)

theorem checkSix_iff (d : Nat) (w : List Nat) :
    checkSix d w=true ↔ sixAvoid d w := by
  induction d generalizing w with
  | zero => simp [checkSix,sixAvoid]
  | succ d ih =>
    by_cases h : w.head?=some 6
    · simp [checkSix,sixAvoid,h]
    · simp [checkSix,sixAvoid,h,ih]

theorem prefixSafe_iff_checkSix (k : Nat) :
    prefixSafe (15+8*k) ↔ checkSix ((118+64*k)/3) (rootPrefix k)=true :=
  (prefixSafe_iff_bounded_six k).trans (checkSix_iff _ _).symm

theorem global_safe_iff_checkSix :
    (∀ n,Safe (sourceOrbit n)) ↔
      ∀ k,checkSix ((118+64*k)/3) (rootPrefix k)=true := by
  constructor
  · intro h k
    exact (prefixSafe_iff_checkSix k).mp (fun i _ => h i)
  · intro h n
    exact (prefixSafe_iff_checkSix n).mpr (h n) n (by omega)

#print axioms virgin_mass_drop
#print axioms prefixSafe_iff_checkSix
#print axioms global_safe_iff_checkSix
end G16MassFinite
