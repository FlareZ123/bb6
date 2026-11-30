import ModFive

namespace Agent27.G16

-- The image of five consecutive valid ordinary states is again a
-- five-consecutive-state window; the lower endpoint has no parity correction.
def minStep (m : Nat) : Signal → Nat
  | .quiet => m
  | .add a => m+a
  | .carry c => (m+c+3)/2

def minRun : Nat → List Signal → Nat
  | m, [] => m
  | m, e::es => minRun (minStep m e) es

theorem minStep_ge_two (m : Nat) (e : Signal) (hm : 2 ≤ m) :
    2 ≤ minStep m e := by
  cases e <;> simp [minStep] <;> omega

theorem minStep_window (m x : Nat) (e : Signal) (hm : 2 ≤ m)
    (hlo : m ≤ x) (hhi : x ≤ m+4) :
    minStep m e ≤ (ordinary x e).1 ∧
      (ordinary x e).1 ≤ minStep m e+4 := by
  cases e with
  | quiet => simpa [minStep, ordinary] using And.intro hlo hhi
  | add a => simp [minStep, ordinary] <;> omega
  | carry c =>
    have h := carry_twice x c (by omega)
    simp only [minStep]
    omega

theorem minStep_gap (m n : Nat) (e : Signal) (h : m ≤ n) :
    minStep m e ≤ minStep n e ∧
      minStep n e-minStep m e ≤ n-m := by
  cases e <;> simp [minStep] <;> omega

theorem minStep_halfGap (m n c : Nat) (h : m ≤ n) :
    2*(minStep n (.carry c)-minStep m (.carry c)) ≤ n-m+1 := by
  simp only [minStep]
  omega

theorem minRun_window (m x : Nat) (w : List Signal) (hm : 2 ≤ m)
    (hlo : m ≤ x) (hhi : x ≤ m+4) :
    minRun m w ≤ (runOrd x w).1 ∧
      (runOrd x w).1 ≤ minRun m w+4 := by
  induction w generalizing m x with
  | nil => exact ⟨hlo,hhi⟩
  | cons e es ih =>
    have h := minStep_window m x e hm hlo hhi
    simpa [minRun,runOrd] using
      ih (minStep m e) (ordinary x e).1 (minStep_ge_two m e hm) h.1 h.2

theorem minRun_gap (m n : Nat) (w : List Signal) (h : m ≤ n) :
    minRun m w ≤ minRun n w ∧ minRun n w-minRun m w ≤ n-m := by
  induction w generalizing m n with
  | nil => exact ⟨h, Nat.le_refl _⟩
  | cons e es ih =>
    have h1 := minStep_gap m n e h
    have h2 := ih (minStep m e) (minStep n e) h1.1
    simp only [minRun]
    omega

theorem minRun_halfGap (m n : Nat) (w : List Signal) (h : m ≤ n)
    (hc : w.any isCarry = true) :
    2*(minRun n w-minRun m w) ≤ n-m+1 := by
  induction w generalizing m n with
  | nil => simp at hc
  | cons e es ih =>
    have h1 := minStep_gap m n e h
    cases e with
    | quiet =>
      have he : es.any isCarry = true := by simpa [List.any,isCarry] using hc
      simpa [minRun,minStep] using ih m n h he
    | add a =>
      have he : es.any isCarry = true := by simpa [List.any,isCarry] using hc
      have hh := ih (m+a) (n+a) (by omega) he
      simp only [minRun,minStep]
      omega
    | carry c =>
      have hh := minStep_halfGap m n c h
      have ht := minRun_gap (minStep m (.carry c)) (minStep n (.carry c)) es h1.1
      simp only [minRun]
      omega

theorem fixed_minima_adjacent (m n : Nat) (w : List Signal) (h : m ≤ n)
    (hc : w.any isCarry = true) (hm : minRun m w=m) (hn : minRun n w=n) :
    n ≤ m+1 := by
  have hh := minRun_halfGap m n w h hc
  omega

-- If adjacent window minima stay distinct through a carry, its lower
-- endpoint emits a carry and the upper endpoint of the union emits an add.
theorem adjacent_step_endpoints (m : Nat) (e : Signal) (hm : 2 ≤ m)
    (hg : minStep (m+1) e = minStep m e+1) :
    (ordinary m e).1 = minStep m e ∧
      isCarry (ordinary m e).2 = isCarry e ∧
      (ordinary (m+5) e).1 = minStep m e+5 ∧
      isCarry (ordinary (m+5) e).2 = false := by
  cases e with
  | quiet => simp [ordinary,minStep,isCarry]
  | add a => simp [ordinary,minStep,isCarry] <;> omega
  | carry c =>
    have he : (m+c-2)%2=0 := by simp only [minStep] at hg <;> omega
    have ho : (m+5+c-2)%2≠0 := by omega
    simp [ordinary,minStep,isCarry,he,ho] <;> omega

theorem adjacent_minima_replay (m : Nat) (w : List Signal) (hm : 2 ≤ m)
    (hg : minRun (m+1) w = minRun m w+1) :
    (runOrd m w).1 = minRun m w ∧
      (runOrd m w).2.map isCarry = w.map isCarry ∧
      (runOrd (m+5) w).1 = minRun m w+5 ∧
      CarryFree (runOrd (m+5) w).2 := by
  induction w generalizing m with
  | nil =>
    simp [runOrd,minRun,CarryFree]
  | cons e es ih =>
    have h1 := minStep_gap m (m+1) e (by omega)
    have hhead : minStep (m+1) e = minStep m e+1 := by
      by_cases he : minStep (m+1) e = minStep m e
      · simp only [minRun,he] at hg
        omega
      · omega
    have ht : minRun (minStep m e+1) es = minRun (minStep m e) es+1 := by
      simpa [minRun,hhead] using hg
    have hh := adjacent_step_endpoints m e hm hhead
    have hr := ih (minStep m e) (minStep_ge_two m e hm) ht
    refine ⟨?_,?_,?_,?_⟩
    · simp [runOrd,minRun,hh.1,hr.1]
    · simp [runOrd,hh.1,hh.2.1,hr.2.1]
    · simp [runOrd,minRun,hh.2.2.1,hr.2.2.1]
    · intro z hz
      simp only [runOrd,hh.2.2.1,List.mem_cons] at hz
      rcases hz with he | he
      · rw [he]
        exact hh.2.2.2
      · exact hr.2.2.2 z he

theorem adjacent_fixed_upper_trap (m : Nat) (w : List Signal) (hm : 2 ≤ m)
    (h1 : minRun m w=m) (h2 : minRun (m+1) w=m+1) :
    (runOrd (m+5) w).1 = m+5 ∧ CarryFree (runOrd (m+5) w).2 := by
  have hg : minRun (m+1) w = minRun m w+1 := by rw [h1,h2]
  have h := adjacent_minima_replay m w hm hg
  exact ⟨by simpa [h1] using h.2.2.1,h.2.2.2⟩

theorem noCarry_step_upper (m : Nat) (e : Signal) (hm : 2 ≤ m)
    (hc : isCarry (ordinary (m+5) e).2 = false) :
    (ordinary (m+5) e).1 = minStep m e+5 ∧
      minStep (m+1) e = minStep m e+1 := by
  cases e with
  | quiet => simp [ordinary,minStep]
  | add a => simp [ordinary,minStep] <;> omega
  | carry c =>
    have ho : (m+5+c-2)%2≠0 := by
      intro he
      simp [ordinary,isCarry,he] at hc
    simp [ordinary,minStep,ho] <;> omega

theorem noCarry_upper_replay (m : Nat) (w : List Signal) (hm : 2 ≤ m)
    (hf : CarryFree (runOrd (m+5) w).2) :
    (runOrd (m+5) w).1 = minRun m w+5 ∧
      minRun (m+1) w = minRun m w+1 := by
  induction w generalizing m with
  | nil => simp [runOrd,minRun]
  | cons e es ih =>
    have he : isCarry (ordinary (m+5) e).2 = false := by
      apply hf
      simp [runOrd]
    have hh := noCarry_step_upper m e hm he
    have ht : CarryFree (runOrd (minStep m e+5) es).2 := by
      intro z hz
      apply hf
      simp [runOrd,hh.1,hz]
    have hr := ih (minStep m e) (minStep_ge_two m e hm) ht
    constructor
    · simp [runOrd,minRun,hh.1,hr.1]
    · simp [minRun,hh.2,hr.2]

theorem fixed_noCarry_forces_adjacent_minima (x : Nat) (w : List Signal)
    (hx : 7 ≤ x) (hfix : (runOrd x w).1=x)
    (hf : CarryFree (runOrd x w).2) :
    minRun (x-5) w=x-5 ∧ minRun (x-4) w=x-4 := by
  have he : x-5+5=x := by omega
  have hf' : CarryFree (runOrd (x-5+5) w).2 := by simpa [he] using hf
  have hh := noCarry_upper_replay (x-5) w (by omega) hf'
  have h1 : minRun (x-5) w=x-5 := by
    rw [he,hfix] at hh
    omega
  have he' : x-4=x-5+1 := by omega
  exact ⟨h1,by rw [he',hh.2,h1]⟩

-- Weighted signal flux is exactly conserved across each ordinary level.
def signalMass : Signal → Nat
  | .quiet => 0
  | .add a => a
  | .carry c => c+4

def wordMass : List Signal → Nat
  | [] => 0
  | e::es => signalMass e+wordMass es

theorem ordinary_mass (x : Nat) (e : Signal) (hx : 2 ≤ x) :
    (ordinary x e).1+signalMass (ordinary x e).2 = x+signalMass e := by
  cases e with
  | quiet => simp [ordinary,signalMass]
  | add a => simp [ordinary,signalMass]
  | carry c =>
    by_cases h : (x+c-2)%2=0 <;>
      simp [ordinary,signalMass,h] <;> omega

theorem runOrd_mass (x : Nat) (w : List Signal) (hx : 2 ≤ x) :
    (runOrd x w).1+wordMass (runOrd x w).2 = x+wordMass w := by
  induction w generalizing x with
  | nil => simp [runOrd,wordMass]
  | cons e es ih =>
    have h1 := ordinary_mass x e hx
    have h2 := ih (ordinary x e).1 (ordinary_ge_two x e hx)
    simp only [runOrd,wordMass]
    omega

end Agent27.G16

#print axioms Agent27.G16.minStep_window
#print axioms Agent27.G16.minRun_window
#print axioms Agent27.G16.fixed_minima_adjacent
#print axioms Agent27.G16.adjacent_minima_replay
#print axioms Agent27.G16.adjacent_fixed_upper_trap
#print axioms Agent27.G16.fixed_noCarry_forces_adjacent_minima
#print axioms Agent27.G16.ordinary_mass
#print axioms Agent27.G16.runOrd_mass
