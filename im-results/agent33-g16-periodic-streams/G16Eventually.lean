import G16Streams

namespace G16

/-- A conservative additive envelope for one signal. -/
def allowance : Option Signal → Nat
  | none => 0
  | some (.passive v) => v
  | some (.active u) => u+5

def budget (w : List (Option Signal)) : Nat := (w.map allowance).sum

theorem trans_upper (x : Nat) (s : Option Signal) : (trans x s).1 ≤ x+allowance s := by
  cases s with
  | none => simp [trans,allowance]
  | some s =>
    cases s with
    | passive v => simp [trans,allowance]
    | active u => simp [trans,allowance]; split <;> omega

theorem trans_half (x u : Nat) : (trans x (some (.active u))).1 ≤ x/2+allowance (some (.active u)) := by
  simp [trans,allowance]; split <;> omega

theorem block_upper (x : Nat) (w : List (Option Signal)) : stateBlock x w ≤ x+budget w := by
  induction w generalizing x with
  | nil => simp [stateBlock,block,budget]
  | cons s w ih =>
    rw [stateBlock_cons]
    have h := ih (trans x s).1
    have hu := trans_upper x s
    simp only [budget,List.map_cons,List.sum_cons] at *
    omega

theorem block_half (x : Nat) (w : List (Option Signal)) (ha : ∃ s ∈ w, active s = true) :
    stateBlock x w ≤ x/2+budget w := by
  induction w generalizing x with
  | nil => simp at ha
  | cons s w ih =>
    rw [stateBlock_cons]
    by_cases hs : active s = true
    · cases s with
      | none => simp [active] at hs
      | some s =>
        cases s with
        | passive v => simp [active] at hs
        | active u =>
          have ht := trans_half x u
          have hu := block_upper (trans x (some (.active u))).1 w
          simp only [budget,List.map_cons,List.sum_cons] at *
          omega
    · obtain ⟨a,hm,ht⟩ := ha
      simp only [List.mem_cons] at hm
      have hw : ∃ s ∈ w, active s = true := by
        rcases hm with h|h
        · subst a; contradiction
        · exact ⟨a,h,ht⟩
      have hi := ih (trans x s).1 hw
      have hu := trans_upper x s
      simp only [budget,List.map_cons,List.sum_cons] at *
      omega

/-- The interval [0,2B] is forward invariant for a word with an active
    signal, and larger states strictly decrease at period boundaries. -/
theorem absorbing (x : Nat) (w : List (Option Signal)) (ha : ∃ s ∈ w, active s = true) :
    (x ≤ 2*budget w → stateBlock x w ≤ 2*budget w) ∧
    (2*budget w < x → stateBlock x w < x) := by
  have h := block_half x w ha
  constructor <;> intro hx <;> omega

theorem iterate_upper (w : List (Option Signal)) (x n : Nat)
    (ha : ∃ s ∈ w, active s = true) : iterateBlock w n x ≤ max x (2*budget w) := by
  induction n generalizing x with
  | zero => exact Nat.le_max_left _ _
  | succ n ih =>
    have h := absorbing x w ha
    have hu : stateBlock x w ≤ max x (2*budget w) := by
      by_cases hx : x≤2*budget w
      · have := h.1 hx; omega
      · have := h.2 (by omega); omega
    have hi := ih (stateBlock x w)
    change iterateBlock w n (stateBlock x w) ≤ _
    omega

/-- A more useful explicit transient bound: after n periods the excess
    above 2B is at most the initial excess divided by 2^n. -/
theorem iterate_excess (w : List (Option Signal)) (x n : Nat)
    (ha : ∃ s ∈ w, active s = true) :
    iterateBlock w n x ≤ 2*budget w + (x-2*budget w)/2^n := by
  induction n generalizing x with
  | zero => simp [iterateBlock]; omega
  | succ n ih =>
    have hh := block_half x w ha
    have he : stateBlock x w - 2*budget w ≤ (x-2*budget w)/2 := by omega
    have hi := ih (stateBlock x w)
    have hd := Nat.div_le_div_right (c:=2^n) he
    rw [Nat.div_div_eq_div_mul,← Nat.pow_succ'] at hd
    change iterateBlock w n (stateBlock x w) ≤ 2*budget w + (x-2*budget w)/2^(n+1)
    exact Nat.le_trans hi (Nat.add_le_add_left hd _)

/-- Bounded deterministic orbits have an equal pair among their first
    max(x,2B)+2 boundary states. -/
theorem repeated_boundary (w : List (Option Signal)) (x : Nat)
    (ha : ∃ s ∈ w, active s = true) :
    ∃ i j, i<j ∧ j≤max x (2*budget w)+1 ∧ iterateBlock w i x = iterateBlock w j x := by
  let M := max x (2*budget w)
  let l := (List.range (M+2)).map (fun i => iterateBlock w i x)
  have hsub : l ⊆ List.range (M+1) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    apply List.mem_range.mpr
    have h := iterate_upper w x i ha
    dsimp [M]; omega
  by_cases hn : l.Nodup
  · have hl := hn.length_le_of_subset hsub
    simp [l] at hl
  · have h : ¬ ∀ i j : Nat, i<j → j<M+2 → iterateBlock w i x ≠ iterateBlock w j x := by
      intro hd; apply hn
      unfold l List.Nodup
      rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_range]
      exact hd i j hij (by simpa using hj)
    simp only [Classical.not_forall,Classical.not_imp,Classical.not_not] at h
    obtain ⟨i,j,hij,hj,he⟩ := h
    exact ⟨i,j,hij,by omega,he⟩

/-- Select the shortest positive return length, without relying on a
    search heuristic. -/
theorem exact_period_exists (w : List (Option Signal)) (x p : Nat)
    (hp : 0<p) (h : iterateBlock w p x=x) : ∃ q≤p, ExactPeriod w x q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hs : ∃ q, 0<q ∧ q<p ∧ iterateBlock w q x=x
    · obtain ⟨q,hq,hqp,hr⟩ := hs
      obtain ⟨r,hrq,he⟩ := ih q hqp hq hr
      exact ⟨r,by omega,he⟩
    · refine ⟨p,by omega,hp,h,?_⟩
      intro q hq hqp he
      exact hs ⟨q,hq,hqp,he⟩

/-- Every active periodic drive eventually cycles, with a minimal period
    in {1,2,4,5}. The transient bound is fully explicit. -/
theorem eventual_period (w : List (Option Signal)) (x : Nat) (hx : 2≤x)
    (ha : ∃ s ∈ w, active s = true) :
    ∃ i p, i+p≤max x (2*budget w)+1 ∧
      ExactPeriod w (iterateBlock w i x) p ∧ (p=1 ∨ p=2 ∨ p=4 ∨ p=5) := by
  obtain ⟨i,j,hij,hj,he⟩ := repeated_boundary w x ha
  have hreturn : iterateBlock w (j-i) (iterateBlock w i x) = iterateBlock w i x := by
    rw [← iterate_add,show i+(j-i)=j by omega,← he]
  obtain ⟨p,hp,hex⟩ := exact_period_exists w _ (j-i) (by omega) hreturn
  exact ⟨i,p,by omega,hex,period_multipliers w _ p (iterate_lower w i x hx) hex ha⟩

/-- All four permitted multipliers occur, even with active-only words. -/
theorem sharp_one : ExactPeriod [some (.active 0)] 2 1 := by
  refine ⟨by decide,by decide,?_⟩; intro n hn hlt; omega

theorem sharp_two : ExactPeriod [some (.active 0),some (.active 0)] 3 2 := by
  refine ⟨by decide,by decide,?_⟩; intro n hn hlt; have he : n=1 := by omega
  subst n; decide

theorem sharp_four : ExactPeriod [some (.active 0)] 3 4 := by
  refine ⟨by decide,by decide,?_⟩; intro n hn hlt
  have hh : n=1 ∨ n=2 ∨ n=3 := by omega
  rcases hh with h|h|h <;> subst n <;> decide

theorem sharp_five : ExactPeriod [some (.active 0),some (.active 0),some (.active 0),some (.active 1)] 3 5 := by
  refine ⟨by decide,by decide,?_⟩; intro n hn hlt
  have hh : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases hh with h|h|h|h <;> subst n <;> decide

/-- A logarithmic contraction bound relative to any second starting state.
    After n periods, distance in excess of five falls by a factor 2^n. -/
theorem iterate_close (w : List (Option Signal)) (x y d n : Nat)
    (h : Near (5+d) x y) (ha : ∃ s ∈ w, active s = true) :
    Near (5+d/2^n) (iterateBlock w n x) (iterateBlock w n y) := by
  induction n generalizing x y d with
  | zero => simpa [iterateBlock] using h
  | succ n ih =>
    have hc := block_contract (5+d) x y w (by omega) h ha
    have he : (5+d-1)/2+3=5+d/2 := by omega
    rw [he] at hc
    have hi := ih (stateBlock x w) (stateBlock y w) (d/2) hc
    rw [Nat.div_div_eq_div_mul,← Nat.pow_succ'] at hi
    exact hi

/-- Once a reference cycle exists, contraction brings every orbit into a
    bounded window around it. The first repeat then needs ≤21 extra blocks.
    This yields a logarithmic bound on the warm-up, not a linear budget scan. -/
theorem eventual_period_log (w : List (Option Signal)) (x n : Nat) (hx : 2≤x)
    (ha : ∃ s ∈ w, active s = true) (hn : max x (2*budget w) < 2^n) :
    ∃ i p, i+p≤n+21 ∧ ExactPeriod w (iterateBlock w i x) p ∧
      (p=1 ∨ p=2 ∨ p=4 ∨ p=5) := by
  let M := max x (2*budget w)
  obtain ⟨a,q,_,hq,_⟩ := eventual_period w x hx ha
  let y := iterateBlock w a x
  have hy := iterate_upper w x a ha
  have hd : Near (5+M) x y := by unfold Near; dsimp [M,y] at *; omega
  have hc := iterate_close w x y M n hd ha
  have hn' : M/2^n=0 := Nat.div_eq_of_lt hn
  rw [hn',Nat.add_zero] at hc
  have hwindow (j : Nat) : Near 10 (iterateBlock w (n+j) x) y := by
    have hj := iterate_near 5 _ _ j w (by decide) hc
    rw [← iterate_add,← iterate_add] at hj
    have hqpos := hq.1
    have hyfix := hq.2.1
    have hfix := iterate_fixed hyfix (n+j)
    have eq : q=(q-1)+1 := by omega
    rw [eq] at hyfix hfix
    have hb := fixed_iterate_near _ _ (q-1) w hfix hyfix ha
    change Near 5 (iterateBlock w (n+j) y) y at hb
    unfold Near at *; omega
  let l := (List.range 22).map (fun j => iterateBlock w (n+j) x)
  have hsub : l ⊆ List.range' (y-10) 21 := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    have hb := hwindow j
    unfold Near at hb
    apply List.mem_range'.mpr
    exact ⟨iterateBlock w (n+j) x-(y-10),by omega,by omega⟩
  have hrepeat : ∃ i j : Nat, i<j ∧ j<22 ∧ iterateBlock w (n+i) x=iterateBlock w (n+j) x := by
    apply Classical.byContradiction
    intro hnone
    have hnd : l.Nodup := by
      unfold l List.Nodup
      rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_range]
      intro he; exact hnone ⟨i,j,hij,by simpa using hj,he⟩
    have hh := hnd.length_le_of_subset hsub
    simp [l] at hh
  obtain ⟨i,j,hij,hj,he⟩ := hrepeat
  have hreturn : iterateBlock w (j-i) (iterateBlock w (n+i) x)=iterateBlock w (n+i) x := by
    rw [← iterate_add,show n+i+(j-i)=n+j by omega,← he]
  obtain ⟨p,hp,hpe⟩ := exact_period_exists w _ (j-i) (by omega) hreturn
  exact ⟨n+i,p,by omega,hpe,period_multipliers w _ p (iterate_lower w _ _ hx) hpe ha⟩

end G16
