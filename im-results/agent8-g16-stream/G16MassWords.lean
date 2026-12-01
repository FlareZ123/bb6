import G16BoundedPeriodsTrace

namespace G16MassWords
open G16BoundedPeriods

/-- The state between grouped incoming carries and pending outgoing mass.
The Boolean is true precisely when the input ends in a passive emission. -/
def step (x u : Nat) : Nat × Bool × Nat :=
  let e := (x+u)%2 == 1
  let y := (x+u-2+5*(if e then 1 else 0))/2
  (y,e,x+u-y)

def run (x a : Nat) : List Nat → Nat × Nat × List Nat
  | [] => (x,a,[])
  | u::us =>
    let (y,e,m) := step x u
    if e then run y (a+m) us
    else
      let (z,b,vs) := run y 0 us
      (z,b,(a+m)::vs)

theorem run_append (x a : Nat) (p q : List Nat) :
    run x a (p++q) =
      let (y,b,vs) := run x a p
      let (z,c,ws) := run y b q
      (z,c,vs++ws) := by
  induction p generalizing x a with
  | nil => simp [run]
  | cons u us ih =>
    simp only [List.cons_append,run]
    rcases h : step x u with ⟨y,e,m⟩
    cases e <;> simp only [h, Bool.false_eq_true, if_false, if_true]
    · rw [ih]
      rcases run y 0 us with ⟨z,b,vs⟩
      rcases hh : run z b q with ⟨t,c,ws⟩
      simp [hh]
    · exact ih y (a+m)

/-- Exact, finite seed and cycle words of the first two source layers,
    after omitting quiet phases and grouping all passive mass. -/
theorem seed_first : run 9 0 [8,8] = (8,0,[17]) := by decide
theorem cycle_first : run 8 0 [8,8,8,8] = (8,0,[9,23]) := by decide
theorem seed_second : run 10 0 [17,9,23,9,23,9,23,9] = (14,0,[25,18,75]) := by decide
theorem cycle_second : run 14 0 [23,9,23,9] = (14,0,[64]) := by decide

theorem even_step (x u : Nat) (hu : 5≤u) (h : (x+u)%2=0) :
    step x u = ((x+u-2)/2,false,(x+u-2)/2+2) := by
  unfold step
  simp [h]
  omega

theorem odd_step (x u : Nat) (hu : 5≤u) (h : (x+u)%2=1) :
    step x u = ((x+u+3)/2,true,(x+u+3)/2-3) := by
  unfold step
  simp [h]
  omega

theorem first_even_four_iff (u : Nat) (hu : 5≤u) (he : u%2=0) :
    (step 0 u).2.2=4 ↔ u=6 := by
  rw [even_step 0 u hu (by simpa using he)]
  simp
  omega

theorem first_good (u : Nat) (hu : 5≤u) (hn : u≠6) :
    3≤(step 0 u).1 ∧
      ((step 0 u).2.1=false → 5≤(step 0 u).2.2) ∧
      ((step 0 u).2.1=true → 1≤(step 0 u).2.2) := by
  by_cases he : u%2=0
  · rw [even_step 0 u hu (by simpa using he)]
    simp
    omega
  · have ho : (0+u)%2=1 := by omega
    rw [odd_step 0 u hu ho]
    simp
    omega

theorem later_good (x u : Nat) (hx : 3≤x) (hu : 6≤u) :
    3≤(step x u).1 ∧
      ((step x u).2.1=false → 6≤(step x u).2.2) ∧
      ((step x u).2.1=true → 1≤(step x u).2.2) := by
  by_cases he : (x+u)%2=0
  · rw [even_step x u (by omega) he]
    simp
    omega
  · have ho : (x+u)%2=1 := by omega
    rw [odd_step x u (by omega) ho]
    simp
    omega

theorem run_later_good (x a : Nat) (us : List Nat) (hx : 3≤x)
    (hu : ∀u∈us,6≤u) :
    3≤(run x a us).1 ∧ ∀v∈(run x a us).2.2,6≤v := by
  induction us generalizing x a with
  | nil => simp [run,hx]
  | cons u us ih =>
    have hg := later_good x u hx (hu u (by simp))
    have ht : ∀v∈us,6≤v := fun v hv => hu v (by simp [hv])
    simp only [run]
    rcases h : step x u with ⟨y,e,m⟩
    rw [h] at hg
    simp only at hg
    cases e
    · simp only [h,Bool.false_eq_true,if_false]
      have hr := ih y 0 hg.1 ht
      rcases hh : run y 0 us with ⟨z,b,vs⟩
      rw [hh] at hr
      simp only at hr
      refine ⟨hr.1,?_⟩
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl|hv
      · have hm := hg.2.1 rfl
        omega
      · exact hr.2 v hv
    · simp only [h,if_true]
      exact ih y (a+m) hg.1 ht

/-- No later small group can create a zero carry once the first input
    is safe. Every output group is at least 6 except possibly the first,
    which is at least 5. -/
def GoodWord : List Nat → Prop
  | [] => True
  | v::vs => 5≤v ∧ ∀w∈vs,6≤w

theorem run_virgin_good (u : Nat) (us : List Nat) (hu : 5≤u) (hn : u≠6)
    (ht : ∀v∈us,6≤v) : GoodWord (run 0 0 (u::us)).2.2 := by
  have hg := first_good u hu hn
  simp only [run]
  rcases h : step 0 u with ⟨y,e,m⟩
  rw [h] at hg
  simp only at hg
  cases e
  · simp only [h,Bool.false_eq_true,if_false,Nat.zero_add]
    have hr := run_later_good y 0 us hg.1 ht
    rcases hh : run y 0 us with ⟨z,b,vs⟩
    rw [hh] at hr
    exact ⟨hg.2.1 rfl,hr.2⟩
  · simp only [h,if_true,Nat.zero_add]
    have hr := run_later_good y m us hg.1 ht
    cases hw : (run y m us).2.2 with
    | nil => trivial
    | cons v vs =>
      have hv := hr.2 v (by simp [hw])
      exact ⟨by omega,fun w hw' => hr.2 w (by simp [hw,hw'])⟩

theorem virgin_bad (us : List Nat) : (run 0 0 (6::us)).2.2.head?=some 4 := by
  simp [run,step]

/-- A nonnegative correction path 2y=x+c. This is the shifted state
    recurrence in any cyclic grouped driver, with c=u-M+5e. -/
inductive AvgPath : Int → List Int → Int → Prop
  | nil (x : Int) : AvgPath x [] x
  | cons {x y z c : Int} {cs : List Int}
      (h : 2*y=x+c) (ht : AvgPath y cs z) : AvgPath x (c::cs) z

theorem AvgPath.lower {x z : Int} {cs : List Int} (h : AvgPath x cs z)
    (hm : ∀c∈cs,0≤c) (hx : 0≤x) : 0≤z := by
  induction h with
  | nil => exact hx
  | @cons x y z c cs he ht ih =>
    have hc := hm c (by simp)
    exact ih (fun c hc => hm c (by simp [hc])) (by omega)

theorem AvgPath.positive {x z : Int} {cs : List Int} (h : AvgPath x cs z)
    (hm : ∀c∈cs,0≤c) (hx : 0<x) : 0<z := by
  induction h with
  | nil => exact hx
  | @cons x y z c cs he ht ih =>
    have hc := hm c (by simp)
    exact ih (fun c hc => hm c (by simp [hc])) (by omega)

theorem AvgPath.strict {x z : Int} {cs : List Int} (h : AvgPath x cs z)
    (hm : ∀c∈cs,0≤c) (hx : 0≤x) (hp : ∃c∈cs,0<c) : 0<z := by
  induction h with
  | nil => simp at hp
  | @cons x y z c cs he ht ih =>
    have hc := hm c (by simp)
    have htail : ∀c∈cs,0≤c := fun a ha => hm a (by simp [ha])
    obtain ⟨a,ha,ha'⟩ := hp
    simp only [List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact ht.positive htail (by omega)
    · exact ih htail (by omega) ⟨a,ha,ha'⟩

theorem AvgPath.above_negative {x z L : Int} {cs : List Int} (h : AvgPath x cs z)
    (hm : ∀c∈cs,0≤c) (hL : L<0) (hx : L<x) : L<z := by
  induction h with
  | nil => exact hx
  | @cons x y z c cs he ht ih =>
    have hc := hm c (by simp)
    exact ih (fun c hc => hm c (by simp [hc])) (by omega)

theorem AvgPath.closed_floor {x : Int} {cs : List Int} (h : AvgPath x cs x)
    (hm : ∀c∈cs,0≤c) (hn : cs≠[]) : 0≤x := by
  by_cases hx : 0≤x
  · exact hx
  · cases h with
    | nil => contradiction
    | @cons x y z c cs he ht =>
      have hc := hm c (by simp)
      have hlt : x<x := ht.above_negative (fun c hc => hm c (by simp [hc])) (by omega : x<0) (by omega)
      omega

theorem AvgPath.closed_strict {x : Int} {cs : List Int} (h : AvgPath x cs x)
    (hm : ∀c∈cs,0≤c) (hp : ∃c∈cs,0<c) : 0<x := by
  have hn : cs≠[] := by intro hh; subst cs; simp at hp
  exact h.strict hm (h.closed_floor hm hn) hp

def corrections (M : Nat) : List Nat → List Bool → List Int
  | u::us,e::es => ((u:Int)-(M:Int)+5*(if e then 1 else 0))::corrections M us es
  | _,_ => []

theorem path_shift {x z : Int} {us : List Nat} {es : List Bool}
    (h : Path x us es z) (M : Nat) :
    AvgPath (x-((M:Int)-2)) (corrections M us es) (z-((M:Int)-2)) := by
  induction h with
  | nil => exact AvgPath.nil _
  | cons h ht ih =>
    apply AvgPath.cons _ ih
    omega

theorem path_nonneg_corrections {x z : Int} {us : List Nat} {es : List Bool}
    (h : Path x us es z) (M : Nat) (hm : ∀u∈us,M≤u) :
    ∀c∈corrections M us es,0≤c := by
  induction h with
  | nil => simp [corrections]
  | @cons x y z u us e es he ht ih =>
    intro c hc
    simp only [corrections,List.mem_cons] at hc
    rcases hc with rfl|hc
    · have hmu := hm u (by simp)
      cases e <;> simp <;> omega
    · exact ih (fun u hu => hm u (by simp [hu])) c hc

theorem path_positive_correction {x z : Int} {us : List Nat} {es : List Bool}
    (h : Path x us es z) (M : Nat) (hm : ∀u∈us,M≤u)
    (hp : (∃u∈us,M<u) ∨ true∈es) : ∃c∈corrections M us es,0<c := by
  induction h with
  | nil => simp at hp
  | @cons x y z u us e es he ht ih =>
    have hmu := hm u (by simp)
    by_cases hpos : M<u ∨ e=true
    · refine ⟨(u:Int)-(M:Int)+5*(if e then 1 else 0),by simp [corrections],?_⟩
      cases e <;> simp at hpos ⊢ <;> omega
    · have htail : (∃u∈us,M<u) ∨ true∈es := by
        rcases hp with ⟨a,ha,hlt⟩|he'
        · simp only [List.mem_cons] at ha
          rcases ha with rfl|ha
          · exact False.elim (hpos (Or.inl hlt))
          · exact Or.inl ⟨a,ha,hlt⟩
        · simp only [List.mem_cons] at he'
          rcases he' with he'|he'
          · exact False.elim (hpos (Or.inr he'.symm))
          · exact Or.inr he'
      obtain ⟨c,hc,hc'⟩ := ih (fun a ha => hm a (by simp [ha])) htail
      exact ⟨c,by simp [corrections,hc],hc'⟩

theorem cycle_floor {x : Int} {us : List Nat} {es : List Bool}
    (h : Path x us es x) (M : Nat) (hm : ∀u∈us,M≤u) (hn : us≠[]) : (M:Int)-2≤x := by
  have hc : corrections M us es≠[] := by cases h <;> simp_all [corrections]
  have hp := (path_shift h M).closed_floor (path_nonneg_corrections h M hm) hc
  omega

theorem cycle_strict {x : Int} {us : List Nat} {es : List Bool}
    (h : Path x us es x) (M : Nat) (hm : ∀u∈us,M≤u)
    (hp : (∃u∈us,M<u) ∨ true∈es) : (M:Int)-1≤x := by
  have hh := (path_shift h M).closed_strict (path_nonneg_corrections h M hm) (path_positive_correction h M hm hp)
  omega

#print axioms run_append
#print axioms seed_first
#print axioms cycle_first
#print axioms seed_second
#print axioms cycle_second
#print axioms first_even_four_iff
#print axioms run_virgin_good
#print axioms virgin_bad
#print axioms cycle_floor
#print axioms cycle_strict

end G16MassWords
