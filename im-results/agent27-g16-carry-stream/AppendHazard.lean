import AppendCharge

namespace Agent27.G16.AppendCharge
open G16MassWords G16MassBridge G16MassRoot G16MassFinite

def HasSix (w : List Nat) : Prop :=
  ∃ d, (liftN d w).head?=some 6

def LeastEmpty (w : List Nat) (D : Nat) : Prop :=
  liftN D w=[] ∧ ∀ j<D, liftN j w≠[]

theorem liftN_nil (d : Nat) : liftN d []=[] := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [liftN,massNext,G16MassWords.run] using ih

theorem charge_nil (d : Nat) : weighted (charges d [])=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [charges,oneCharge,weighted,massNext,G16MassWords.run,ih]

theorem liftN_add (d e : Nat) (w : List Nat) :
    liftN (d+e) w=liftN e (liftN d w) := by
  induction d generalizing w with
  | zero => simp [liftN]
  | succ d ih =>
    rw [show d+1+e=(d+e)+1 by omega,liftN,liftN,ih]

theorem weighted_split (d e : Nat) (w : List Nat) :
    weighted (charges (d+e) w)=
      weighted (charges d w)+2^d*weighted (charges e (liftN d w)) := by
  induction d generalizing w with
  | zero => simp [charges,weighted,liftN]
  | succ d ih =>
    rw [show d+1+e=(d+e)+1 by omega]
    simp only [charges,weighted,liftN,ih,Nat.pow_succ]
    simp only [Nat.mul_add]
    ac_rfl

theorem weighted_stops (w : List Nat) (D j : Nat)
    (he : liftN D w=[]) (hj : D≤j) :
    weighted (charges j w)=weighted (charges D w) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [weighted_split,he,charge_nil]
  simp

theorem empty_stays (w : List Nat) (D j : Nat)
    (he : liftN D w=[]) (hj : D≤j) : liftN j w=[] := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [liftN_add,he,liftN_nil]

theorem append_head_same (d : Nat) (w : List Nat) (a : Nat)
    (hn : liftN d w≠[]) :
    (liftN d (w++[a+2])).head?=(liftN d w).head? := by
  rw [liftN_append]
  cases evalCharges (charges d w) a with
  | none => rfl
  | some t =>
    cases h : liftN d w with
    | nil => exact False.elim (hn h)
    | cons u us => rfl

theorem headSix_iff_charge (d : Nat) (w : List Nat) (a : Nat)
    (he : liftN d w=[]) :
    (liftN d (w++[a+2])).head?=some 6 ↔
      a+weighted (charges d w)=2^d*4 := by
  rw [liftN_append]
  cases h : evalCharges (charges d w) a with
  | none =>
    rw [he]
    constructor
    · intro hh
      simp at hh
    · intro heq
      have hc := (evalCharges_some_iff (charges d w) a 4).mpr
        (by simpa [charges_length] using heq)
      rw [h] at hc
      contradiction
  | some t =>
    rw [he]
    have hc := (evalCharges_some_iff (charges d w) a t).mp h
    rw [charges_length] at hc
    simp only [List.nil_append,List.head?_cons,Option.some.injEq]
    constructor
    · intro ht
      have ht' : t=4 := by omega
      simpa [ht'] using hc
    · intro ht
      have hpos : 0<(2:Nat)^d := Nat.pow_pos (by decide)
      have hh : (2:Nat)^d*t=2^d*4 := hc.symm.trans ht
      have ht' : t=4 := Nat.eq_of_mul_eq_mul_left hpos hh
      omega

/-- All dangerous appended masses, including the exact depth at which the
first six appears. Only a safe least-empty certificate for the prefix is
needed. This is stronger than testing a particular appended mass. -/
theorem hazard_ray (w : List Nat) (a D : Nat)
    (hs : ¬ HasSix w) (hd : LeastEmpty w D) (j : Nat) :
    (liftN j (w++[a+2])).head?=some 6 ↔
      D≤j ∧ a+weighted (charges D w)=2^j*4 := by
  by_cases hj : D≤j
  · have he := empty_stays w D j hd.1 hj
    rw [headSix_iff_charge j w a he,weighted_stops w D j hd.1 hj]
    simp [hj]
  · have hn := hd.2 j (by omega)
    rw [append_head_same j w a hn]
    constructor
    · intro h
      exact False.elim (hs ⟨j,h⟩)
    · intro h
      exact False.elim (hj h.1)

theorem hasSix_iff_ray (w : List Nat) (a D : Nat)
    (hs : ¬ HasSix w) (hd : LeastEmpty w D) :
    HasSix (w++[a+2]) ↔
      ∃ j, D≤j ∧ a+weighted (charges D w)=2^j*4 := by
  unfold HasSix
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j,(hazard_ray w a D hs hd j).mp h⟩
  · rintro ⟨j,h⟩
    exact ⟨j,(hazard_ray w a D hs hd j).mpr h⟩

theorem sixAvoid_iff_heads (w : List Nat) (d : Nat) :
    sixAvoid d w ↔ ∀ j<d, (liftN j w).head?≠some 6 := by
  induction d generalizing w with
  | zero => simp [sixAvoid]
  | succ d ih =>
    rw [sixAvoid,ih]
    constructor
    · rintro ⟨h,hh⟩ j hj
      cases j with
      | zero => exact h
      | succ j => exact hh j (by omega)
    · intro h
      exact ⟨h 0 (by omega),fun j hj => h (j+1) (by omega)⟩

theorem all_avoid_iff_no_hit (w : List Nat) :
    (∀ d,sixAvoid d w) ↔ ¬ HasSix w := by
  constructor
  · rintro h ⟨j,hj⟩
    exact (sixAvoid_iff_heads w (j+1)).mp (h _) j (by omega) hj
  · intro h d
    apply (sixAvoid_iff_heads w d).mpr
    intro j _ hj
    exact h ⟨j,hj⟩

theorem good_at (w : List Nat) (hg : GoodWord w) (hs : ¬ HasSix w)
    (d : Nat) : GoodWord (liftN d w) := by
  induction d generalizing w with
  | zero => exact hg
  | succ d ih =>
    cases w with
    | nil => simp [liftN_nil,GoodWord]
    | cons u us =>
      have hn : u≠6 := by
        intro he
        apply hs
        exact ⟨0,by simp [liftN,he]⟩
      have hnext : ¬ HasSix (massNext (u::us)) := by
        rintro ⟨j,hj⟩
        exact hs ⟨j+1,hj⟩
      exact ih _ (run_virgin_good u us hg.1 hn hg.2) hnext

theorem safe_mass_bound_empty (f : Nat) (w : List Nat)
    (hg : GoodWord w) (hs : ¬ HasSix w) (hm : w.sum<3*(f+1)) :
    liftN f w=[] := by
  induction f generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons u us =>
      have hu := hg.1
      simp only [List.sum_cons] at hm
      omega
  | succ f ih =>
    cases w with
    | nil => exact liftN_nil _
    | cons u us =>
      have hn : u≠6 := by
        intro he
        exact hs ⟨0,by simp [liftN,he]⟩
      have hnext : ¬ HasSix (massNext (u::us)) := by
        rintro ⟨j,hj⟩
        exact hs ⟨j+1,hj⟩
      have hd := virgin_mass_drop u us hg hn
      exact ih _ (run_virgin_good u us hg.1 hn hg.2) hnext (by omega)

theorem exists_leastEmpty (w : List Nat) (hg : GoodWord w)
    (hs : ¬ HasSix w) : ∃ D,LeastEmpty w D := by
  have hb : ∀ n, liftN n w=[] → ∃ D,LeastEmpty w D := by
    intro n
    induction n with
    | zero =>
      intro he
      exact ⟨0,he,fun j hj => by omega⟩
    | succ n ih =>
      intro he
      by_cases hh : liftN n w=[]
      · exact ih hh
      · refine ⟨n+1,he,?_⟩
        intro j hj hj'
        exact hh (empty_stays w j n hj' (by omega))
  exact hb _ (safe_mass_bound_empty (w.sum/3) w hg hs (by omega))

#print axioms Agent27.G16.AppendCharge.hazard_ray
#print axioms Agent27.G16.AppendCharge.hasSix_iff_ray
#print axioms Agent27.G16.AppendCharge.all_avoid_iff_no_hit
#print axioms Agent27.G16.AppendCharge.exists_leastEmpty
end Agent27.G16.AppendCharge
