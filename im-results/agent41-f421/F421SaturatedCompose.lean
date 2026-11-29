import F421SaturatedCapacity

namespace F421SaturatedCarryPlan
open F421DrainPlan (Row bit)

theorem bit_le (c : Row) : bit c≤1 := by cases h : c.mark <;> simp [bit,h]

theorem hits_le (k : Nat) (c : Row) : hits k c≤k := by
  have h := bit_le c
  unfold hits visits
  have := Nat.min_le_left k c.p
  omega

theorem bit_update (k : Nat) (c : Row) :
    bit (update k c)=(visits k c+bit c)%2 := by
  change (if decide ((visits k c+bit c)%2=1)=true then 1 else 0)=(visits k c+bit c)%2
  have h : (visits k c+bit c)%2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hm : (visits k c+bit c)%2=1
  · simp [hm]
  · have hz : (visits k c+bit c)%2=0 := by omega
    simp [hz]

theorem visits_add (k l : Nat) (c : Row) :
    visits (k+l) c = visits k c + visits l (update k c) := by
  change min (k+l) c.p = min k c.p + min l (c.p-min k c.p)
  omega

theorem hits_add (k l : Nat) (c : Row) :
    hits (k+l) c=hits k c+hits l (update k c) := by
  unfold hits
  rw [visits_add,bit_update]
  omega

theorem borrows_add (k l : Nat) (c : Row) :
    borrows (k+l) c=borrows k c+borrows l (update k c) := by
  have h := hits_le k c
  have h' := hits_le l (update k c)
  unfold borrows
  rw [hits_add]
  omega

theorem update_add (k l : Nat) (c : Row) :
    update (k+l) c=update l (update k c) := by
  have h := visits_add k l c
  have hh := hits_add k l c
  have h1 := bit_update (k+l) c
  have h2 := bit_update l (update k c)
  rw [bit_update k c] at h2
  have hm : bit (update (k+l) c)=bit (update l (update k c)) := by omega
  have hm' : (update (k+l) c).mark=(update l (update k c)).mark := by
    cases e1 : (update (k+l) c).mark <;> cases e2 : (update l (update k c)).mark <;> simp [bit,e1,e2] at hm ⊢
  have hp : (update (k+l) c).p=(update l (update k c)).p := by
    change c.p-visits (k+l) c=c.p-visits k c-visits l (update k c); omega
  have hq : (update (k+l) c).q=(update l (update k c)).q := by
    change c.q+hits (k+l) c=c.q+hits k c+hits l (update k c); omega
  generalize he : update (k+l) c = x at hp hq hm' ⊢
  generalize hf : update l (update k c) = y at hp hq hm' ⊢
  cases x <;> cases y <;> simp_all

theorem safeRow_update (k : Nat) (c : Row) (h : safeRow k c) : wellRow (update k c) := by
  refine ⟨by change 2≤c.q+hits k c; have := h.1; omega, ?_⟩
  intro hm
  have he : bit (update k c)=1 := by simp [bit,hm]
  rw [bit_update] at he
  change 1≤c.p-visits k c
  unfold visits at *
  by_cases hp : c.p≤k
  · have hh := h.2.2 hp
    rw [Nat.min_eq_right hp,hh] at he
    omega
  · omega

theorem safeRow_add (k l : Nat) (c : Row) :
    safeRow (k+l) c ↔ safeRow k c ∧ safeRow l (update k c) := by
  constructor
  · intro h
    have h0 : safeRow k c := ⟨h.1,h.2.1,fun hk => h.2.2 (by omega)⟩
    have hw := safeRow_update k c h0
    refine ⟨h0,hw.1,hw.2,?_⟩
    intro hl
    change c.p-visits k c≤l at hl
    have hc : c.p≤k+l := by unfold visits at hl; omega
    have hpar := h.2.2 hc
    rw [bit_update]
    by_cases hk : c.p≤k
    · have hv : visits k c=c.p := Nat.min_eq_right hk
      change (c.p-visits k c+(visits k c+bit c)%2)%2=0
      rw [hv]
      omega
    · have hv : visits k c=k := Nat.min_eq_left (by omega)
      change (c.p-visits k c+(visits k c+bit c)%2)%2=0
      rw [hv]
      omega
  · rintro ⟨h0,h1⟩
    refine ⟨h0.1,h0.2.1,?_⟩
    intro hc
    by_cases hk : c.p≤k
    · exact h0.2.2 hk
    · have hv : visits k c=k := Nat.min_eq_left (by omega)
      have hl : (update k c).p≤l := by change c.p-visits k c≤l; rw [hv]; omega
      have hh := h1.2.2 hl
      rw [bit_update] at hh
      change (c.p-visits k c+(visits k c+bit c)%2)%2=0 at hh
      rw [hv] at hh
      omega

theorem finish_add (k l : Nat) (cs : List Row) :
    finish (k+l) cs=finish l (finish k cs) := by
  induction cs generalizing k l with
  | nil => rfl
  | cons c cs ih => simp only [finish,update_add,borrows_add,ih]

theorem safe_add (k l : Nat) (cs : List Row) :
    safe (k+l) cs ↔ safe k cs ∧ safe l (finish k cs) := by
  induction cs generalizing k l with
  | nil => simp [safe,finish]
  | cons c cs ih =>
    simp only [safe,finish,safeRow_add,borrows_add,ih]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩; exact ⟨⟨h1,h3⟩,h2,h4⟩
    · rintro ⟨⟨h1,h3⟩,h2,h4⟩; exact ⟨⟨h1,h2⟩,h3,h4⟩

theorem safe_zero_iff (cs : List Row) : safe 0 cs ↔ well cs := by
  induction cs with
  | nil => simp [safe,well]
  | cons c cs ih =>
    have h : borrows 0 c=0 := by simp [borrows]
    have hc : safeRow 0 c ↔ wellRow c := by
      unfold safeRow wellRow
      constructor
      · intro h; exact ⟨h.1,h.2.1⟩
      · intro h; refine ⟨h.1,h.2,?_⟩; intro hp
        have hm : c.mark=false := by cases he : c.mark <;> simp_all
        simp [bit,hm,show c.p=0 by omega]
    simp only [safe,h,ih,hc,well,List.mem_cons]
    constructor
    · rintro ⟨hc,ht⟩ x (rfl|hx)
      · exact hc
      · exact ht x hx
    · intro ht; exact ⟨ht c (Or.inl rfl),fun x hx => ht x (Or.inr hx)⟩

theorem maximal_endpoint (cs : List Row) (hw : well cs) :
    well (finish (maxSafe cs) cs) ∧ ¬safe 1 (finish (maxSafe cs) cs) := by
  have h := safe_max cs hw
  have h0 := (safe_add (maxSafe cs) 0 cs).1 (by simpa using h)
  exact ⟨(safe_zero_iff _).1 h0.2,fun hh => not_safe_succ_max cs hw ((safe_add _ _ _).2 ⟨h,hh⟩)⟩

#print axioms maximal_endpoint
#print axioms safe_add
#print axioms finish_add
end F421SaturatedCarryPlan
