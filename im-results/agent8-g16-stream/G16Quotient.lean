import G16Period

namespace G16Quotient
open G16Period

def correction (s r : Nat) : Nat := 2*(active s r / 5) + if (r+s)%2=0 then 1 else 0

theorem active_shift (s r q : Nat) : active s (r+5*q) =
    active s r + 5*((q+(if (r+s)%2=0 then 1 else 0))/2) := by
  unfold active
  split <;> split <;> omega

theorem active_quotient (s r q : Nat) : active s (r+5*q) =
    active s r %5 + 5*((q+correction s r)/2) := by
  rw [active_shift]
  unfold correction
  split <;> omega

/-- Dyadic floor composition: nested truncation can be removed exactly. -/
theorem floor_comp (q C K D : Nat) (hD : D>0) :
    ((q+C)/D+K)/2 = (q+C+D*K)/(D*2) := by
  rw [← Nat.add_mul_div_right _ _ hD, Nat.div_div_eq_div_mul, Nat.mul_comm K D]

/-- Compute residue and a nonnegative quotient offset for a whole word. -/
def model : List Nat → Nat → Nat × Nat
  | [], r => (r,0)
  | s::ss, r =>
      let (r', K) := model ss (active s r %5)
      (r', correction s r+2*K)

theorem model_exact (ss : List Nat) (r q : Nat) :
    word ss (r+5*q) = (model ss r).1 + 5*((q+(model ss r).2)/2^ss.length) := by
  induction ss generalizing r q with
  | nil => simp [word,model]
  | cons s ss ih =>
    rw [word,active_quotient,ih]
    simp only [model,List.length_cons,Nat.pow_succ]
    rw [← Nat.add_mul_div_right _ _ (by decide : 0<2), Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm 2 (2^ss.length)]
    rw [Nat.mul_comm (model ss (active s r % 5)).2 2, Nat.add_assoc]

#print axioms active_quotient
#print axioms model_exact
end G16Quotient

namespace G16Quotient
open G16Period

def f (D K q : Nat) : Nat := (q+K)/D

theorem fixed_iff (D K q : Nat) (hD : 1<D) :
    f D K q = q ↔ (D-1)*q ≤ K ∧ K ≤ (D-1)*q+D-1 := by
  have hd : D = D-1+1 := by omega
  have hm : q*D = (D-1)*q+q := by
    calc
      q*D = q*(D-1+1) := congrArg (q*·) hd
      _ = _ := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm q (D-1)]
  rw [f,Nat.div_eq_iff (by omega),hm]
  omega

theorem top_fixed (D K : Nat) (hD : 1<D) :
    f D K (K/(D-1)) = K/(D-1) := by
  rw [fixed_iff D K _ hD]
  have hm := Nat.mod_add_div K (D-1)
  have hr := Nat.mod_lt K (by omega : 0<D-1)
  omega

theorem low_fixed (D K : Nat) (hD : 1<D) (ht : 0<K/(D-1))
    (hr : K%(D-1)=0) : f D K (K/(D-1)-1)=K/(D-1)-1 := by
  rw [fixed_iff D K _ hD]
  have hm := Nat.mod_add_div K (D-1)
  have he : (D-1)*(K/(D-1)) = (D-1)*(K/(D-1)-1)+(D-1) := by
    rw [←Nat.mul_succ]; congr 1; omega
  omega

theorem fixed_complete (D K q : Nat) (hD : 1<D) (h : f D K q=q) :
    q=K/(D-1) ∨ (q+1=K/(D-1) ∧ K%(D-1)=0) := by
  let t := K/(D-1)
  have h₁ := (fixed_iff D K q hD).mp h
  have hm := Nat.mod_add_div K (D-1)
  have hr := Nat.mod_lt K (by omega : 0<D-1)
  have hle : q≤t := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<D-1)).mpr
    rw [Nat.mul_comm]
    exact h₁.1
  have hge : t≤q+1 := by
    by_cases hlt : t≤q+1
    · exact hlt
    · have hmul := Nat.mul_le_mul_left (D-1) (show q+2≤t by omega)
      rw [Nat.mul_add] at hmul
      have hh : (D-1)*2 = (D-1)+(D-1) := by omega
      rw [hh] at hmul
      change K % (D-1) + (D-1)*t = K at hm
      omega
  by_cases he : q=t
  · exact Or.inl he
  · have he' : t=q+1 := by omega
    have hmul : (D-1)*t=(D-1)*q+(D-1) := by rw [he',Nat.mul_succ]
    change K % (D-1) + (D-1)*t = K at hm
    exact Or.inr ⟨he'.symm,by omega⟩

#print axioms fixed_iff
#print axioms top_fixed
#print axioms low_fixed
#print axioms fixed_complete
end G16Quotient

namespace G16Quotient
open G16Period

def allEven : List Nat → Nat → Prop
  | [], _ => True
  | s::ss, a => (a+s)%2=0 ∧ allEven ss (active s a)

def allOdd : List Nat → Nat → Prop
  | [], _ => True
  | s::ss, a => (a+s)%2=1 ∧ allOdd ss (active s a)

theorem adjacent_step (s a : Nat) :
    active s (a+5) = active s a + 5 ↔ (a+s)%2=0 := by
  unfold active
  split <;> split <;> omega

theorem paired_parity (ss : List Nat) (a : Nat)
    (h : word ss (a+5)=word ss a+5) : allEven ss a ∧ allOdd ss (a+5) := by
  induction ss generalizing a with
  | nil => simp [allEven,allOdd]
  | cons s ss ih =>
    obtain ⟨d,hd,hdb⟩ := active_gap s a 1
    simp only [Nat.mul_one] at hd
    have h1 : d=1 := by
      by_cases hz : d=0
      · simp [hz] at hd
        simp only [word,hd] at h
        omega
      · omega
    subst d
    simp only [Nat.mul_one] at hd
    have hp := (adjacent_step s a).mp hd
    have hh : word ss (active s a+5)=word ss (active s a)+5 := by
      simpa only [word,hd] using h
    obtain ⟨he,ho⟩ := ih (active s a) hh
    exact ⟨⟨hp,he⟩,⟨by omega,by rwa [hd]⟩⟩

theorem even_pair (ss : List Nat) (a : Nat) (h : allEven ss a) :
    word ss (a+5)=word ss a+5 ∧ allOdd ss (a+5) := by
  induction ss generalizing a with
  | nil => simp [word,allOdd]
  | cons s ss ih =>
    obtain ⟨hp,ht⟩ := h
    have hd := (adjacent_step s a).mpr hp
    obtain ⟨he,ho⟩ := ih (active s a) ht
    exact ⟨by simpa only [word,hd] using he,⟨by omega,by rwa [hd]⟩⟩

theorem odd_pair (ss : List Nat) (a : Nat) (h : allOdd ss (a+5)) :
    word ss (a+5)=word ss a+5 ∧ allEven ss a := by
  induction ss generalizing a with
  | nil => simp [word,allEven]
  | cons s ss ih =>
    obtain ⟨hp,ht⟩ := h
    have he : (a+s)%2=0 := by omega
    have hd := (adjacent_step s a).mpr he
    rw [hd] at ht
    obtain ⟨hw,hp'⟩ := ih (active s a) ht
    exact ⟨by simpa only [word,hd] using hw,⟨he,hp'⟩⟩

theorem paired_fixed (ss : List Nat) (a : Nat)
    (h₀ : word ss a=a) (h₁ : word ss (a+5)=a+5) :
    allEven ss a ∧ allOdd ss (a+5) := by
  exact paired_parity ss a (h₁.trans (congrArg (·+5) h₀).symm)

/-- Any all-even periodic state has an all-odd periodic companion five larger. -/
theorem even_fixed_companion (ss : List Nat) (a : Nat)
    (hf : word ss a=a) (he : allEven ss a) :
    word ss (a+5)=a+5 ∧ allOdd ss (a+5) := by
  obtain ⟨h,ho⟩ := even_pair ss a he
  exact ⟨h.trans (congrArg (·+5) hf),ho⟩

/-- Any all-odd periodic state at least five has an all-even companion. -/
theorem odd_fixed_companion (ss : List Nat) (a : Nat)
    (hf : word ss (a+5)=a+5) (ho : allOdd ss (a+5)) :
    word ss a=a ∧ allEven ss a := by
  obtain ⟨h,he⟩ := odd_pair ss a ho
  exact ⟨by omega,he⟩

#print axioms paired_fixed
#print axioms even_fixed_companion
#print axioms odd_fixed_companion
end G16Quotient
