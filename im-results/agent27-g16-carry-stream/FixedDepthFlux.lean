import CarryStream

namespace Agent27.G16.FixedDepth

def mass : Signal → Nat
  | .quiet => 0
  | .add a => a
  | .carry c => c+4

def total (w : List Signal) : Nat := (w.map mass).sum

theorem ordinary_conserves (x : Nat) (e : Signal) (hx : 2≤x) :
    (ordinary x e).1 + mass (ordinary x e).2 = x+mass e := by
  cases e with
  | quiet => simp [ordinary,mass]
  | add a => simp [ordinary,mass]
  | carry c =>
    by_cases h : (x+c-2)%2=0 <;> simp [ordinary,mass,h] <;> omega

theorem total_append (u v : List Signal) :
    total (u++v)=total u+total v := by
  simp [total,List.sum_append]

theorem total_repeat (w : List Signal) (n : Nat) :
    total (repeatWord w n)=n*total w := by
  induction n with
  | zero => simp [repeatWord,total]
  | succ n ih => simp [repeatWord,total_append,ih,Nat.succ_mul,Nat.add_comm]

theorem power_dvd (a j : Nat) (h : a≤j) : (2^a:Nat) ∣ 2^j := by
  refine ⟨2^(j-a),?_⟩
  rw [← Nat.pow_add]
  congr 1
  omega

/-- An arithmetic progression with a nonzero residue modulo the dyadic
    factor of its positive period mass cannot meet a power after the first
    term. No constraint on the odd factor of the period is needed. -/
theorem progression_no_power (q a f n j : Nat)
    (hq : 0<q) (hf : 0<f) (hfirst : ∀ k:Nat, q≠2^k)
    (hmod : q%2^a≠0) :
    q+n*(2^a*f)≠2^j := by
  intro he
  by_cases hn : n=0
  · subst n
    simp only [Nat.zero_mul,Nat.add_zero] at he
    exact hfirst j he
  have hs : 2^a ≤ n*(2^a*f) := by
    have h1 : 1≤n*f := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hn (by omega))
    calc
      2^a = 2^a*1 := by simp
      _ ≤ 2^a*(n*f) := Nat.mul_le_mul_left _ h1
      _ = n*(2^a*f) := by ac_rfl
  have hj : a≤j := by
    by_cases hh : a≤j
    · exact hh
    · have hp := Nat.pow_le_pow_right (show 0<2 by decide) (show j≤a by omega)
      omega
  have hd : (2^a:Nat) ∣ 2^j := power_dvd a j hj
  have hz : (n*(2^a*f))%2^a=0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨n*f,by ac_rfl⟩
  have hh := congrArg (fun x:Nat => x%2^a) he
  rw [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_zero_of_dvd hd] at hh
  exact hmod hh

/-- For any prefix of the current period, the cumulative mass after n
    whole periods is an exact arithmetic progression. -/
theorem phase_flux (u w v : List Signal) (q n : Nat) :
    q+total (u++repeatWord w n++v) =
      (q+total (u++v))+n*total w := by
  simp only [total_append,total_repeat]
  omega

/-- Universal fixed-depth phase exclusion, abstracting from the proof
    that a particular lower driver is ultimately periodic. -/
theorem fixed_depth_phase_no_power (u w v : List Signal) (q a f : Nat)
    (hperiod : total w=2^a*f) (hf : 0<f)
    (hpos : 0<q+total (u++v))
    (hfirst : ∀ k:Nat, q+total (u++v)≠2^k)
    (hresidue : (q+total (u++v))%2^a≠0)
    (n j : Nat) :
    q+total (u++repeatWord w n++v)≠2^j := by
  rw [phase_flux,hperiod]
  exact progression_no_power _ a f n j hpos hf hfirst hresidue

end Agent27.G16.FixedDepth

#print axioms Agent27.G16.FixedDepth.ordinary_conserves
#print axioms Agent27.G16.FixedDepth.progression_no_power
#print axioms Agent27.G16.FixedDepth.fixed_depth_phase_no_power
