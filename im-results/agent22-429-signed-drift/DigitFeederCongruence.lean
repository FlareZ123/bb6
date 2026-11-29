import DigitFrontier

namespace Signed429Digit
open Signed429
set_option linter.constructorNameAsVariable false

/-- Raw branch29 feeder paths have an exact digit clock from the first F
endpoint, including its affine parameter normalization. -/
theorem feeder_digit_from_start (a b : Nat → Int) (c : Nat) (hc : 4≤c)
    (ha : a 0=29-32*(c:Int)) (hb : b 0=55-64*(c:Int))
    (h : ∀ n, Raw (a n) (b n) (a (n+1)) (b (n+1))) :
    ∃ u r : Nat → Nat, ∃ d : Nat → Digit,
      InfinitePath u r d ∧ u 0=16*(c-1) ∧ r 0=64*(c-1)+9 := by
  let U := fun n => cu (a (indices a b n))
  let D := fun n => cd (a (indices a b n)) (b (indices a b n))
  have hs := (feeder_infinite_mixed a b (c:Int) (by omega) ha hb h).1 0
  have hfirst := h 0
  rw [ha,hb] at hfirst
  have hcoords : U 0=16*((c:Int)-1) ∧ D 0=32*((c:Int)-1)+18 := by
    dsimp [U,D,indices,cu,cd]
    cases hfirst with
    | f hg hp hx hy => simp only [Nat.zero_add] at hx hy; omega
    | e hg hp hb hx hy => omega
    | s hg hp hb hx hy => omega
  have he : (D 0).toNat%2=0 := by rw [hcoords.2]; omega
  have hp := source_infinite_digit_path_even U D hs he
      (fun n => nextIndex_block a b h (indices a b n))
  refine ⟨_,_,_,hp,?_,?_⟩
  · change (U (digitIndices U 0 0)).toNat=16*(c-1)
    rw [digitIndices,hcoords.1]; omega
  · change (6*(U (digitIndices U 0 0)).toNat+(D (digitIndices U 0 0)).toNat)/2=64*(c-1)+9
    rw [digitIndices,hcoords.1,hcoords.2]; omega

/-- Each binary word of length n+2 selects at most one parameter residue
modulo 4^n on the affine feeder line. This is independent of Bad guards. -/
theorem feeder_common_word_dvd {u r v s : Nat → Nat} {d e : Nat → Digit}
    {n a b : Nat} (hab : a≤b)
    (h : FinitePath u r d (n+2)) (h' : FinitePath v s e (n+2))
    (hu : u 0=16*a) (hv : v 0=16*b)
    (hr : r 0=64*a+9) (hs : s 0=64*b+9)
    (hm : ∀ i, i<n+2 → mark (d i)=mark (e i)) : 4^n ∣ b-a := by
  let L := b-a
  have htyped (i : Nat) (hi : i<n+2) : d i=e i := by
    apply digit_eq_of_mark_parity (hm i hi) _ (h.step i hi).typeParity (h'.step i hi).typeParity
    rw [rank_parity h i (by omega),rank_parity h' i (by omega),hr,hs]
    omega
  have hrank (i : Nat) (hi : i≤n+2) : s i=r i+64*L := by
    induction i with
    | zero => rw [hr,hs]; dsimp [L]; omega
    | succ i ih =>
      have h1 := (h.step i (by omega)).rank
      have h2 := (h'.step i (by omega)).rank
      rw [←htyped i (by omega)] at h2
      have hh := ih (by omega)
      omega
  have hheight (i : Nat) (hi : i≤n+2) : u i≤v i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h1 := (h.step i (by omega)).height
      have h2 := (h'.step i (by omega)).height
      rw [←htyped i (by omega),hrank i (by omega)] at h2
      have hh := ih (by omega)
      cases hd : d i <;> simp [hd,mark,offset] at h1 h2 <;> omega
  have hdiff (i : Nat) (hi : i<n+2) : 4*(v (i+1)-u (i+1))=(v i-u i)+64*L*mark (d i) := by
    have h1 := (h.step i hi).height
    have h2 := (h'.step i hi).height
    rw [←htyped i hi,hrank i (by omega)] at h2
    have hh := hheight i (by omega)
    have hh' := hheight (i+1) (by omega)
    cases hd : d i <;> simp [hd,mark,offset] at h1 h2 ⊢ <;> omega
  have hmul (i : Nat) (hi : i≤n+2) : ∃ q : Nat, 4^i*(v i-u i)=16*L*(1+4*q) := by
    induction i with
    | zero => refine ⟨0,?_⟩; simp [hu,hv,L]; omega
    | succ i ih =>
      obtain ⟨q,hq⟩ := ih (by omega)
      refine ⟨q+4^i*mark (d i),?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,hdiff i (by omega),Nat.mul_add,hq]
      rw [Nat.mul_add 4 q,←Nat.add_assoc,Nat.mul_add]
      have heq : 4^i*(64*L*mark (d i))=16*L*(4*(4^i*mark (d i))) := by
        calc
          _ = 4^i*((16*4)*L*mark (d i)) := by rfl
          _ = _ := by ac_rfl
      rw [heq]
      simp only [Nat.mul_add]
  obtain ⟨q,hq⟩ := hmul (n+2) (by omega)
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide,Nat.mul_comm (4^n) 16,Nat.mul_assoc, Nat.mul_assoc] at hq
  have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0<16) hq
  have hdvd : 4^n ∣ L*(1+4*q) := ⟨v (n+2)-u (n+2),heq.symm⟩
  have hc : Nat.Coprime 4 (1+4*q) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec]
    rw [Nat.add_mul_mod_self_left]
    decide
  exact (hc.pow_left n).dvd_of_dvd_mul_right hdvd

private def feederCode (d : Nat → Digit) : Nat → Nat
  | 0 => 0
  | n+1 => 2*feederCode d n+mark (d n)

private theorem feederCode_bound (d : Nat → Digit) (n : Nat) : feederCode d n<2^n := by
  induction n with
  | zero => simp [feederCode]
  | succ n ih =>
    simp only [feederCode,Nat.pow_succ]
    have hm := mark_le_one (d n)
    omega

private theorem feederCode_inj {d e : Nat → Digit} {n : Nat} (he : feederCode d n=feederCode e n) :
    ∀ i, i<n → mark (d i)=mark (e i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [feederCode] at he
    have hm := mark_le_one (d n)
    have hm' := mark_le_one (e n)
    have he' : feederCode d n=feederCode e n := by omega
    intro i hi
    by_cases hh : i=n
    · subst i; omega
    · exact ih he' i (by omega)

/-- In any interval of width 4^n at most 2^(n+2) distinct parameters
admit a safe path of n+2 digits from the feeder affine line. -/
theorem feeder_parameter_count {u r : Nat → Nat → Nat} {d : Nat → Nat → Digit}
    {t : Nat → Nat} {A n m : Nat}
    (hp : ∀ i, i<m → FinitePath (u i) (r i) (d i) (n+2))
    (ht : ∀ i, i<m → A≤t i ∧ t i<A+4^n)
    (hu : ∀ i, i<m → u i 0=16*t i ∧ r i 0=64*t i+9)
    (hdis : ∀ i j, i<m → j<m → t i=t j → i=j) : m≤2^(n+2) := by
  let code := fun i => feederCode (d i) (n+2)
  have hinj (i j : Nat) (hi : i<m) (hj : j<m) (he : code i=code j) : i=j := by
    have hm := feederCode_inj he
    have hti := ht i hi
    have htj := ht j hj
    have hti' := hu i hi
    have htj' := hu j hj
    by_cases hle : t i≤t j
    · have hd := feeder_common_word_dvd hle (hp i hi) (hp j hj) hti'.1 htj'.1 hti'.2 htj'.2 hm
      have hz := Nat.dvd_iff_mod_eq_zero.mp hd
      rw [Nat.mod_eq_of_lt (by omega : t j-t i<4^n)] at hz
      exact hdis i j hi hj (by omega)
    · have hd := feeder_common_word_dvd (by omega : t j≤t i) (hp j hj) (hp i hi) htj'.1 hti'.1 htj'.2 hti'.2 (fun k hk => (hm k hk).symm)
      have hz := Nat.dvd_iff_mod_eq_zero.mp hd
      rw [Nat.mod_eq_of_lt (by omega : t i-t j<4^n)] at hz
      exact hdis i j hi hj (by omega)
  let xs := (List.range m).map code
  have hn : xs.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj he
    have hi' : i<m := by simpa [xs] using hi
    have hj' : j<m := by simpa [xs] using hj
    have he' : code i=code j := by simpa [xs,List.getElem_map] using he
    exact hinj i j hi' hj' he'
  have hsub : xs ⊆ List.range (2^(n+2)) := by
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
    rw [←he,List.mem_range]
    exact feederCode_bound (d i) (n+2)
  have hlen := List.Nodup.length_le_of_subset hn hsub
  simpa [xs] using hlen

#print axioms feeder_parameter_count
#print axioms feeder_digit_from_start
#print axioms feeder_common_word_dvd
end Signed429Digit
