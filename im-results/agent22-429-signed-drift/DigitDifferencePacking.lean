import SignedDigitClock

namespace Signed429Digit

/-- A positive-scale integer recurrence with a nonnegative forcing term
enters the nonnegative cone after logarithmically many steps. -/
theorem nonneg_after (f : Nat → Int) (N P t : Nat)
    (h0 : -(P:Int)<f 0) (hs : ∀ i, i<N → f i≤4*f (i+1))
    (hpow : P<4^t) (i : Nat) (hti : t≤i) (hi : i≤N) : 0≤f i := by
  have hg (j : Nat) (hj : j≤N) : f 0≤(4:Int)^j*f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        f 0≤(4:Int)^j*f j := ih (by omega)
        _≤(4:Int)^j*(4*f (j+1)) :=
          Int.mul_le_mul_of_nonneg_left (hs j (by omega)) (Int.pow_nonneg (by decide))
        _=(4:Int)^(j+1)*f (j+1) := by rw [Int.pow_succ,Int.mul_assoc]
  have hp : (P:Int)<(4:Int)^i := by
    have hh := Nat.lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide) hti)
    have hc := Int.ofNat_lt.mpr hh
    simpa [Int.natCast_pow] using hc
  apply Classical.byContradiction
  intro hn
  have hneg : f i≤ -1 := by omega
  have hh := Int.mul_le_mul_of_nonneg_left hneg (Int.pow_nonneg (n:=4) (m:=i) (by decide))
  rw [Int.mul_neg,Int.mul_one] at hh
  have hgi := hg i hi
  omega

theorem finite_rank_gap {u r v s : Nat → Nat} {d : Nat → Digit} {N : Nat}
    (h : FinitePath u r d N) (h' : FinitePath v s d N) (hr : r 0<s 0)
    (i : Nat) (hi : i≤N) : s i=r i+(s 0-r 0) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have h1 := (h.step i (by omega)).rank
    have h2 := (h'.step i (by omega)).rank
    have hh := ih (by omega)
    omega

/-- The rank difference is fixed when typed digit factors match. After
`t` digits the integer height difference lies in the weak slope cone. -/
theorem shared_factor_cone {u r v s : Nat → Nat} {d : Nat → Digit} {N P t : Nat}
    (h : FinitePath u r d N) (h' : FinitePath v s d N) (hr : r 0<s 0)
    (hP : r 0≤P ∧ s 0≤P) (hpow : P<4^t) :
    let L := s 0-r 0
    let z := fun i => ((v i:Int)-(u i:Int)).toNat
    (∀ i, t≤i → i≤N → 3*z i≤L) ∧
    (∀ i, t≤i → i<N → 4*z (i+1)=z i+L*mark (d i)) := by
  let L := s 0-r 0
  let f : Nat → Int := fun i => (v i:Int)-(u i:Int)
  let g : Nat → Int := fun i => (L:Int)-3*f i
  let z : Nat → Nat := fun i => (f i).toNat
  have hL : 0<L := by dsimp [L]; omega
  have hf (i : Nat) (hi : i<N) : 4*f (i+1)=f i+(L:Int)*(mark (d i):Int) := by
    have h1 := (h.step i hi).height
    have h2 := (h'.step i hi).height
    have he := finite_rank_gap h h' hr i (by omega)
    rw [he] at h2
    dsimp [f,L]
    cases hd : d i <;> simp [hd,mark,offset] at h1 h2 ⊢ <;> omega
  have hf0 : -(P:Int)<f 0 := by
    have h1 := (h.interior 0 (by omega)).2.1
    have h2 := (h'.interior 0 (by omega)).1
    dsimp [f]; omega
  have hg0 : -(P:Int)<g 0 := by
    have h1 := (h'.interior 0 (by omega)).2.1
    have h2 := (h.interior 0 (by omega)).1
    dsimp [g,f,L]; omega
  have hfmono (i : Nat) (hi : i<N) : f i≤4*f (i+1) := by
    have hh := hf i hi
    have hm := Int.mul_nonneg (Int.natCast_nonneg L) (Int.natCast_nonneg (mark (d i)))
    omega
  have hgmono (i : Nat) (hi : i<N) : g i≤4*g (i+1) := by
    have hh := hf i hi
    dsimp [g]
    cases hd : d i <;> simp [hd,mark] at hh <;> omega
  have hz (i : Nat) (hi : t≤i) (hi' : i≤N) : (z i:Int)=f i :=
    Int.toNat_of_nonneg (nonneg_after f N P t hf0 hfmono hpow i hi hi')
  change (∀ i, t≤i → i≤N → 3*z i≤L) ∧ (∀ i, t≤i → i<N → 4*z (i+1)=z i+L*mark (d i))
  constructor
  · intro i hi hi'
    have hg := nonneg_after g N P t hg0 hgmono hpow i hi hi'
    dsimp [g] at hg
    rw [←hz i hi hi'] at hg
    omega
  · intro i hi hi'
    have hh := hf i hi'
    rw [←hz i hi (by omega),←hz (i+1) (by omega) (by omega)] at hh
    exact_mod_cast hh

/-- Two possible binary digits and weak-cone sources have unique inverse. -/
theorem slope_reverse_unique {L x y z bx by' : Nat} (hL : 0<L)
    (hx : 3*x≤L) (hy : 3*y≤L) (hb : bx≤1) (hb' : by'≤1)
    (hs : 4*z=x+L*bx) (ht : 4*z=y+L*by') : x=y ∧ bx=by' := by
  have hb0 : bx=0 ∨ bx=1 := by omega
  have hb1 : by'=0 ∨ by'=1 := by omega
  rcases hb0 with h|h <;> rcases hb1 with h'|h' <;> simp [h,h'] at hs ht ⊢ <;> omega

private def binCode (b : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*binCode b a n+b (a+n)

private def quadCode (b : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => quadCode b a n+4^n*b (a+n)

private theorem binCode_bound (b : Nat → Nat) (hb : ∀ i, b i≤1) (a n : Nat) :
    binCode b a n<2^n := by
  induction n with
  | zero => simp [binCode]
  | succ n ih =>
    simp only [binCode,Nat.pow_succ]
    have hh := hb (a+n)
    omega

private theorem binCode_quad_eq (b : Nat → Nat) (hb : ∀ i, b i≤1) (a c n : Nat)
    (h : binCode b a n=binCode b c n) : quadCode b a n=quadCode b c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binCode] at h
    have h1 := hb (a+n)
    have h2 := hb (c+n)
    have h3 : b (a+n)=b (c+n) := by omega
    have h4 : binCode b a n=binCode b c n := by omega
    simp only [quadCode,ih h4,h3]

private theorem history_equation (z b : Nat → Nat) (L a n : Nat)
    (hs : ∀ i, a≤i → i<a+n → 4*z (i+1)=z i+L*b i) :
    4^n*z (a+n)=z a+L*quadCode b a n := by
  induction n with
  | zero => simp [quadCode]
  | succ n ih =>
    have hh := hs (a+n) (by omega) (by omega)
    have hi := ih (fun i ha hi => hs i ha (by omega))
    rw [Nat.pow_succ, Nat.mul_assoc,show a+(n+1)=a+n+1 by omega,hh, Nat.mul_add,hi]
    simp only [quadCode,Nat.mul_add]
    ac_rfl

private theorem equal_remainder_small_diff {x y B : Nat} (_hB : 0<B)
    (hrem : x%B=y%B) (hxy : x≤y) (hdiff : y-x<B) : x=y := by
  have hdiv : (y-x)%B=0 := Nat.sub_mod_eq_zero_of_mod_eq hrem.symm
  rw [Nat.mod_eq_of_lt hdiff] at hdiv
  omega

/-- A deep h-digit slope history consumes one of 2^h binary words and one
of at most floor(L/(3*4^h))+1 integer positions within its interval. -/
theorem deep_history_repeat (z b : Nat → Nat) (L t h N : Nat)
    (hb : ∀ i, b i≤1)
    (hc : ∀ i, t≤i → i≤N → 3*z i≤L)
    (hs : ∀ i, t≤i → i<N → 4*z (i+1)=z i+L*b i)
    (hlen : t+h+2^h*(L/(3*4^h)+1)≤N) :
    let B := 2^h*(L/(3*4^h)+1)
    ∃ i j, N-B≤i ∧ i<j ∧ j≤N ∧ z i=z j := by
  let A := L/(3*4^h)+1
  let B := 2^h*A
  let start := N-B
  let code := fun i => binCode b (start+i-h) h*A+z (start+i)%A
  have hA : 0<A := Nat.succ_pos _
  have hB : 0<B := Nat.mul_pos (Nat.pow_pos (by decide)) hA
  change t+h+B≤N at hlen
  have hstart : t+h≤start := by dsimp [start]; omega
  have hidx (i : Nat) (hi : i≤B) : start+i≤N := by dsimp [start] at *; omega
  have hcode (i : Nat) (hi : i≤B) : code i<B := by
    have hbnd := binCode_bound b hb (start+i-h) h
    have hrem := Nat.mod_lt (z (start+i)) hA
    have hm : (binCode b (start+i-h) h+1)*A≤2^h*A :=
      Nat.mul_le_mul_right A (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    dsimp [code,B]
    omega
  have hequal (i j : Nat) (hi : i≤B) (hj : j≤B) (he : code i=code j) : z (start+i)=z (start+j) := by
    let x := start+i
    let y := start+j
    have hx : t+h≤x := by dsimp [x]; omega
    have hy : t+h≤y := by dsimp [y]; omega
    have hxN : x≤N := hidx i hi
    have hyN : y≤N := hidx j hj
    have hrx := Nat.mod_lt (z x) hA
    have hry := Nat.mod_lt (z y) hA
    change binCode b (x-h) h*A+z x%A=binCode b (y-h) h*A+z y%A at he
    have hrem := congrArg (fun k : Nat => k%A) he
    simp only [Nat.add_comm (binCode b (x-h) h*A),Nat.add_comm (binCode b (y-h) h*A),
      Nat.add_mul_mod_self_right,Nat.mod_mod] at hrem
    have hmul : binCode b (x-h) h*A=binCode b (y-h) h*A := by omega
    have hbin := Nat.mul_right_cancel hA hmul
    have hquad := binCode_quad_eq b hb (x-h) (y-h) h hbin
    have hx' := history_equation z b L (x-h) h (fun k hk hk' => hs k (by omega) (by omega))
    have hy' := history_equation z b L (y-h) h (fun k hk hk' => hs k (by omega) (by omega))
    rw [show x-h+h=x by omega] at hx'
    rw [show y-h+h=y by omega,←hquad] at hy'
    have hxc := hc (x-h) (by omega) (by omega)
    have hyc := hc (y-h) (by omega) (by omega)
    have hpow : 0<3*4^h := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have hdiff (a c : Nat) (ha : a≤c) (ha' : 3*a≤L) (hc' : 3*c≤L)
        (e : 4^h*(z y-z x)=c-a) : z y-z x<A := by
      have hh : 3*(4^h*(z y-z x))≤L := by rw [e]; omega
      rw [←Nat.mul_assoc,Nat.mul_comm (3*4^h)] at hh
      have hh' := (Nat.le_div_iff_mul_le hpow).mpr hh
      dsimp [A]; omega
    by_cases hxy : z x≤z y
    · have hsub : 4^h*(z y-z x)=z (y-h)-z (x-h) := by
        rw [Nat.mul_sub_left_distrib,hy',hx']
        omega
      have hlt : z y-z x<A := hdiff (z (x-h)) (z (y-h)) (by
        have hm := Nat.mul_le_mul_left (4^h) hxy
        omega) hxc hyc hsub
      exact equal_remainder_small_diff hA hrem hxy hlt
    · have hsub : 4^h*(z x-z y)=z (x-h)-z (y-h) := by
        rw [Nat.mul_sub_left_distrib,hy',hx']
        omega
      have hh : 3*(4^h*(z x-z y))≤L := by rw [hsub]; omega
      rw [←Nat.mul_assoc,Nat.mul_comm (3*4^h)] at hh
      have hh' := (Nat.le_div_iff_mul_le hpow).mpr hh
      have hlt : z x-z y<A := by dsimp [A]; omega
      exact (equal_remainder_small_diff hA hrem.symm (by omega) hlt).symm
  change ∃ i j, N-B≤i ∧ i<j ∧ j≤N ∧ z i=z j
  classical
  by_cases hex : ∃ i j, N-B≤i ∧ i<j ∧ j≤N ∧ z i=z j
  · exact hex
  exfalso
  let xs := (List.range (B+1)).map code
  have hnd : xs.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj he
    have hi' : i≤B := by
      have hlt : i<B+1 := by simpa [xs] using hi
      omega
    have hj' : j≤B := by
      have hlt : j<B+1 := by simpa [xs] using hj
      omega
    have he' : code i=code j := by simpa [xs,List.getElem_map] using he
    have hz := hequal i j hi' hj' he'
    rcases Nat.lt_trichotomy i j with hij|hij|hij
    · exact False.elim (hex ⟨start+i,start+j,by dsimp [start]; omega,by omega,hidx j hj',hz⟩)
    · exact hij
    · exact False.elim (hex ⟨start+j,start+i,by dsimp [start]; omega,by omega,hidx i hi',hz.symm⟩)
  have hsubset : xs⊆List.range B := by
    intro y hy
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hy
    rw [←he,List.mem_range]
    exact hcode i (by have := List.mem_range.mp hi; omega)
  have hh := List.Nodup.length_le_of_subset hnd hsubset
  simp [xs] at hh
  omega

#print axioms shared_factor_cone
#print axioms deep_history_repeat
end Signed429Digit
