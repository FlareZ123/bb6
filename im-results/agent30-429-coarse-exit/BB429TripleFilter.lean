import BB429DoubleResonance

namespace BB429.DoubleResonance

/-- Low-prefix-weight formulation of the exact quadratic numerator. -/
def lowSum (r : Nat) (n : Int) : List Bool → Int
  | [] => 0
  | b :: bs =>
    let n' := n + (if b then weight r else 0)
    (if b then secondCost r + 12*n' else 0) + 4*lowSum (r+1) n' bs

theorem lowSum_eq (r : Nat) (n : Int) (ds : List Bool) :
    lowSum r n ds = secondSum r ds + 12*(n+count r ds)*value ds := by
  induction ds generalizing r n with
  | nil => simp [lowSum, secondSum, count, value]
  | cons b bs ih =>
    cases b <;> simp [lowSum, secondSum, count, value, ih] <;> grind +ring

theorem value_snoc (ds : List Bool) (b : Bool) :
    value (ds ++ [b]) = value ds + 4^ds.length*(if b then 1 else 0) := by
  induction ds with
  | nil => simp [value]
  | cons a as ih => simp [value, ih, Int.pow_succ]; grind +ring

theorem count_snoc (r : Nat) (ds : List Bool) (b : Bool) :
    count r (ds ++ [b]) = count r ds + (if b then weight (r+ds.length) else 0) := by
  induction ds generalizing r with
  | nil => simp [count]
  | cons a as ih =>
    simp [count, ih]
    rw [show r+1+as.length=r+(as.length+1) by omega]
    omega

theorem lowSum_snoc (r : Nat) (n : Int) (ds : List Bool) (b : Bool) :
    lowSum r n (ds ++ [b]) = lowSum r n ds +
      4^ds.length*(if b then secondCost (r+ds.length) + 12*(n+count r (ds ++ [b])) else 0) := by
  induction ds generalizing r n with
  | nil => cases b <;> simp [lowSum, count]
  | cons a as ih =>
    cases a <;> cases b <;> simp [lowSum, count, ih, Int.pow_succ] <;>
      (try rw [show r+1+as.length=r+(as.length+1) by omega]) <;> grind +ring

def ell (c N Q M : Int) : Int := -9*c*c+6*Q+c*(23-4*N+4*M)
def numerator (c E B P : Int) : Int := (3*B+1)*(81*B+E)-75*c-c*P

def bracket (c E B n : Int) (r : Nat) : Int :=
  486*B+81+3*E-c*(secondCost r+12*(n+weight r))

/-- One added digit, with the total count held fixed, changes the numerator by
    an explicitly known linear term plus a quadratic term. -/
theorem numerator_extension (c E B P n : Int) (r : Nat) :
    numerator c E (B+4^r) (P+4^r*(secondCost r+12*(n+weight r))) =
      numerator c E B P + 4^r*bracket c E B n r + 243*4^r*4^r := by
  simp [numerator,bracket]
  grind +ring

/-- The bracket has even parity for every position. Its half is odd at even
    positions and even at odd positions (when the first count is odd). -/
theorem bracket_mod_four (c N Q M B n : Int) (r : Nat)
    (hc : c%4=1) (hB : B%4=1) (hQ : Q%4=N%4) :
    bracket c (ell c N Q M) B n r % 4 = (2*(N-(r:Int)))%4 := by
  unfold bracket ell secondCost
  let A := c/4
  let J := B/4
  let H := (Q-N)/4
  have hc' : c=4*A+1 := by dsimp [A]; omega
  have hB' : B=4*J+1 := by dsimp [J]; omega
  have hQ' : Q=N+4*H := by dsimp [H]; omega
  rw [hc',hB',hQ']
  split <;> (first | omega | skip)
  all_goals
    have h : (4*A+1)*(4*A+1)%4=1 := by
      have he : (4*A+1)*(4*A+1)=4*(4*A*A+2*A)+1 := by grind +ring
      omega
    first | omega | skip
  all_goals
    simp only [Int.mul_add,Int.add_mul] at *
    grind +ring

theorem firstSum_mod_four (ds : List Bool) : firstSum 0 ds % 4 = 0 := by
  cases ds with
  | nil => simp [firstSum]
  | cons a as => cases a <;> simp [firstSum, firstCost] <;> omega

theorem firstQ_mod_three (r : Nat) (ds : List Bool) :
    (count r ds + firstSum r ds)%3=0 := by
  induction ds generalizing r with
  | nil => simp [count,firstSum]
  | cons a as ih =>
    have h := ih (r+1)
    cases a <;> simp [count,firstSum,firstCost,weight] <;> (try split) <;> (try split) <;> omega

theorem prefix_head_mod_four (ds : List Bool) : value (true::ds)%4=1 := by
  simp [value]

theorem numerator_extension_dvd (c N Q M B P n : Int) (r : Nat)
    (hc : c%4=1) (hB : B%4=1) (hQ : Q%4=N%4) :
    8*4^r ∣ numerator c (ell c N Q M) (B+4^(r+1))
      (P+4^(r+1)*(secondCost (r+1)+12*(n+weight (r+1)))) - numerator c (ell c N Q M) B P := by
  have hb := bracket_mod_four c N Q M B n (r+1) hc hB hQ
  have he : bracket c (ell c N Q M) B n (r+1)%2=0 := by omega
  rw [numerator_extension,Int.pow_succ]
  refine ⟨bracket c (ell c N Q M) B n (r+1)/2+486*4^r,?_⟩
  have hh : bracket c (ell c N Q M) B n (r+1)=2*(bracket c (ell c N Q M) B n (r+1)/2) := by omega
  grind +ring

def numList (c N Q M : Int) (ds : List Bool) : Int :=
  numerator c (ell c N Q M) (value ds) (lowSum 0 0 ds)

/-- Once a nonempty low prefix with first bit one is fixed, every appended
    digit changes F by a multiple of 8 * 4^(prefix length - 1). -/
theorem numList_snoc (c N Q M : Int) (ds : List Bool) (b : Bool)
    (hc : c%4=1) (hB : value ds%4=1) (hQ : Q%4=N%4) (hlen : 1≤ds.length) :
    8*4^(ds.length-1) ∣ numList c N Q M (ds++[b])-numList c N Q M ds := by
  unfold numList
  rw [value_snoc, lowSum_snoc]
  cases b
  · simp
  · simp only [ite_true, Int.mul_one, Nat.zero_add, Int.zero_add]
    rw [count_snoc]
    simp only [ite_true, Nat.zero_add]
    have h := numerator_extension_dvd c N Q M (value ds) (lowSum 0 0 ds) (count 0 ds) (ds.length-1) hc hB hQ
    rw [show ds.length-1+1=ds.length by omega] at h
    exact h

/-- The entire arbitrary suffix is invisible to the low forced digits. -/
theorem numList_append (c N Q M : Int) (ds ts : List Bool)
    (hc : c%4=1) (hB : value ds%4=1) (hQ : Q%4=N%4) (hlen : 1≤ds.length) :
    8*4^(ds.length-1) ∣ numList c N Q M (ds++ts)-numList c N Q M ds := by
  induction ts generalizing ds with
  | nil => simp
  | cons b ts ih =>
    have hfirst : ∃ tail, ds=true::tail := by
      cases ds with
      | nil => simp at hlen
      | cons a as =>
        cases a
        · simp [value] at hB
        · exact ⟨as,rfl⟩
    obtain ⟨tail,ht⟩ := hfirst
    have hB' : value (ds++[b])%4=1 := by rw [ht]; simp [prefix_head_mod_four]
    have hl' : 1≤(ds++[b]).length := by simp
    have hn := numList_snoc c N Q M ds b hc hB hQ hlen
    have ht := ih (ds++[b]) hB' hl'
    have hpow : 8*(4:Int)^(ds.length-1) ∣ 8*4^((ds++[b]).length-1) := by
      refine ⟨4,?_⟩
      rw [Int.mul_assoc,←Int.pow_succ]
      congr 2
      simp; omega
    have ht' := Int.dvd_trans hpow ht
    have ha := Int.dvd_add ht' hn
    obtain ⟨q,hq⟩ := ha
    rw [show (ds++[b])++ts=ds++(b::ts) by simp] at hq
    exact ⟨q,by omega⟩

/-- Every finite base-four 0/1 word is smaller than its place-value range. -/
theorem value_range (ds : List Bool) : 0≤value ds ∧ value ds<4^ds.length := by
  induction ds with
  | nil => simp [value]
  | cons b bs ih => cases b <;> simp [value,Int.pow_succ] <;> omega

theorem value_append (ds ts : List Bool) : value (ds++ts)=value ds+4^ds.length*value ts := by
  induction ds with
  | nil => simp [value]
  | cons b bs ih => simp [value,ih,Int.pow_succ]; grind +ring

theorem value_take_mod (ds : List Bool) (k : Nat) : value ds % 4^k=value (ds.take k) := by
  have h := value_append (ds.take k) (ds.drop k)
  rw [List.take_append_drop] at h
  by_cases hk : k≤ds.length
  · have hl : (ds.take k).length=k := by simp [List.length_take,Nat.min_eq_left hk]
    rw [hl] at h
    rw [h,Int.add_emod,Int.mul_emod_right,Int.add_zero,Int.emod_emod]
    have h := value_range (ds.take k)
    rw [hl] at h
    exact Int.emod_eq_of_lt h.1 h.2
  · have hlt : ds.length<k := by omega
    rw [List.take_of_length_le (by omega)]
    have h := value_range ds
    have hpow : (4:Int)^ds.length≤4^k := by
      rw [show k=ds.length+(k-ds.length) by omega,Int.pow_add]
      have ha : (0:Int)≤4^ds.length := Int.pow_nonneg (by decide)
      have hb : (1:Int)≤4^(k-ds.length) := Int.pow_pos (by decide)
      have hc := Int.mul_le_mul_of_nonneg_left hb ha
      simpa using hc
    exact Int.emod_eq_of_lt h.1 (by omega)

/-- Sound prefix rejection: every actual third resonance must pass the
    low-digit test at every nonempty prefix of its second word. -/
theorem prefix_necessary (c N Q M inv : Int) (ds ts D : List Bool)
    (hc : c%4=1) (hB : value ds%4=1) (hQ : Q%4=N%4) (hlen : 1≤ds.length)
    (hinv : (27*c*inv)%4^(ds.length-1)=1%4^(ds.length-1))
    (hfull : numList c N Q M (ds++ts)=216*c*value D) :
    ((numList c N Q M ds / 8)*inv)%4^(ds.length-1)=value (D.take (ds.length-1)) := by
  obtain ⟨t,ht⟩ := numList_append c N Q M ds ts hc hB hQ hlen
  rw [hfull] at ht
  let R : Int := 4^(ds.length-1)
  have he : numList c N Q M ds=8*(27*c*value D-R*t) := by dsimp [R]; grind +ring
  rw [Int.ediv_eq_of_eq_mul_right (by decide : (8:Int)≠0) he]
  have hmod : (27*c*value D-R*t)*inv=27*c*inv*value D-R*(t*inv) := by grind +ring
  rw [hmod]
  have hrem : (27*c*inv*value D-R*(t*inv))%R=(27*c*inv*value D)%R := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    have he : 27*c*inv*value D-R*(t*inv)-27*c*inv*value D=R*(-(t*inv)) := by grind +ring
    rw [he,Int.mul_emod_right]
  change (27*c*inv*value D-R*(t*inv))%R=_
  rw [hrem,Int.mul_emod,show (27*c*inv)%R=1%R from hinv,←Int.mul_emod,Int.one_mul]
  exact value_take_mod D (ds.length-1)

/-- Rejection of any low prefix rules out the entire next Cantor resonance. -/
theorem no_third_of_prefix (c N Q M inv delta : Int) (ds ts : List Bool)
    (hc : c%4=1) (hB : value ds%4=1) (hQ : Q%4=N%4) (hlen : 1≤ds.length)
    (hinv : (27*c*inv)%4^(ds.length-1)=1%4^(ds.length-1))
    (hdelta : c*(delta-72)=numList c N Q M (ds++ts))
    (hbad : ∀ D : List Bool, ((numList c N Q M ds/8)*inv)%4^(ds.length-1)≠value D) :
    ∀ D : List Bool, delta≠72+216*value D := by
  intro D he
  have hfull : numList c N Q M (ds++ts)=216*c*value D := by rw [←hdelta,he]; grind +ring
  exact hbad (D.take (ds.length-1)) (prefix_necessary c N Q M inv ds ts D hc hB hQ hlen hinv hfull)

#print axioms lowSum_eq
#print axioms numerator_extension
#print axioms bracket_mod_four
#print axioms firstQ_mod_three
#print axioms numList_append
#print axioms prefix_necessary
#print axioms no_third_of_prefix

end BB429.DoubleResonance
