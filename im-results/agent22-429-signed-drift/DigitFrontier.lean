import DigitComplexity

namespace Signed429Digit

set_option linter.constructorNameAsVariable false

/-- A digit endpoint has at most one safe predecessor, including its label. -/
theorem digit_predecessor_unique {d e : Digit} {u r w q v s : Nat}
    (hu : Interior u r) (hw : Interior w q)
    (h : Step d u r v s) (h' : Step e w q v s) :
    d=e ∧ u=w ∧ r=q := by
  obtain ⟨hu0,huc,_⟩ := hu
  obtain ⟨hw0,hwc,_⟩ := hw
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨h1',h2',h3',h4'⟩ := h'
  cases d <;> cases e <;> simp [mark,cost,offset,parity] at * <;> omega

/-- Full equal-depth histories cannot merge. -/
theorem digit_history_unique {u r v s : Nat → Nat} {d e : Nat → Digit} {N : Nat}
    (h : FinitePath u r d N) (h' : FinitePath v s e N)
    (he : u N=v N ∧ r N=s N) :
    (∀ i, i≤N → u i=v i ∧ r i=s i) ∧ (∀ i, i<N → d i=e i) := by
  have back (j : Nat) (hj : j≤N) : u (N-j)=v (N-j) ∧ r (N-j)=s (N-j) := by
    induction j with
    | zero => simpa using he
    | succ j ih =>
      have hk : N-(j+1)<N := by omega
      have hidx : N-(j+1)+1=N-j := by omega
      have hh := ih (by omega)
      have h1 := h.step (N-(j+1)) hk
      have h2 := h'.step (N-(j+1)) hk
      rw [hidx,hh.1,hh.2] at h1
      rw [hidx] at h2
      exact (digit_predecessor_unique (h.interior _ (by omega)) (h'.interior _ (by omega)) h1 h2).2
  have hs (i : Nat) (hi : i≤N) : u i=v i ∧ r i=s i := by
    have hh := back (N-i) (by omega)
    rwa [show N-(N-i)=i by omega] at hh
  refine ⟨hs,fun i hi => ?_⟩
  have hh := hs (i+1) (by omega)
  have h1 := h.step i hi
  rw [hh.1,hh.2] at h1
  exact (digit_predecessor_unique (h.interior _ (by omega)) (h'.interior _ (by omega)) h1 (h'.step i hi)).1

/-- Equal endpoint ranks and equal binary histories determine all typed
labels and all rank values. This is a backwards, rather than forwards, statement. -/
theorem equal_mark_terminal_rank {u r v s : Nat → Nat} {d e : Nat → Digit} {N : Nat}
    (h : FinitePath u r d N) (h' : FinitePath v s e N)
    (he : r N=s N) (hm : ∀ i, i<N → mark (d i)=mark (e i)) :
    (∀ i, i≤N → r i=s i) ∧ (∀ i, i<N → d i=e i) := by
  have back (j : Nat) (hj : j≤N) : r (N-j)=s (N-j) := by
    induction j with
    | zero => simpa using he
    | succ j ih =>
      let i := N-(j+1)
      have hi : i<N := by dsimp [i]; omega
      have hidx : i+1=N-j := by dsimp [i]; omega
      have hh := ih (by omega)
      have hs := h.step i hi
      have ht := h'.step i hi
      have hr1 := hs.rank
      have hr2 := ht.rank
      have hodd1 := (rank_bounds (d i)).2.2
      have hodd2 := (rank_bounds (e i)).2.2
      rw [hidx,hh] at hr1
      rw [hidx] at hr2
      have hd := digit_eq_of_mark_parity (hm i hi) (by omega : r i%2=s i%2) hs.typeParity ht.typeParity
      rw [hd] at hr1
      change r i=s i
      omega
  have hr (i : Nat) (hi : i≤N) : r i=s i := by
    have hh := back (N-i) (by omega)
    rwa [show N-(N-i)=i by omega] at hh
  refine ⟨hr,fun i hi => ?_⟩
  exact digit_eq_of_mark_parity (hm i hi) (by rw [hr i (by omega)]) (h.step i hi).typeParity (h'.step i hi).typeParity

/-- Each fixed binary suffix and terminal rank permits only a narrow interval
of possible terminal heights. -/
theorem endpoint_interval {u r v s : Nat → Nat} {d e : Nat → Digit} {N R : Nat}
    (h : FinitePath u r d N) (h' : FinitePath v s e N)
    (he : r N=R) (he' : s N=R)
    (hm : ∀ i, i<N → mark (d i)=mark (e i)) :
    v N-u N < R/(3*4^N)+1 := by
  obtain ⟨hr,hd⟩ := equal_mark_terminal_rank h h' (he.trans he'.symm) hm
  have hs (i : Nat) (hi : i≤N) : (4:Int)^i*((v i:Int)-(u i:Int))=(v 0:Int)-(u 0:Int) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := (h.step i (by omega)).height
      have h2 := (h'.step i (by omega)).height
      rw [←hd i (by omega),←hr i (by omega)] at h2
      have hstep : 4*((v (i+1):Int)-(u (i+1):Int))=(v i:Int)-(u i:Int) := by omega
      rw [Int.pow_succ,Int.mul_assoc,hstep,ih (by omega)]
  by_cases hle : u N≤v N
  · have hi := hs N (by omega)
    have hcast : ((v N-u N:Nat):Int)=(v N:Int)-(u N:Int) := Int.ofNat_sub hle
    rw [←hcast] at hi
    have h0 := (h'.interior 0 (by omega)).2.1
    have hrg := rank_growth h' 0 N (by omega)
    simp only [Nat.zero_add,he'] at hrg
    have hh : (3:Int)*((4:Int)^N*((v N-u N:Nat):Int))≤(R:Int) := by rw [hi]; omega
    have hn : 3*4^N*(v N-u N)≤R := by exact_mod_cast (show (3:Int)*4^N*((v N-u N:Nat):Int)≤R by rw [Int.mul_assoc]; exact hh)
    have hh' := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<3) (Nat.pow_pos (by decide : 0<4)))).mpr (by rwa [Nat.mul_comm] : (v N-u N)*(3*4^N)≤R)
    omega
  · have hzero : v N-u N=0 := by omega
    simp [hzero]

private def wordCode (d : Nat → Digit) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*wordCode d a n+mark (d (a+n))

private theorem wordCode_bound (d : Nat → Digit) (a n : Nat) : wordCode d a n<2^n := by
  induction n with
  | zero => simp [wordCode]
  | succ n ih =>
    simp only [wordCode,Nat.pow_succ]
    have h := mark_le_one (d (a+n))
    omega

private theorem wordCode_inj {d e : Nat → Digit} {a c n : Nat}
    (he : wordCode d a n=wordCode e c n) : ∀ i, i<n → mark (d (a+i))=mark (e (c+i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [wordCode] at he
    have hd := mark_le_one (d (a+n))
    have hd' := mark_le_one (e (c+n))
    have hw : wordCode d a n=wordCode e c n := by omega
    intro i hi
    by_cases hh : i=n
    · subst i; omega
    · exact ih hw i (by omega)

private theorem same_mod_near {x y A : Nat} (hm : x%A=y%A) (hxy : x≤y)
    (hd : y-x<A) : x=y := by
  have hd' : (y-x)%A=0 := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
  rw [Nat.mod_eq_of_lt hd] at hd'
  omega

/-- Uniform finite-family packing of digit histories ending in a rank interval.
No assumption about common start, reachability, or pairwise equal words. -/
theorem rank_interval_frontier {u r : Nat → Nat → Nat} {d : Nat → Nat → Digit}
    {N h m Q P : Nat} (hh : h≤N)
    (hp : ∀ i, i<m → FinitePath (u i) (r i) (d i) N)
    (hr : ∀ i, i<m → Q≤r i N ∧ r i N≤P)
    (hdis : ∀ i j, i<m → j<m → u i N=u j N → r i N=r j N → i=j) :
    m≤(P-Q+1)*(2^h*(P/(3*4^h)+1)) := by
  let A := P/(3*4^h)+1
  let B := 2^h*A
  let C := P-Q+1
  let lo := N-h
  let code := fun i => (r i N-Q)*B+wordCode (d i) lo h*A+u i N%A
  have hA : 0<A := Nat.succ_pos _
  have hB : 0<B := Nat.mul_pos (Nat.pow_pos (by decide)) hA
  have hcode (i : Nat) (hi : i<m) : code i<C*B := by
    have hm := wordCode_bound (d i) lo h
    have hrem := Nat.mod_lt (u i N) hA
    have hb : (wordCode (d i) lo h+1)*A≤B := Nat.mul_le_mul_right A (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hb
    have hc := hr i hi
    have hb' : (r i N-Q+1)*B≤C*B := Nat.mul_le_mul_right B (by dsimp [C]; omega)
    rw [Nat.add_mul,Nat.one_mul] at hb'
    dsimp [code]; omega
  have hinj (i j : Nat) (hi : i<m) (hj : j<m) (he : code i=code j) : i=j := by
    have hm1 := wordCode_bound (d i) lo h
    have hm2 := wordCode_bound (d j) lo h
    have hrem1 := Nat.mod_lt (u i N) hA
    have hrem2 := Nat.mod_lt (u j N) hA
    have hb1 : (wordCode (d i) lo h+1)*A≤B := Nat.mul_le_mul_right A (by omega)
    have hb2 : (wordCode (d j) lo h+1)*A≤B := Nat.mul_le_mul_right A (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hb1 hb2
    have hsmall1 : wordCode (d i) lo h*A+u i N%A<B := by omega
    have hsmall2 : wordCode (d j) lo h*A+u j N%A<B := by omega
    have hdiv := congrArg (fun z : Nat => z/B) he
    have hdiv1 : code i/B=r i N-Q := by
      dsimp only [code]
      rw [show (r i N-Q)*B+wordCode (d i) lo h*A+u i N%A =
          (wordCode (d i) lo h*A+u i N%A)+B*(r i N-Q) by ac_rfl,
          Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt hsmall1,Nat.zero_add]
    have hdiv2 : code j/B=r j N-Q := by
      dsimp only [code]
      rw [show (r j N-Q)*B+wordCode (d j) lo h*A+u j N%A =
          (wordCode (d j) lo h*A+u j N%A)+B*(r j N-Q) by ac_rfl,
          Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt hsmall2,Nat.zero_add]
    rw [hdiv1,hdiv2] at hdiv
    have hr1 := hr i hi
    have hr2 := hr j hj
    have hreq : r i N=r j N := by omega
    dsimp only [code] at he
    rw [hreq] at he
    have heq : wordCode (d i) lo h*A+u i N%A=wordCode (d j) lo h*A+u j N%A := by omega
    have hmod := congrArg (fun z : Nat => z%A) heq
    rw [Nat.add_comm (wordCode (d i) lo h*A),Nat.add_mul_mod_self_right,Nat.mod_mod,
      Nat.add_comm (wordCode (d j) lo h*A),Nat.add_mul_mod_self_right,Nat.mod_mod] at hmod
    have hmul : wordCode (d i) lo h*A=wordCode (d j) lo h*A := by omega
    have hword := wordCode_inj (Nat.mul_right_cancel hA hmul)
    have hlo : lo+h=N := by dsimp [lo]; omega
    have hf := shift_finite (hp i hi) lo h (by omega)
    have hf' := shift_finite (hp j hj) lo h (by omega)
    have him : ∀ k, k<h → mark (d i (lo+k))=mark (d j (lo+k)) := hword
    have hiR : r i (lo+h)=r i N := by rw [hlo]
    have hjR : r j (lo+h)=r i N := by rw [hlo,hreq]
    have hdiff := endpoint_interval hf hf' hiR hjR him
    have hdiff' := endpoint_interval hf' hf hjR hiR (fun k hk => (him k hk).symm)
    simp only [hlo] at hdiff hdiff'
    have hle : r i N/(3*4^h)≤P/(3*4^h) := Nat.div_le_div_right hr1.2
    have hheight : u i N=u j N := by
      by_cases hx : u i N≤u j N
      · exact same_mod_near hmod hx (by dsimp [A]; omega)
      · exact (same_mod_near hmod.symm (by omega) (by dsimp [A]; omega)).symm
    exact hdis i j hi hj hheight hreq
  let xs := (List.range m).map code
  have hn : xs.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj he
    have hi' : i<m := by simpa [xs] using hi
    have hj' : j<m := by simpa [xs] using hj
    have he' : code i=code j := by simpa [xs,List.getElem_map] using he
    exact hinj i j hi' hj' he'
  have hsub : xs ⊆ List.range (C*B) := by
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
    rw [←he,List.mem_range]
    exact hcode i (List.mem_range.mp hi)
  have hlen := List.Nodup.length_le_of_subset hn hsub
  simpa [xs,A,B,C] using hlen

/-- A fixed initial rank gives a width of order N*sqrt(R+N) for every
collection of distinct depth-N itineraries. -/
theorem rooted_frontier {u r : Nat → Nat → Nat} {d : Nat → Nat → Digit}
    {N h m R : Nat} (hh : h≤N)
    (hp : ∀ i, i<m → FinitePath (u i) (r i) (d i) N)
    (hr : ∀ i, i<m → r i 0=R)
    (hdis : ∀ i j, i<j → j<m → ∃ k, k<N ∧ d i k≠d j k) :
    m≤(4*N+1)*(2^h*((R+7*N)/(3*4^h)+1)) := by
  have hrange (i : Nat) (hi : i<m) : R+3*N≤r i N ∧ r i N≤R+7*N := by
    have h := rank_growth (hp i hi) 0 N (by omega)
    simpa [hr i hi] using h
  have hinj (i j : Nat) (hi : i<m) (hj : j<m) (hu : u i N=u j N) (hr' : r i N=r j N) : i=j := by
    have hd := (digit_history_unique (hp i hi) (hp j hj) ⟨hu,hr'⟩).2
    rcases Nat.lt_trichotomy i j with hij|hij|hij
    · obtain ⟨k,hk,he⟩ := hdis i j hij hj
      exact (he (hd k hk)).elim
    · exact hij
    · obtain ⟨k,hk,he⟩ := hdis j i hij hi
      exact (he (hd k hk).symm).elim
  have hbound := rank_interval_frontier hh hp hrange hinj
  rwa [show R+7*N-(R+3*N)+1=4*N+1 by omega] at hbound

#print axioms rank_interval_frontier
#print axioms rooted_frontier
#print axioms digit_predecessor_unique
#print axioms digit_history_unique
#print axioms endpoint_interval
end Signed429Digit
