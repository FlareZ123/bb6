import EvenParentFatalResidue

namespace Agent7EvenParentFatal

private theorem fivefold_step (k : Nat) (hk : 32≤k) :
    (k+3)^5 ≤ 2*(k+2)^5 := by
  have hlin : 34*(k+3) ≤ 35*(k+2) := by omega
  have hp := Nat.pow_le_pow_left hlin 5
  rw [Nat.mul_pow, Nat.mul_pow] at hp
  rw [show (34:Nat)^5=45435424 by decide,
      show (35:Nat)^5=52521875 by decide] at hp
  omega

private theorem poly_gap_aux (n : Nat) : 16*(n+34)^5 < 2^(n+32) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 16*(n+1+34)^5 < 2^(n+1+32)
    have hs := fivefold_step (n+32) (by omega)
    rw [show n+32+3=n+35 by omega, show n+32+2=n+34 by omega] at hs
    rw [show n+1+34=n+35 by omega, show n+1+32=n+32+1 by omega,
      show (2:Nat)^(n+32+1)=2^(n+32)*2 by exact Nat.pow_succ 2 (n+32)]
    omega

theorem poly_gap (k : Nat) (hk : 32≤k) : 16*(k+2)^5 < 2^k := by
  have h := poly_gap_aux (k-32)
  rw [show k-32+34=k+2 by omega, show k-32+32=k by omega] at h
  exact h

private theorem three_pow_bound (t : Nat) :
    3^(t+1) ≤ 3*(2^t*2^t) := by
  have h := Nat.pow_le_pow_left (by decide : 3≤2*2) t
  rw [Nat.mul_pow] at h
  rw [Nat.pow_succ, Nat.mul_comm (3^t) 3]
  exact Nat.mul_le_mul_left 3 h

/-- The exact short even-parent deficit forces a small additive part in the
child of the following odd reset. The dyadic precision and outgoing odd
valuation are bounded uniformly for every admissible m and t. -/
theorem even_parent_exact_decomposition_with_budget (K delta m D P t d : Nat)
    (hK : 32≤K) (hdeltaLo : K+3≤delta) (hdeltaHi : delta≤2*K+4)
    (hD : 2^(K+2)+delta=2^m*D) (hDodd : D%2=1)
    (hP : 2*P+D=2^(K+4)+2*K+5)
    (hPt : P=2^t*d) :
    ∃ a b C f e : Nat, a≤K+1 ∧ 0<b ∧ 3∣b ∧ b≤3*(K+2)^2 ∧
      16*(K+2)^3<2^a ∧ 2^t≤K+2 ∧
      2^K≤(K+2)^2*2^a ∧ 3^(t+1)*d=2^a*C+b ∧
      a=K+1-m-t ∧ C=3^(t+1)*(2^(m+2)-1) ∧ b=3^(t+1)*f ∧
      delta=2^m*e ∧ 2^(t+1)*f+e=2*K+5 ∧ e%2=1 ∧ 0<f := by
  have hgap := poly_gap K hK
  have hp1 : K+2≤(K+2)^5 := by
    have h := (Nat.pow_le_pow_iff_right (by omega : 1<K+2)).2
      (by decide : 1≤5)
    simpa only [Nat.pow_one] using h
  have hp2 : (K+2)^2≤(K+2)^5 :=
    (Nat.pow_le_pow_iff_right (by omega : 1<K+2)).2 (by decide)
  have hpowK : 2^(K+1)=2*2^K := by rw [Nat.pow_succ]; omega
  have hpowge : 2^K≤2^(K+2) :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).2 (by omega)
  have hdeltaSmall : delta<2^(K+2) := by omega
  have hDpos : 0<D := by omega
  have hmProd := Nat.mul_le_mul_left (2^m) (show 1≤D by omega)
  simp only [Nat.mul_one] at hmProd
  have hpowK3 : 2^(K+3)=2*2^(K+2) := by
    rw [show K+3=K+2+1 by omega, Nat.pow_succ]
    omega
  have hmLt : 2^m<2^(K+3) := by omega
  have hmLe : m≤K+2 := by
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 hmLt
    omega
  have hdivDelta : 2^m∣delta :=
    (Nat.dvd_add_iff_right (Nat.pow_dvd_pow 2 hmLe)).2 ⟨D,hD⟩
  have hmDelta := Nat.le_of_dvd (by omega : 0<delta) hdivDelta
  have hmUpper : 2^m≤2*(K+2) := by omega
  have hmStrict : m<K+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1
    omega
  obtain ⟨e,he⟩ := hdivDelta
  let u := K+1-m
  have hmu : m+u=K+1 := by dsimp [u]; omega
  have hpowD : 2^(K+2)=2^m*(2*2^u) := by
    rw [show K+2=m+u+1 by omega, Nat.pow_succ, Nat.pow_add]
    ac_rfl
  have hfac : 2^m*D=2^m*(2*2^u+e) := by
    rw [Nat.mul_add, ←hpowD, ←he, hD]
  have hDeq : D=2*2^u+e :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hfac
  have heOdd : e%2=1 := by omega
  have hpM : 0<2^m := Nat.pow_pos (by decide)
  have heMul := Nat.mul_le_mul_right e (show 1≤2^m by omega)
  simp only [Nat.one_mul] at heMul
  have heUpper : e≤2*K+3 := by omega
  let c := (2*K+5-e)/2
  have hcEq : 2*c+e=2*K+5 := by dsimp [c]; omega
  have hcPos : 0<c := by omega
  have hcUpper : c≤K+2 := by omega
  have hpowP4 : 2^(K+4)=2*2^(K+3) := by
    rw [show K+4=K+3+1 by omega, Nat.pow_succ]
    omega
  have hPsum : P+2^u=2^(K+3)+c := by omega
  have hpowP : 2^(K+3)=2^u*2^(m+2) := by
    rw [show K+3=u+(m+2) by omega, Nat.pow_add]
  let A := 2^(m+2)-1
  have hA : A+1=2^(m+2) := by
    have hpos : 0<2^(m+2) := Nat.pow_pos (by decide)
    dsimp [A]
    omega
  have hmulA : 2^u*A+2^u=2^(K+3) := by
    calc
      2^u*A+2^u = 2^u*(A+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = 2^(K+3) := by rw [hA, ←hpowP]
  have hPform : P=2^u*A+c := by omega
  have hpowKU : 2^(K+1)=2^m*2^u := by
    rw [←hmu, Nat.pow_add]
  have h2u : K+2<2^u := by
    by_cases hle : 2^u≤K+2
    · have hmul := Nat.mul_le_mul hmUpper hle
      have hEq : (2*(K+2))*(K+2)=2*(K+2)^2 := by
        rw [Nat.pow_succ,Nat.pow_one]
        ac_rfl
      rw [←hpowKU,hEq] at hmul
      omega
    · omega
  have htLt : t<u := by
    by_cases hut : u≤t
    · obtain ⟨z,hz⟩ := Nat.pow_dvd_pow 2 hut
      have hdivP : 2^u∣P := ⟨z*d,by rw [hPt,hz,Nat.mul_assoc]⟩
      rw [hPform] at hdivP
      have hdc := (Nat.dvd_add_iff_right
        (show 2^u∣2^u*A from ⟨A,rfl⟩)).2 hdivP
      have h := Nat.le_of_dvd hcPos hdc
      omega
    · omega
  let a := u-t
  have hta : t+a=u := by dsimp [a]; omega
  have hpowU : 2^u=2^t*2^a := by rw [←hta,Nat.pow_add]
  have htP : 2^t∣P := ⟨d,hPt⟩
  rw [hPform,hpowU, Nat.mul_assoc] at htP
  have htDivC := (Nat.dvd_add_iff_right
      (show 2^t∣2^t*(2^a*A) from ⟨2^a*A,rfl⟩)).2 htP
  have h2tUpper : 2^t≤K+2 := by
    have h := Nat.le_of_dvd hcPos htDivC
    omega
  obtain ⟨f,hf⟩ := htDivC
  have hfPos : 0<f := by
    by_cases hz : f=0
    · simp [hz] at hf
      omega
    · omega
  have hdMul : 2^t*d=2^t*(2^a*A+f) := by
    rw [Nat.mul_add, ←Nat.mul_assoc, ←hpowU, ←hf, ←hPform, hPt]
  have hdEq : d=2^a*A+f :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hdMul
  let b := 3^(t+1)*f
  let C := 3^(t+1)*A
  have hbPos : 0<b := Nat.mul_pos (Nat.pow_pos (by decide)) hfPos
  have hb3 : 3∣b := by
    refine ⟨3^t*f,?_⟩
    dsimp [b]
    rw [Nat.pow_succ]
    ac_rfl
  have hbBound : b≤3*(K+2)^2 := by
    calc
      b = 3^(t+1)*f := rfl
      _ ≤ (3*(2^t*2^t))*f :=
        Nat.mul_le_mul_right f (three_pow_bound t)
      _ = 3*(2^t*c) := by rw [hf]; ac_rfl
      _ ≤ 3*((K+2)*(K+2)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul h2tUpper hcUpper)
      _ = 3*(K+2)^2 := by rw [Nat.pow_succ,Nat.pow_one]
  have hpowAll : 2^(K+1)=(2^m*2^t)*2^a := by
    rw [hpowKU,hpowU,Nat.mul_assoc]
  have hQbig : 16*(K+2)^3<2^a := by
    by_cases hle : 2^a≤16*(K+2)^3
    · have hmul := Nat.mul_le_mul (Nat.mul_le_mul hmUpper h2tUpper) hle
      have heq : ((2*(K+2))*(K+2))*(16*(K+2)^3)=32*(K+2)^5 := by
        rw [show (K+2)^5=(K+2)^2*(K+2)^3 by
          rw [←Nat.pow_add]]
        rw [show (K+2)^2=(K+2)*(K+2) by rw [Nat.pow_succ,Nat.pow_one]]
        rw [show (32:Nat)=2*16 by decide]
        ac_rfl
      rw [←hpowAll,heq,hpowK] at hmul
      omega
    · omega
  have hQlower : 2^K≤(K+2)^2*2^a := by
    have hmul := Nat.mul_le_mul_right (2^a) (Nat.mul_le_mul hmUpper h2tUpper)
    have heq : ((2*(K+2))*(K+2))*2^a=2*((K+2)^2*2^a) := by
      rw [show (K+2)^2=(K+2)*(K+2) by rw [Nat.pow_succ,Nat.pow_one]]
      ac_rfl
    rw [←hpowAll,heq,hpowK] at hmul
    omega
  have hxEq : 3^(t+1)*d=2^a*C+b := by
    dsimp [b,C]
    rw [hdEq,Nat.mul_add]
    congr 1
    ac_rfl
  have hc2 : 2^(t+1)*f+e=2*K+5 := by
    rw [hf] at hcEq
    rw [Nat.pow_succ]
    calc
      (2^t*2)*f+e=2*(2^t*f)+e := by ac_rfl
      _ = _ := hcEq
  exact ⟨a,b,C,f,e,by dsimp [a,u]; omega,hbPos,hb3,hbBound,hQbig,h2tUpper,hQlower,hxEq,
    rfl,rfl,rfl,he,hc2,heOdd,hfPos⟩


/-- Compatibility projection for the previously accepted budget interface. -/
theorem even_parent_decomposition_with_budget (K delta m D P t d : Nat)
    (hK : 32≤K) (hdeltaLo : K+3≤delta) (hdeltaHi : delta≤2*K+4)
    (hD : 2^(K+2)+delta=2^m*D) (hDodd : D%2=1)
    (hP : 2*P+D=2^(K+4)+2*K+5)
    (hPt : P=2^t*d) :
    ∃ a b C : Nat, a≤K+1 ∧ 0<b ∧ 3∣b ∧ b≤3*(K+2)^2 ∧
      16*(K+2)^3<2^a ∧ 2^t≤K+2 ∧
      2^K≤(K+2)^2*2^a ∧ 3^(t+1)*d=2^a*C+b := by
  obtain ⟨a,b,C,f,e,ha,hb,hb3,hbU,hQ,ht,hQlower,hx,_,_,_,_,_,_,_⟩ :=
    even_parent_exact_decomposition_with_budget K delta m D P t d hK hdeltaLo hdeltaHi
      hD hDodd hP hPt
  exact ⟨a,b,C,ha,hb,hb3,hbU,hQ,ht,hQlower,hx⟩

/-- Preserve the original decomposition interface for existing consumers. -/
theorem even_parent_decomposition (K delta m D P t d : Nat)
    (hK : 32≤K) (hdeltaLo : K+3≤delta) (hdeltaHi : delta≤2*K+4)
    (hD : 2^(K+2)+delta=2^m*D) (hDodd : D%2=1)
    (hP : 2*P+D=2^(K+4)+2*K+5)
    (hPt : P=2^t*d) :
    ∃ a b C : Nat, a≤K+1 ∧ 0<b ∧ 3∣b ∧ b≤3*(K+2)^2 ∧
      16*(K+2)^3<2^a ∧ 2^t≤K+2 ∧
      3^(t+1)*d=2^a*C+b := by
  obtain ⟨a,b,C,ha,hb,hb3,hbU,hQ,ht,_,hx⟩ :=
    even_parent_decomposition_with_budget K delta m D P t d hK hdeltaLo hdeltaHi
      hD hDodd hP hPt
  exact ⟨a,b,C,ha,hb,hb3,hbU,hQ,ht,hx⟩

private theorem linear_square (K : Nat) (hK : 1≤K) :
    4*K+5≤(K+2)^2 := by
  have hmul := Nat.mul_le_mul hK hK
  have heq : (K+2)^2=K*K+4*K+4 := by
    rw [Nat.pow_succ,Nat.pow_one,Nat.add_mul,Nat.mul_add]
    omega
  omega

private theorem child_index_le (K t d P L : Nat) (hK : 32≤K)
    (hP : P=2^t*d) (hPupper : P≤8*2^K)
    (ht : 2^t≤K+2)
    (hG : 2^(L+3)≤3^(t+1)*d+2*L+3) : L≤2*K := by
  have hgap := poly_gap K hK
  have hp1 : K+2≤(K+2)^5 := by
    have h := (Nat.pow_le_pow_iff_right (by omega : 1<K+2)).2
      (by decide : 1≤5)
    simpa only [Nat.pow_one] using h
  have h6 : 6*(K+2)≤2^K := by omega
  have hpowL : 2^(L+3)=8*2^L := by rw [Nat.pow_add]; omega
  have hLt := Nat.lt_two_pow_self (n:=L)
  have hxLow : 4*2^L≤3^(t+1)*d := by omega
  have hxHigh : 3^(t+1)*d≤24*2^K*(K+2) := by
    calc
      3^(t+1)*d ≤ (3*(2^t*2^t))*d :=
        Nat.mul_le_mul_right d (three_pow_bound t)
      _ = 3*(2^t*P) := by rw [hP]; ac_rfl
      _ ≤ 3*((K+2)*(8*2^K)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul ht hPupper)
      _ = 24*2^K*(K+2) := by rw [show (24:Nat)=3*8 by decide]; ac_rfl
  have hpow2K : 2^(2*K)=2^K*2^K := by
    rw [show 2*K=K+K by omega,Nat.pow_add]
  have hmul := Nat.mul_le_mul_right (2^K) h6
  have heq : 24*2^K*(K+2)=4*((6*(K+2))*2^K) := by
    rw [show (24:Nat)=4*6 by decide]
    ac_rfl
  rw [heq] at hxHigh
  have hmul4 := Nat.mul_le_mul_left 4 hmul
  have hle : 4*2^L≤4*2^(2*K) := by rw [hpow2K]; omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).1
    (Nat.le_of_mul_le_mul_left hle (by decide))

/-- Complete direct fatal equation exclusion from the even-parent deficit. -/
theorem even_parent_no_direct (K delta m D P t d n : Nat)
    (hK : 32≤K) (hdeltaLo : K+3≤delta) (hdeltaHi : delta≤2*K+4)
    (hD : 2^(K+2)+delta=2^m*D) (hDodd : D%2=1)
    (hP : 2*P+D=2^(K+4)+2*K+5)
    (hPt : P=2^t*d) (hPupper : P≤8*2^K)
    (hn : K+1≤n)
    (hf : 3^(t+1)*d+2*n+3=2^(n+3)) : False := by
  obtain ⟨a,b,C,ha,hb,hb3,hbBound,hQ,ht,hx⟩ :=
    even_parent_decomposition K delta m D P t d hK hdeltaLo hdeltaHi
      hD hDodd hP hPt
  have hnUpper := child_index_le K t d P n hK hPt hPupper ht (by omega)
  have hsq := linear_square K (by omega)
  have hpow : (K+2)^2≤(K+2)^3 :=
    (Nat.pow_le_pow_iff_right (by omega : 1<K+2)).2 (by decide)
  have hsmall : b+2*n+3<2^a := by omega
  exact no_direct a n b C (3^(t+1)*d) hb hsmall (by omega) hx hf

/-- Complete final-even fatal equation exclusion for every outgoing t and
every final even depth w. The first-failure bound is stated additively to
avoid truncated natural subtraction. -/
theorem even_parent_no_even_tail (K delta m D P t d L w : Nat)
    (hK : 32≤K) (hdeltaLo : K+3≤delta) (hdeltaHi : delta≤2*K+4)
    (hD : 2^(K+2)+delta=2^m*D) (hDodd : D%2=1)
    (hP : 2*P+D=2^(K+4)+2*K+5)
    (hPt : P=2^t*d) (hPupper : P≤8*2^K)
    (hL : K+1≤L)
    (hG : 2^(L+3)≤3^(t+1)*d+2*L+3)
    (hf : 3^(t+1)*d+2^w*(2*L+5)=2^(L+4)+(2*L+5)) : False := by
  obtain ⟨a,b,C,ha,hb,hb3,hbBound,hQ,ht,hx⟩ :=
    even_parent_decomposition K delta m D P t d hK hdeltaLo hdeltaHi
      hD hDodd hP hPt
  have hLUpper := child_index_le K t d P L hK hPt hPupper ht hG
  have hsq := linear_square K (by omega)
  have h1 : b+(2*L+5)≤4*(K+2)^2 := by omega
  have h2 : 2*L+6≤4*(K+2) := by omega
  have hmul := Nat.mul_le_mul h1 h2
  have heq : (4*(K+2)^2)*(4*(K+2))=16*(K+2)^3 := by
    rw [show (K+2)^3=(K+2)^2*(K+2) by rw [Nat.pow_succ]]
    rw [show (16:Nat)=4*4 by decide]
    ac_rfl
  rw [heq] at hmul
  have hsmall : (b+(2*L+5))*(2*L+6)<2^a := by omega
  have hx3 : 3∣3^(t+1)*d := by
    refine ⟨3^t*d,?_⟩
    rw [Nat.pow_succ]
    ac_rfl
  exact no_even_tail a w b C (3^(t+1)*d) L hb hb3 hx3 hsmall
    (by omega) hx hf

#print axioms even_parent_exact_decomposition_with_budget
#print axioms even_parent_decomposition_with_budget
#print axioms even_parent_decomposition
#print axioms even_parent_no_direct
#print axioms even_parent_no_even_tail
end Agent7EvenParentFatal
