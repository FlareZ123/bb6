import CancellationMidBand

open CancellationNat
open CancellationGap
open CancellationMidBand

namespace BB6.Agent46.OffsetOneSecondParent

/-- A geometric-sum splitting identity, with the tail beginning at exponent a. -/
theorem geomSum_add (t a b : Nat) :
    geomSum t (a + b) = geomSum t a + t^a * geomSum t b := by
  induction b with
  | zero => simp [geomSum]
  | succ b ih =>
      simp only [Nat.add_succ, geomSum, ih, Nat.pow_add]
      ring

/-- The first L+1 terms of a geometric sum are less than twice its last power. -/
theorem geomSum_lt_two_mul_pow (t L : Nat) (ht : 2 ≤ t) :
    geomSum t (L + 1) < 2 * t^L := by
  induction L with
  | zero => simp [geomSum]
  | succ L ih =>
      have hpow : 2 * t^L ≤ t^(L + 1) := by
        rw [Nat.pow_succ]
        calc
          2*t^L = t^L*2 := by ring
          _ ≤ t^L*t := Nat.mul_le_mul_left (t^L) ht
      have hrec : geomSum t (L + 2) = geomSum t (L + 1) + t^(L + 1) := by
        simp [geomSum, Nat.add_assoc]
      rw [hrec]
      have hlt := Nat.add_lt_add_right ih (t^(L + 1))
      have hbound : 2 * t^L + t^(L + 1) ≤ 2 * t^(L + 1) := by
        nlinarith
      exact lt_of_lt_of_le hlt hbound

/-- Choose a power-of-two cut whose low binary block is long enough, while losing
at most d bits from the available exponent. -/
theorem choose_cut (m0 T d : Nat) (hT : d + 1 ≤ T) (hTm0 : T ≤ m0) :
    ∃ L c m, m = L * T + c ∧ d + 1 ≤ c ∧ c ≤ T ∧
      m0 - d ≤ m ∧ m ≤ m0 := by
  let c0 := (m0 - 1) % T + 1
  let L0 := (m0 - 1) / T
  have hdecomp' : (m0 - 1) % T + T * ((m0 - 1) / T) = m0 - 1 :=
    Nat.mod_add_div (m0 - 1) T
  have hdecomp : m0 = L0 * T + c0 := by
    dsimp [L0, c0]
    have h := hdecomp'
    rw [Nat.mul_comm T ((m0 - 1) / T)] at h
    omega
  have hc0lo : 1 ≤ c0 := by
    dsimp [c0]
    omega
  have hc0hi : c0 ≤ T := by
    dsimp [c0]
    have hmod := Nat.mod_lt (m0 - 1) (by omega : T ≠ 0)
    omega
  by_cases hcase : d + 1 ≤ c0
  · exact ⟨L0, c0, m0, hdecomp, hcase, hc0hi, by omega, le_rfl⟩
  · have hc0d : c0 ≤ d := by omega
    have hL0 : 1 ≤ L0 := by
      by_contra hnot
      have hzero : L0 = 0 := by omega
      rw [hzero] at hdecomp
      omega
    have hnew : m0 - c0 = (L0 - 1) * T + T := by
      calc
        m0 - c0 = L0 * T := by rw [hdecomp]; omega
        _ = (L0 - 1 + 1) * T := by rw [Nat.sub_add_cancel hL0]
        _ = (L0 - 1) * T + T := by rw [Nat.add_mul, Nat.one_mul]
    refine ⟨L0 - 1, T, m0 - c0, hnew, hT, le_rfl, ?_, ?_⟩
    · omega
    · omega

/-- The exponential lower bound needed to control the quotient modulo 3^(2r-1). -/
theorem pow_three_growth (r : Nat) (hr : 1 ≤ r) :
    2^(3*r-2) ≤ 3^(2*r-1) := by
  have hpow89 : ∀ k : Nat, 8^k ≤ 9^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_le_mul ih (by decide)
  have h2eq : 2^(3*r-3) = 8^(r-1) := by
    rw [show 3*r-3 = 3*(r-1) by omega, Nat.pow_mul]
    norm_num
  have h3eq : 3^(2*r-1) = 3 * 9^(r-1) := by
    rw [show 2*r-1 = 2*(r-1)+1 by omega, Nat.pow_succ, Nat.pow_mul]
    norm_num
  rw [show 3*r-2 = (3*r-3)+1 by omega, Nat.pow_succ, h2eq, h3eq]
  have hmul : 8^(r-1) * 2 ≤ 9^(r-1) * 3 :=
    Nat.mul_le_mul (hpow89 (r-1)) (by decide)
  nlinarith

/-- The target in the cancellation family has no parent at the adjacent
valuation w+1. This is the all-parameter arithmetic core of the offset-one
second-parent exclusion. -/
theorem no_offset_one_divisor
    (r s y : Nat)
    (hr : 50 ≤ r)
    (hlo : valuationA r ≤ (2*r-1)*s)
    (hhi : (r-1)*s + cancellation_threshold r + 3 ≤ valuationA r)
    (hy : 55*y = 8*(2^(valuationA r))*P (2^(valuationA r)) r + 25) :
    ¬ (2^(valuationA r+s+1)+3) ∣ y+1 := by
  let a := valuationA r
  let d := cancellation_threshold r
  let T := s + 1
  let m0 := a + T
  let A := 2^a
  let u := 2^T
  let n := 3^(2*r-1)
  let D := 2^m0 + 3
  let M := fun m : Nat => 2^m
  let S := geomSum u (2*r)
  let Z := 3*n*S + 10*u^(2*r)

  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hval2 : 2*a = 9^r + 5 := by
    dsimp [a]
    exact valuationA_double r
  have h9sq : 16*r*r ≤ 9^r := nine_pow_ge_sixteen_sq r hr2
  have ha8 : 8*r*r ≤ a := by omega
  have hs4 : 4*r ≤ s := by
    by_contra hnot
    have hs' : s ≤ 4*r-1 := by omega
    have hprod : (2*r-1)*s ≤ (2*r-1)*(4*r-1) :=
      Nat.mul_le_mul_left (2*r-1) hs'
    have hsmall : (2*r-1)*(4*r-1) < 8*r*r := by nlinarith
    omega

  have hlogGap : n + 5 ≤ 2^d := by
    dsimp [n, d]
    exact log2_gap_five r hr2
  have hnlt : n < 2^d := by omega
  have hpowlo : 2^(3*r-2) ≤ n := by
    dsimp [n]
    exact pow_three_growth r (by omega)
  have hdlo : 3*r-1 ≤ d := by
    by_contra hnot
    have hdle : d ≤ 3*r-2 := by omega
    have hpowd : 2^d ≤ 2^(3*r-2) := pow_two_mono hdle
    omega
  have hpowhi : n < 2^(4*r-3) := by
    dsimp [n]
    have hgap := three_pow_gap r hr2
    omega
  have hnpos : 0 < n := by positivity
  have hloghi : Nat.log2 n < 4*r-3 := (Nat.log2_lt hnpos).mpr hpowhi
  have hdhi : d ≤ 4*r-3 := by
    dsimp [d, cancellation_threshold]
    omega

  have hupper2 : (2*r-2)*s + 2*d + 6 ≤ 2*a := by
    nlinarith [hhi]
  have ha3 : 3 ≤ a := by nlinarith [ha8, hr]
  have hA8 : 8 ≤ A := by
    dsimp [A]
    have h := pow_two_mono ha3
    norm_num at h ⊢
  have hTpos : 0 < T := by dsimp [T]; omega
  have hTbound : d+1 ≤ T := by dsimp [T]; omega
  have hTm0 : T ≤ m0 := by dsimp [m0]; omega
  have hm0d : d ≤ m0 := by nlinarith [ha8, hdhi, hr]
  have hm0upper : m0 ≤ 2*r*T := by
    dsimp [m0, T]
    nlinarith [hlo]
  have hu3 : 3 ≤ u := by
    dsimp [u]
    have h := pow_two_mono (by omega : 2 ≤ T)
    norm_num at h ⊢

  obtain ⟨L, c, m, hcut, hcLo, hcHi, hmLo, hmHi⟩ :=
    choose_cut m0 T d hTbound hTm0
  have hLlt : L < 2*r := by
    by_contra hnot
    have hge : 2*r ≤ L := by omega
    have hmul : 2*r*T ≤ L*T := Nat.mul_le_mul_right T hge
    have hLTm : L*T < m := by rw [hcut]; omega
    have hm2r : m ≤ 2*r*T := hmHi.trans hm0upper
    omega
  have hLplus : L+1 ≤ 2*r := by omega

  let MM := M m
  let R := geomSum u (L+1)
  let G := geomSum u (2*r-(L+1))
  have hMdivPow : MM ∣ 2^m0 := by
    dsimp [MM, M]
    refine ⟨2^(m0-m), ?_⟩
    calc
      2^m0 = 2^(m+(m0-m)) := by congr 1; omega
      _ = 2^m * 2^(m0-m) := by rw [Nat.pow_add]
  have hm2r : m ≤ 2*r*T := hmHi.trans hm0upper
  have hMdivU : MM ∣ u^(2*r) := by
    dsimp [MM, M, u]
    rw [Nat.pow_mul]
    refine ⟨2^(2*r*T-m), ?_⟩
    have hexp : T*(2*r)=2*r*T := by ring
    calc
      2^(T*(2*r)) = 2^(2*r*T) := by rw [hexp]
      _ = 2^(m+(2*r*T-m)) := by congr 1; omega
      _ = 2^m * 2^(2*r*T-m) := by rw [Nat.pow_add]
  have hmL : m ≤ T*(L+1) := by
    rw [hcut]
    nlinarith
  have hMdivUL : MM ∣ u^(L+1) := by
    dsimp [MM, M, u]
    rw [Nat.pow_mul]
    refine ⟨2^(T*(L+1)-m), ?_⟩
    calc
      2^(T*(L+1)) = 2^(m+(T*(L+1)-m)) := by congr 1; omega
      _ = 2^m * 2^(T*(L+1)-m) := by rw [Nat.pow_add]
  have hMform : MM = u^L * 2^c := by
    dsimp [MM, M, u]
    calc
      2^m = 2^(L*T+c) := by congr 1; exact hcut
      _ = 2^(L*T) * 2^c := by rw [Nat.pow_add]
      _ = (2^T)^L * 2^c := by rw [Nat.mul_comm L T, Nat.pow_mul]
  have hRlt : R < 2*u^L := by
    dsimp [R]
    exact geomSum_lt_two_mul_pow u L (by omega)
  have h2n : 2*n < 2^c := by
    have hsmall : 2*n < 2^(d+1) := by
      have h := Nat.mul_lt_mul_of_pos_left hnlt (by decide : 0 < 2)
      simpa [Nat.pow_succ, Nat.mul_comm] using h
    exact lt_of_lt_of_le hsmall (pow_two_mono (by omega))
  have hnrM : n*R < MM := by
    calc
      n*R < n*(2*u^L) := Nat.mul_lt_mul_of_pos_left hRlt hnpos
      _ = u^L*(2*n) := by ring
      _ < u^L*2^c := Nat.mul_lt_mul_of_pos_left h2n (by positivity)
      _ = MM := hMform.symm

  have hSlt : S < 2*u^(2*r-1) := by
    have h := geomSum_weighted_lt r u 1 hr1 (by omega) (by decide)
    simpa [S] using h
  let E := 2*m0-d
  have hEpos : 1 ≤ E := by dsimp [E, m0]; nlinarith [ha8, hdhi, hr]
  have hgap1 : d+(2*r-1)*T+5 ≤ E-1 := by
    dsimp [E, m0, T]
    nlinarith [hupper2, hs4]
  have hgap2 : 2*r*T+5 ≤ E-1 := by
    dsimp [E, m0, T]
    nlinarith [hupper2, hdlo]

  have hterm1 : 6*n*u^(2*r-1) < 2^(E-1) := by
    have hpowU : u^(2*r-1) = 2^(T*(2*r-1)) := by
      dsimp [u]
      rw [Nat.pow_mul]
      congr 1
      ring
    have hprod : n*u^(2*r-1) < 2^(d+(2*r-1)*T) := by
      calc
        n*u^(2*r-1) < 2^d*u^(2*r-1) :=
          Nat.mul_lt_mul_of_pos_right hnlt (by positivity)
        _ = 2^d*2^(T*(2*r-1)) := by rw [hpowU]
        _ = 2^(d+(2*r-1)*T) := by rw [Nat.pow_add]; congr 1; ring
    calc
      6*n*u^(2*r-1) = 6*(n*u^(2*r-1)) := by ring
      _ < 6*2^(d+(2*r-1)*T) :=
        Nat.mul_lt_mul_of_pos_left hprod (by decide)
      _ < 16*2^(d+(2*r-1)*T) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ = 2^(d+(2*r-1)*T+4) := by rw [Nat.pow_add]; norm_num
      _ ≤ 2^(E-1) := pow_two_mono (by omega)

  have hterm2 : 10*u^(2*r) < 2^(E-1) := by
    have hpowU : u^(2*r) = 2^(T*(2*r)) := by
      dsimp [u]
      rw [Nat.pow_mul]
    calc
      10*u^(2*r) = 10*2^(T*(2*r)) := by rw [hpowU]
      _ < 16*2^(T*(2*r)) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ = 2^(T*(2*r)+4) := by rw [Nat.pow_add]; norm_num
      _ ≤ 2^(E-1) := by
        have hbase2 : T*(2*r)=2*r*T := by ring
        rw [hbase2]
        exact pow_two_mono (by omega)

  have hZlt : Z < 2^E := by
    have hfirst : 3*n*S < 6*n*u^(2*r-1) := by
      have h := Nat.mul_lt_mul_of_pos_left hSlt (by positivity : 0 < 3*n)
      nlinarith
    have hsum := Nat.add_lt_add hfirst hterm2
    dsimp [Z]
    have hpow : 2^(E-1)+2^(E-1)=2^E := by
      rw [show E=(E-1)+1 by omega, Nat.pow_succ]
      omega
    rw [← hpow]
    exact hsum

  have hDlo : 2^m0 < D := by dsimp [D]; omega
  have hMlo : 2^(m0-d) ≤ MM := by
    dsimp [MM, M]
    exact pow_two_mono (by omega)
  have hDM : 2^E < D*MM := by
    have hprod : 2^m0 * 2^(m0-d) < D*MM := by
      calc
        2^m0 * 2^(m0-d) < D*2^(m0-d) :=
          Nat.mul_lt_mul_of_pos_right hDlo (Nat.pow_pos (by decide))
        _ ≤ D*MM := Nat.mul_le_mul_left D hMlo
    have hpow : 2^m0 * 2^(m0-d) = 2^E := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [E]
      omega
    rw [hpow] at hprod
    exact hprod

  intro hdiv
  have h55 : 55*(y+1) = 8*A*P A r+80 := by
    calc
      55*(y+1) = 55*y+55 := by ring
      _ = 8*A*P A r+25+55 := by rw [hy]; dsimp [A]; ring
      _ = 8*A*P A r+80 := by ring
  have hAUm : A*u+3 = D := by
    dsimp [A, u, D, m0]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hcert := cert_identity A u r hA8 (by omega)
  have h3pow : 3^(2*r) = 3*n := by
    dsimp [n]
    rw [show 2*r=(2*r-1)+1 by omega, Nat.pow_succ]
    ring
  have hBigEq :
      u^(2*r)*(55*(y+1)) = 8*Z + D*(8*certC A u r) := by
    calc
      u^(2*r)*(55*(y+1)) = u^(2*r)*(8*A*P A r+80) := by rw [h55]
      _ = 8*(u^(2*r)*A*P A r)+80*u^(2*r) := by ring
      _ = 8*(3*n*S+D*certC A u r)+80*u^(2*r) := by
        rw [hcert, h3pow, hAUm]
      _ = 8*Z + D*(8*certC A u r) := by dsimp [Z]; ring

  have hdiv55 : D ∣ 55*(y+1) := by
    rcases hdiv with ⟨k, hk⟩
    refine ⟨55*k, ?_⟩
    rw [hk]
    ring
  have hdivBig : D ∣ u^(2*r)*(55*(y+1)) := by
    rcases hdiv55 with ⟨k, hk⟩
    refine ⟨u^(2*r)*k, ?_⟩
    rw [hk]
    ring
  have hDmult : D ∣ D*(8*certC A u r) := ⟨8*certC A u r, rfl⟩
  have hdiv8Z : D ∣ 8*Z := by
    have h := Nat.dvd_sub hdivBig hDmult
    rw [hBigEq, Nat.add_sub_cancel_right] at h
    exact h
  have hDodd : Odd D := by
    refine ⟨2^(m0-1)+1, ?_⟩
    dsimp [D]
    have hm : m0=(m0-1)+1 := by omega
    rw [hm, Nat.pow_succ]
    ring
  have hDcop8 : D.Coprime 8 := by
    have h := Nat.coprime_two_right.mpr hDodd
    have h' := Nat.Coprime.pow_right 3 h
    simpa using h'
  have hZdiv : D ∣ Z := by
    apply hDcop8.dvd_of_dvd_mul_right
    simpa [Nat.mul_comm] using hdiv8Z

  obtain ⟨qD, hqD⟩ := hMdivPow
  obtain ⟨qU, hqU⟩ := hMdivU
  obtain ⟨qT, hqT⟩ := hMdivUL
  have hqD' : 2^m0 = 2^m*qD := by simpa [MM, M] using hqD
  have hDform : D = MM*qD+3 := by
    dsimp [D, MM, M]
    rw [hqD']
    ring
  have hUform : u^(2*r) = MM*qU := hqU
  have h2r : (L+1)+(2*r-(L+1))=2*r := by omega
  have hSadd : S = R+u^(L+1)*G := by
    dsimp [S, R, G]
    have h := geomSum_add u (L+1) (2*r-(L+1))
    simpa [h2r] using h
  have hSform : S = R+MM*(qT*G) := by
    rw [hSadd, hqT]
    ring

  have hMMpos : 0 < MM := by dsimp [MM, M]; positivity
  let X := qD*z
  let Y := 3*n*(qT*G)+10*qU
  have hEq : 3*z+MM*X = 3*n*R+MM*Y := by
    dsimp [X, Y]
    calc
      3*z+MM*(qD*z) = (MM*qD+3)*z := by ring
      _ = D*z := by rw [hDform]
      _ = Z := hz.symm
      _ = 3*n*(R+MM*(qT*G))+10*(MM*qU) := by rw [hSform, hUform]; rfl
      _ = 3*n*R+MM*(3*n*(qT*G)+10*qU) := by ring

  have hznR : z = n*R := by
    by_cases hNle : n*R ≤ z
    · have hXY : X ≤ Y := by
        by_contra hnot
        have hlt : Y < X := by omega
        have hmul : MM*Y < MM*X := Nat.mul_lt_mul_of_pos_left hlt hMMpos
        have h3le : 3*n*R ≤ 3*z := Nat.mul_le_mul_left 3 hNle
        omega
      have hzsplit : z = n*R+(z-n*R) := by omega
      have hysplit : Y = X+(Y-X) := by omega
      have hEq' :
          3*(n*R+(z-n*R))+MM*X = 3*n*R+MM*(X+(Y-X)) := by
        simpa [hzsplit, hysplit, Nat.mul_add] using hEq
      have hdiff : 3*(z-n*R) = MM*(Y-X) := by omega
      have hdivDiff : MM ∣ 3*(z-n*R) := ⟨Y-X, hdiff⟩
      have hdivDiff' : 2^m ∣ 3*(z-n*R) := by simpa [MM, M] using hdivDiff
      have hdiv : MM ∣ z-n*R := by
        have hcut' := pow_two_dvd_three_mul m (z-n*R) hdivDiff'
        simpa [MM, M] using hcut'
      have hdifflt : z-n*R < MM := lt_of_le_of_lt (Nat.sub_le _ _) hzlt
      have hzero : z-n*R=0 := by
        rcases hdiv with ⟨k, hk⟩
        by_cases hk0 : k=0
        · simpa [hk0] using hk
        · have hkpos : 1≤k := by omega
          have hMle : MM ≤ MM*k := Nat.mul_le_mul_left MM hkpos
          rw [hk] at hMle
          omega
      omega
    · have hzN : z < n*R := by omega
      have hXY : Y ≤ X := by
        by_contra hnot
        have hlt : X < Y := by omega
        have hmul : MM*X < MM*Y := Nat.mul_lt_mul_of_pos_left hlt hMMpos
        have h3lt : 3*z < 3*n*R := Nat.mul_lt_mul_of_pos_left hzN (by decide)
        omega
      have hNsplit : n*R = z+(n*R-z) := by omega
      have hXsplit : X = Y+(X-Y) := by omega
      have hEq' :
          3*z+MM*(Y+(X-Y)) = 3*(z+(n*R-z))+MM*Y := by
        simpa [hNsplit, hXsplit, Nat.mul_add] using hEq
      have hdiff : 3*(n*R-z) = MM*(X-Y) := by omega
      have hdivDiff : MM ∣ 3*(n*R-z) := ⟨X-Y, hdiff⟩
      have hdivDiff' : 2^m ∣ 3*(n*R-z) := by simpa [MM, M] using hdivDiff
      have hdiv : MM ∣ n*R-z := by
        have hcut' := pow_two_dvd_three_mul m (n*R-z) hdivDiff'
        simpa [MM, M] using hcut'
      have hdifflt : n*R-z < MM := lt_of_le_of_lt (Nat.sub_le _ _) hnrM
      have hzero : n*R-z=0 := by
        rcases hdiv with ⟨k, hk⟩
        by_cases hk0 : k=0
        · simpa [hk0] using hk
        · have hkpos : 1≤k := by omega
          have hMle : MM ≤ MM*k := Nat.mul_le_mul_left MM hkpos
          rw [hk] at hMle
          omega
      omega

  have hnZ : n ∣ Z := by
    refine ⟨D*R, ?_⟩
    rw [hz, hznR]
    ring
  have hdivFirst : n ∣ 3*n*S := ⟨3*S, by ring⟩
  have hdivLast : n ∣ 10*u^(2*r) := by
    have h := Nat.dvd_sub hnZ hdivFirst
    simpa [Z, Nat.add_sub_cancel_left] using h
  have h3divN : 3 ∣ n := by
    refine ⟨3^(2*r-2), ?_⟩
    dsimp [n]
    rw [show 2*r-1=(2*r-2)+1 by omega, Nat.pow_succ]
    ring
  have h3u : 3.Coprime u := by
    dsimp [u]
    exact Nat.Coprime.pow_right T (by decide : 3.Coprime 2)
  have h3upow : 3.Coprime (u^(2*r)) := Nat.Coprime.pow_right (2*r) h3u
  have h3cop : 3.Coprime (10*u^(2*r)) :=
    Nat.Coprime.mul_right (by decide : 3.Coprime 10) h3upow
  have h3divLast : 3 ∣ 10*u^(2*r) := Nat.dvd_trans h3divN hdivLast
  have hfalse := h3cop.eq_one_of_dvd h3divLast
  omega

/-- If the first parent is at valuation w and its own parent is at w+1,
then the cancellation-family target would have the forbidden adjacent divisor. -/
theorem no_second_parent_offset_one
    (r s y q q' : Nat)
    (hr : 50 ≤ r)
    (hlo : valuationA r ≤ (2*r-1)*s)
    (hhi : (r-1)*s + cancellation_threshold r + 3 ≤ valuationA r)
    (hy : 55*y = 8*(2^(valuationA r))*P (2^(valuationA r)) r + 25)
    (hfirst :
      y = (2^(valuationA r+s)+3)*q + 3*2^(valuationA r+s-1) + (valuationA r+s-1) + 3)
    (hsecond :
      2^(valuationA r+s-1)*(2*q+3) =
        (2^(valuationA r+s+1)+3)*q' +
          3*2^(valuationA r+s) + (valuationA r+s) + 3) :
    False := by
  let w := valuationA r+s-1
  have hw1 : w+1=valuationA r+s := by dsimp [w]; omega
  have hw2 : w+2=valuationA r+s+1 := by dsimp [w]; omega
  have hfirst' :
      y = (2^(w+1)+3)*q + 3*2^w + w + 3 := by
    simpa [w, hw1, hw2] using hfirst
  have hsecond' :
      2^w*(2*q+3) =
        (2^(w+2)+3)*q' + 3*2^(w+1) + w + 4 := by
    simpa [w, hw1, hw2] using hsecond
  have hdiv3 :
      (2^(w+2)+3) ∣ 3*(y+1) := by
    let D0 := 2^(w+1)+3
    let D1 := 2^(w+2)+3
    have hstep1 : D1*(2*q'+3)+2*w = 2*(2^w*(2*q+3))+1 := by
      rw [hsecond']
      dsimp [D1]
      have hp : 2^(w+2)=2*2^(w+1) := by
        rw [show w+2=(w+1)+1 by omega, Nat.pow_succ]
      rw [hp]
      ring
    have hDdiff : D1 = D0+2^(w+1) := by
      dsimp [D0, D1]
      ring
    have hstep2 :
        D1*(D0*(2*q'+3)+2*w) = 2^(w+2)*(y+2)+3 := by
      calc
        D1*(D0*(2*q'+3)+2*w)
            = D0*(D1*(2*q'+3)+2*w)+2*w*2^(w+1) := by
                rw [hDdiff]
                ring
        _ = D0*(2*(2^w*(2*q+3))+1)+2*w*2^(w+1) := by rw [hstep1]
        _ = 2^(w+2)*(y+2)+3 := by
              rw [hfirst']
              dsimp [D0]
              ring
    have hdivA : D1 ∣ 2^(w+2)*(y+2)+3 :=
      ⟨D0*(2*q'+3)+2*w, hstep2.symm⟩
    have hdivB : D1 ∣ D1*(y+2) := ⟨y+2, rfl⟩
    have hsum :
        D1*(y+2) = (2^(w+2)*(y+2)+3)+3*(y+1) := by
      dsimp [D1]
      ring
    have h := Nat.dvd_sub hdivB hdivA
    rw [hsum, Nat.add_sub_cancel_left] at h
    exact h
  have hcop : (2^(w+2)+3).Coprime 3 := by
    rw [Nat.coprime_add_self_left]
    exact Nat.Coprime.pow_left (w+2) (by decide : 2.Coprime 3)
  have hdiv : (2^(w+2)+3) ∣ y+1 := by
    apply hcop.dvd_of_dvd_mul_right
    simpa [Nat.mul_comm] using hdiv3
  have hdiv' : (2^(valuationA r+s+1)+3) ∣ y+1 := by
    simpa [hw2] using hdiv
  exact no_offset_one_divisor r s y hr hlo hhi hy hdiv'


/-- Shift the geometric sum so that its first digit is explicit. -/
theorem geomSum_shift (t n : Nat) :
    geomSum t (n+1) = 1 + t * geomSum t n := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
      calc
        geomSum t (n+2) = geomSum t (n+1) + t^(n+1) := by
          simp [geomSum, Nat.add_assoc]
        _ = 1 + t * geomSum t n + t^(n+1) := by rw [ih]
        _ = 1 + t * (geomSum t n + t^n) := by
          rw [Nat.pow_succ]
          ring
        _ = 1 + t * geomSum t (n+1) := by simp [geomSum]

/-- A stronger square-growth estimate, used only in the cancellation progression. -/
theorem nine_pow_ge_sixty_four_sq (r : Nat) (hr : 3 ≤ r) :
    64*r*r ≤ 9^r := by
  have hprev := nine_pow_ge_sixteen_sq (r-1) (by omega : 2 ≤ r-1)
  have hquad : 64*r*r ≤ 144*(r-1)*(r-1) := by nlinarith
  have hpow : 9^r = 9*9^(r-1) := by
    rw [show r=(r-1)+1 by omega, Nat.pow_succ]
  calc
    64*r*r ≤ 144*(r-1)*(r-1) := hquad
    _ ≤ 9*9^(r-1) := by nlinarith [hprev]
    _ = 9^r := hpow.symm

/-- The complete second-digit wide-band exclusion.  It rules out the
immediate parent itself, not merely a selected second-parent offset. -/
theorem no_parent_second_digit
    (j s y : Nat)
    (hy : 55*y =
      8*(2^(valuationA (110*j+50)))*P (2^(valuationA (110*j+50))) (110*j+50) + 25)
    (hlo : valuationA (110*j+50) ≤ (2*(110*j+50)-1)*s)
    (hhi :
      (2*(110*j+50)-3)*s +
        2*cancellation_threshold (110*j+50) + 16
        ≤ 2*valuationA (110*j+50)) :
    ¬ ∃ q : Nat,
      y = (2^(valuationA (110*j+50)+s)+3)*q
        + 3*2^(valuationA (110*j+50)+s-1)
        + valuationA (110*j+50)+s+2 := by
  let r := 110*j+50
  let a := valuationA r
  let d := cancellation_threshold r
  let n := 3^(2*r-1)
  let C := 165*n+110*s-50
  let u := 2^s
  let A := 2^a
  let D := 2^(a+s)+3
  let m0 := a+s-4
  let e := 2*r*s-4
  let S := geomSum u (2*r)

  have hr50 : 50 ≤ r := by dsimp [r]; omega
  have hr3 : 3 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hy' : 55*y = 8*A*P A r+25 := by
    simpa [r, A] using hy
  have hval2 : 2*a = 9^r+5 := by
    dsimp [a]
    exact valuationA_double r
  have h3pow : 3^(2*r) = 3*n := by
    dsimp [n]
    rw [show 2*r=(2*r-1)+1 by omega, Nat.pow_succ]
    ring
  have hnpos : 0 < n := by positivity
  have hpowhi : n < 2^(4*r-3) := by
    dsimp [n]
    have hgap := three_pow_gap r hr2
    omega
  have hloghi : Nat.log2 n < 4*r-3 :=
    (Nat.log2_lt hnpos).mpr hpowhi
  have hdhi : d ≤ 4*r-3 := by
    dsimp [d, cancellation_threshold]
    omega

  have h9sq : 64*r*r ≤ 9^r := nine_pow_ge_sixty_four_sq r hr3
  have ha32 : 32*r*r ≤ a := by omega
  have hs16 : 16*r ≤ s := by
    by_contra hnot
    have hslt : s ≤ 16*r-1 := by omega
    have hmul : (2*r-1)*s ≤ (2*r-1)*(16*r-1) :=
      Nat.mul_le_mul_left (2*r-1) hslt
    have hsmall : (2*r-1)*(16*r-1) < 32*r*r := by nlinarith
    omega

  have hhi' :
      (2*r-3)*s + 2*d + 16 ≤ 2*a := by
    simpa [r, a, d] using hhi
  have hval2n : 2*a = 3*n+5 := by
    rw [hval2, h3pow]
    ring
  have h2aupper : (2*r-3)*s ≤ 3*n+5 := by
    have hle : (2*r-3)*s ≤ 2*a := by omega
    rw [hval2n] at hle
    exact hle
  have h97 : 97*s ≤ 3*n+5 := by
    have hr97 : 97 ≤ 2*r-3 := by omega
    exact (Nat.mul_le_mul_right s hr97).trans h2aupper
  have h194 : 194*s ≤ 6*n+10 := by nlinarith [h97]
  have h6n : 6*n+10 < 97*n := by nlinarith [hnpos]
  have h2s : 2*s < n := by nlinarith [h194, h6n]

  have hspos : 1 ≤ s := by omega
  have hC48 : 48*n < C := by
    dsimp [C]
    omega
  have hC220 : C < 220*n := by
    dsimp [C]
    nlinarith [h2s]
  have hlogGap : n+5 ≤ 2^d := by
    dsimp [n, d]
    exact log2_gap_five r hr2
  have hnlt : n < 2^d := by omega
  have h256pow : 256*2^d = 2^(d+8) := by
    calc
      256*2^d = 2^8*2^d := by norm_num
      _ = 2^(8+d) := by rw [← Nat.pow_add]
      _ = 2^(d+8) := by congr 1; omega
  have hCbound : C < 2^(d+8) := by
    calc
      C < 220*n := hC220
      _ < 256*n := by nlinarith [hnpos]
      _ ≤ 256*2^d := Nat.mul_le_mul_left 256 (Nat.le_of_lt hnlt)
      _ = 2^(d+8) := h256pow
  have hda : d+10 ≤ a := by nlinarith [ha32, hdhi]
  have hCsmall : C < 2^(a-2) := by
    exact lt_of_lt_of_le hCbound (pow_two_mono (by omega))

  have ha3 : 3 ≤ a := by nlinarith [ha32]
  have hA8 : 8 ≤ A := by
    dsimp [A]
    have h := pow_two_mono ha3
    norm_num at h ⊢
  have hu3 : 3 ≤ u := by
    dsimp [u]
    have h := pow_two_mono (by omega : 2 ≤ s)
    norm_num at h ⊢
  have hTbound : d+3 ≤ s := by omega
  have hTm0 : s ≤ m0 := by
    dsimp [m0]
    omega
  have hm0upper : m0 ≤ 2*r*s-4 := by
    dsimp [m0]
    omega

  obtain ⟨L,c,m,hcut,hcLo,hcHi,hmLo,hmHi⟩ :=
    choose_cut m0 s (d+2) (by omega) hTm0
  have hLlt : L < 2*r := by
    by_contra hnot
    have hge : 2*r ≤ L := by omega
    have hmul : 2*r*s ≤ L*s := Nat.mul_le_mul_right s hge
    have hlower : L*s+1 ≤ m := by rw [hcut]; omega
    have hupper : m ≤ 2*r*s-4 := hmHi.trans hm0upper
    omega
  have hLamEq : m+(a+s-m) = a+s := by omega
  let lam := a+s-m
  have hLamLo : 4 ≤ lam := by
    dsimp [lam, m0] at *
    omega
  have hLamHi : lam ≤ d+6 := by
    dsimp [lam, m0] at *
    omega

  let M := 2^m
  let R := geomSum u (L+1)
  let G := geomSum u (2*r-(L+1))
  have hMform : M = u^L*2^c := by
    dsimp [M, u]
    calc
      2^m = 2^(L*s+c) := by rw [hcut]
      _ = 2^(L*s)*2^c := by rw [Nat.pow_add]
      _ = (2^s)^L*2^c := by rw [Nat.mul_comm L s, Nat.pow_mul]
  have hRlt : R < 2*u^L := by
    dsimp [R]
    exact geomSum_lt_two_mul_pow u L (by omega)
  have hr1 : 1 ≤ r := by omega
  have hS2 : S < 2*u^(2*r-1) := by
    have h := geomSum_weighted_lt r u 1 hr1 (by omega) (by decide)
    simpa [S] using h
  have hpowS : u^(2*r) = u^(2*r-1)*u := by
    rw [show 2*r=(2*r-1)+1 by omega, Nat.pow_succ]
  have hSlt : S < u^(2*r) := by
    calc
      S < 2*u^(2*r-1) := hS2
      _ ≤ u^(2*r-1)*u := by nlinarith [hu3]
      _ = u^(2*r) := hpowS.symm

  have he4 : 4 ≤ 2*r*s := by nlinarith [hs16, hr50]
  have hpowU : u^(2*r) = 16*2^e := by
    dsimp [u, e]
    rw [Nat.pow_mul]
    have hexp : s*(2*r) = (2*r*s-4)+4 := by omega
    rw [hexp, Nat.pow_add]
    norm_num
  let Z := C*2^e-3*n*S
  have hterm : 3*n*S < C*2^e := by
    calc
      3*n*S < 3*n*u^(2*r) :=
        Nat.mul_lt_mul_of_pos_left hSlt (by positivity)
      _ = 48*n*2^e := by rw [hpowU]; ring
      _ < C*2^e := Nat.mul_lt_mul_of_pos_right hC48 (by positivity)
  have hZpos : 0 < Z := by
    dsimp [Z]
    omega
  have hZlt : Z < C*2^e := by
    dsimp [Z]
    omega

  have hAUm : A*u+3 = D := by
    dsimp [A,u,D]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hcert := cert_identity A u r hA8 hu3
  have hCertEq :
      u^(2*r)*A*P A r = 3*n*S + D*certC A u r := by
    simpa [S,h3pow,hAUm] using hcert

  let w := a+s-1
  have hDform : D = 2^(w+1)+3 := by
    dsimp [D,w]
    congr 1
    omega
  have hpoww : 2^(w+1) = 2*2^w := by rw [Nat.pow_succ]
  intro hparent
  rcases hparent with ⟨q,hparent⟩
  have hparent' : y = D*q+3*2^w+w+3 := by
    simpa [r,a,D,w] using hparent
  have hlin : 2*y+3 = D*(2*q+3)+2*w := by
    rw [hparent',hDform,hpoww]
    ring
  have hdiv : D ∣ 2*y+3-2*w := by
    refine ⟨2*q+3, ?_⟩
    omega

  have h110a : 110*a = 165*n+275 := by
    calc
      110*a = 55*(2*a) := by ring
      _ = 55*(9^r+5) := by rw [hval2]
      _ = 165*n+275 := by rw [h3pow]; ring
  have hsplit : (2*y+3-2*w)+2*w = 2*y+3 := by omega
  have h55 : 55*(2*y+3-2*w)+C = 16*A*P A r := by
    dsimp [C,w]
    nlinarith [hy',h110a,hsplit]
  have h55sub : 55*(2*y+3-2*w) = 16*A*P A r-C := by omega
  have hdiv55 : D ∣ 55*(2*y+3-2*w) := by
    rcases hdiv with ⟨t,ht⟩
    refine ⟨55*t, ?_⟩
    rw [ht]
    ring
  have hdivMain : D ∣ 16*A*P A r-C := by
    rw [← h55sub]
    exact hdiv55
  have hdivBig : D ∣ u^(2*r)*(16*A*P A r-C) := by
    rcases hdivMain with ⟨t,ht⟩
    refine ⟨u^(2*r)*t, ?_⟩
    rw [ht]
    ring

  have h16Z : 16*Z = C*u^(2*r)-48*n*S := by
    dsimp [Z]
    rw [hpowU, Nat.mul_sub_left_distrib]
    ring
  have h16cert :
      16*(u^(2*r)*A*P A r) = 48*n*S+D*(16*certC A u r) := by
    rw [hCertEq]
    ring
  have hBigEq :
      u^(2*r)*(16*A*P A r-C)+16*Z =
        D*(16*certC A u r) := by
    rw [h16Z]
    nlinarith [h16cert,h55sub]
  have hdivDcert : D ∣ D*(16*certC A u r) :=
    ⟨16*certC A u r,rfl⟩
  have hdiff :
      D*(16*certC A u r)-u^(2*r)*(16*A*P A r-C) = 16*Z := by
    omega
  have hdiv16Z : D ∣ 16*Z := by
    have h := Nat.dvd_sub hdivDcert hdivBig
    rw [hdiff] at h
    exact h
  have hDodd : Odd D := by
    refine ⟨2^(a+s-1)+1, ?_⟩
    dsimp [D]
    rw [show a+s=(a+s-1)+1 by omega, Nat.pow_succ]
    ring
  have hDcop16 : D.Coprime 16 := by
    have h := Nat.coprime_two_right.mpr hDodd
    have h' := Nat.Coprime.pow_right 4 h
    simpa using h'
  have hZdiv : D ∣ Z := by
    apply hDcop16.dvd_of_dvd_mul_right
    simpa [Nat.mul_comm] using hdiv16Z
  obtain ⟨z,hDz⟩ := hZdiv
  have hZeq : D*z+3*n*S = C*2^e := by
    dsimp [Z] at hDz
    omega
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hzpos : 0 < z := by
    by_contra hnot
    have hz0 : z=0 := by omega
    rw [hz0] at hDz
    dsimp [Z] at hDz
    omega
  have hDlo : 2^(a+s) < D := by dsimp [D]; omega

  have hMpos : 0 < M := by dsimp [M]; positivity
  have h8n : 8*n < 2^c := by
    have hsmall : 8*n < 2^(d+3) := by
      calc
        8*n < 8*2^d := Nat.mul_lt_mul_of_pos_left hnlt (by decide)
        _ = 2^(d+3) := by rw [← Nat.pow_add]; norm_num
    exact lt_of_lt_of_le hsmall (pow_two_mono (by omega))
  have hnrM : 4*n*R < M := by
    calc
      4*n*R < 4*n*(2*u^L) :=
        Nat.mul_lt_mul_of_pos_left hRlt (by positivity)
      _ = u^L*(8*n) := by ring
      _ < u^L*2^c := Nat.mul_lt_mul_of_pos_left h8n (by positivity)
      _ = M := hMform.symm

  have hPowQuotBound :
      d+8+(2*r*s+2) ≤ a+2*s+m := by
    nlinarith [hhi',hLamEq,hLamHi]
  have h64Pow : 64*2^e = 2^(2*r*s+2) := by
    dsimp [e]
    rw [show (64:Nat)=2^6 by norm_num, ← Nat.pow_add]
    congr 1
    omega
  have hTopProd : 2^(a+2*s+m) = 2^(a+s)*(M*u) := by
    calc
      2^(a+2*s+m) = 2^(a+s+(m+s)) := by congr 1; omega
      _ = 2^(a+s)*2^(m+s) := by rw [Nat.pow_add]
      _ = 2^(a+s)*(2^m*2^s) := by rw [Nat.pow_add]
      _ = 2^(a+s)*(M*u) := by rfl
  have h64Z : 64*Z < 2^(a+s)*(M*u) := by
    calc
      64*Z < 64*(C*2^e) :=
        Nat.mul_lt_mul_of_pos_left hZlt (by decide)
      _ = C*2^(2*r*s+2) := by rw [h64Pow]; ring
      _ < 2^(d+8)*2^(2*r*s+2) :=
        Nat.mul_lt_mul_of_pos_right hCbound (by positivity)
      _ = 2^(d+8+(2*r*s+2)) := by rw [← Nat.pow_add]
      _ ≤ 2^(a+2*s+m) := pow_two_mono hPowQuotBound
      _ = 2^(a+s)*(M*u) := hTopProd
  have hRatioMul :
      2^(a+s)*(64*z) < 2^(a+s)*(M*u) := by
    calc
      2^(a+s)*(64*z) < D*(64*z) :=
        Nat.mul_lt_mul_of_pos_right hDlo (by positivity)
      _ = 64*Z := by rw [hDz]; ring
      _ < 2^(a+s)*(M*u) := h64Z
  have hRatio : 64*z < M*u :=
    (Nat.mul_lt_mul_left (Nat.pow_pos (by decide : 0 < (2:Nat)) (a+s))).mp hRatioMul

  have hExpCase : a+2*r*s-4 < a+s+m := by
    omega
  have hpowLT : 2^(a+2*r*s-4) < 2^(a+s+m) := by
    have hstep :
        2^(a+2*r*s-4) < 2^(a+2*r*s-4+1) := by
      rw [Nat.pow_succ]
      have hp : 0 < 2^(a+2*r*s-4) := by positivity
      nlinarith
    have hle : 2^(a+2*r*s-4+1) ≤ 2^(a+s+m) :=
      pow_two_mono (by omega)
    exact lt_of_lt_of_le hstep hle
  have hpow4 : 4*2^e = 2^(2*r*s-2) := by
    dsimp [e]
    rw [show (4:Nat)=2^2 by norm_num, ← Nat.pow_add]
    congr 1
    omega
  have h4Z : 4*Z < D*M := by
    calc
      4*Z < 4*(C*2^e) :=
        Nat.mul_lt_mul_of_pos_left hZlt (by decide)
      _ = C*2^(2*r*s-2) := by rw [hpow4]; ring
      _ < 2^(a-2)*2^(2*r*s-2) :=
        Nat.mul_lt_mul_of_pos_right hCsmall (by positivity)
      _ = 2^(a+2*r*s-4) := by rw [← Nat.pow_add]; congr 1; omega
      _ < 2^(a+s+m) := hpowLT
      _ < D*M := by
        dsimp [D,M]
        calc
          2^(a+s+m) = 2^(a+s)*2^m := by rw [← Nat.pow_add]; congr 1; omega
          _ < (2^(a+s)+3)*2^m :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  have hmul4z : D*(4*z) < D*M := by
    calc
      D*(4*z) = 4*(D*z) := by ring
      _ = 4*Z := by rw [hDz]
      _ < D*M := h4Z
  have h4z : 4*z < M :=
    (Nat.mul_lt_mul_left hDpos).mp hmul4z

  obtain ⟨k,hk⟩ : ∃ k, z+n*R=M*k := by
    have hSadd :
        S = R+u^(L+1)*G := by
      have h2r : (L+1)+(2*r-(L+1))=2*r := by omega
      dsimp [S,R,G]
      have h := geomSum_add u (L+1) (2*r-(L+1))
      simpa [h2r] using h
    have hMdivPow : M ∣ 2^e := by
      refine ⟨2^(e-m), ?_⟩
      dsimp [M,e]
      rw [← Nat.pow_add]
      congr 1
      omega
    have hUform : u^(L+1)=M*2^(s-c) := by
      dsimp [u,M]
      have hexp : s*(L+1)=m+(s-c) := by rw [hcut]; omega
      calc
        2^(s*(L+1)) = 2^(m+(s-c)) := by rw [hexp]
        _ = 2^m*2^(s-c) := by rw [Nat.pow_add]
    have hSminus : S-R=M*(2^(s-c)*G) := by
      rw [hSadd,hUform]
      omega
    have hMdivS : M ∣ S-R := ⟨2^(s-c)*G,hSminus⟩
    have hMdivC : M ∣ C*2^e := by
      rcases hMdivPow with ⟨t,ht⟩
      refine ⟨C*t, ?_⟩
      rw [ht]
      ring
    have hSsplit : S=R+(S-R) := by omega
    have hEq1 : D*z+3*n*R+3*n*(S-R)=C*2^e := by
      calc
        D*z+3*n*R+3*n*(S-R)
            = D*z+3*n*(R+(S-R)) := by ring
        _ = D*z+3*n*S := by rw [hSsplit]
        _ = C*2^e := hZeq
    have hMdivExtra : M ∣ 3*n*(S-R) := by
      rcases hMdivS with ⟨t,ht⟩
      refine ⟨3*n*t, ?_⟩
      rw [ht]
      ring
    have hMdivDzR : M ∣ D*z+3*n*R := by
      have h := Nat.dvd_sub hMdivC hMdivExtra
      have hsub : C*2^e-3*n*(S-R)=D*z+3*n*R := by omega
      rw [hsub] at h
      exact h
    have hTopQuot : 2^(a+s)=M*2^lam := by
      dsimp [M]
      rw [← hLamEq,Nat.pow_add]
    have hDzRsplit :
        D*z+3*n*R = 2^(a+s)*z+3*(z+n*R) := by
      dsimp [D]
      ring
    have hMdivTopz : M ∣ 2^(a+s)*z := by
      refine ⟨2^lam*z, ?_⟩
      rw [hTopQuot]
      ring
    have hMdiv3sum : M ∣ 3*(z+n*R) := by
      have h := Nat.dvd_sub hMdivDzR hMdivTopz
      have hsub : D*z+3*n*R-2^(a+s)*z=3*(z+n*R) := by omega
      rw [hsub] at h
      exact h
    have hMcop3 : M.Coprime 3 := by
      dsimp [M]
      exact Nat.Coprime.pow_left m (by decide : Nat.Coprime 2 3)
    apply hMcop3.dvd_of_dvd_mul_right
    simpa [Nat.mul_comm] using hMdiv3sum

  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k=0 := by omega
    rw [hk0] at hk
    simp [M] at hk
    omega

  by_cases hcase : m+s > 2*r*s-4
  · have hsumlt : 4*(z+n*R) < 2*M := by nlinarith [h4z,hnrM]
    have hMle : M ≤ z+n*R := by
      have h : M ≤ M*k := Nat.mul_le_mul_left M hkpos
      rw [← hk] at h
      exact h
    omega
  · have hcase' : m+s ≤ 2*r*s-4 := by omega
    have hLle : L ≤ 2*r-2 := by
      by_contra hnot
      have hL : L=2*r-1 := by omega
      rw [hL,hcut] at hcase'
      omega
    have hGlen : 1 ≤ 2*r-(L+1) := by omega
    let Rt := geomSum u L
    let Gt := geomSum u (2*r-(L+1)-1)
    have hRshift : R=1+u*Rt := by
      dsimp [R,Rt]
      exact geomSum_shift u L
    have hGshift : G=1+u*Gt := by
      dsimp [G,Gt]
      rw [show 2*r-(L+1)=(2*r-(L+1)-1)+1 by omega]
      exact geomSum_shift u (2*r-(L+1)-1)
    have hUform : u^(L+1)=M*2^(s-c) := by
      dsimp [u,M]
      have hexp : s*(L+1)=m+(s-c) := by rw [hcut]; omega
      calc
        2^(s*(L+1)) = 2^(m+(s-c)) := by rw [hexp]
        _ = 2^m*2^(s-c) := by rw [Nat.pow_add]
    have hSadd :
        S=R+u^(L+1)*G := by
      have h2r : (L+1)+(2*r-(L+1))=2*r := by omega
      dsimp [S,R,G]
      have h := geomSum_add u (L+1) (2*r-(L+1))
      simpa [h2r] using h
    have hSminus : S-R=M*(2^(s-c)*G) := by
      rw [hSadd,hUform]
      omega
    let p := e-m-s
    have hp : e=m+s+p := by dsimp [e,p]; omega
    have hPowQuot : 2^e=M*u*2^p := by
      dsimp [M,u]
      calc
        2^e = 2^(m+s+p) := by rw [hp]
        _ = 2^(m+s)*2^p := by rw [Nat.pow_add]
        _ = 2^m*2^s*2^p := by rw [Nat.pow_add]
        _ = 2^m*2^s*2^p := by ring
    have hTopQuot : 2^(a+s)=M*2^lam := by
      dsimp [M]
      rw [← hLamEq,Nat.pow_add]
    have hEqPlus :
        D*M*k+3*n*(S-R)+3*n*R=C*2^e+D*n*R := by
      calc
        D*M*k+3*n*(S-R)+3*n*R
            = D*(M*k)+3*n*(S-R)+3*n*R := by ring
        _ = D*(z+n*R)+3*n*(S-R)+3*n*R := by rw [hk]
        _ = D*z+3*n*S+D*n*R := by rw [show S=R+(S-R) by omega]; ring
        _ = C*2^e+D*n*R := by rw [hZeq]
    have hEqBase :
        D*M*k+3*n*(S-R)=C*2^e+n*2^(a+s)*R := by
      have hD := show D=2^(a+s)+3 by rfl
      rw [hD] at hEqPlus
      nlinarith [hEqPlus]
    have hEq0 :
        D*k+3*n*2^(s-c)*G=C*u*2^p+n*2^lam*R := by
      have hmul :
          M*(D*k+3*n*2^(s-c)*G) =
            M*(C*u*2^p+n*2^lam*R) := by
        calc
          M*(D*k+3*n*2^(s-c)*G)
              = D*M*k+3*n*(M*(2^(s-c)*G)) := by ring
          _ = D*M*k+3*n*(S-R) := by rw [← hSminus]
          _ = C*2^e+n*2^(a+s)*R := hEqBase
          _ = M*(C*u*2^p+n*2^lam*R) := by rw [hPowQuot,hTopQuot]; ring
      exact Nat.mul_left_cancel hmul

    have hAU : 2^(a+s)=A*u := by
      dsimp [A,u]
      rw [Nat.pow_add]
    have hEq0' := hEq0
    rw [hRshift,hGshift] at hEq0'
    rw [show D=2^(a+s)+3 by rfl,hAU] at hEq0'
    let X := A*k+3*n*2^(s-c)*Gt
    let Y := C*u*2^p+2^lam*n*Rt
    have hEq2 :
        3*k+3*n*2^(s-c)+u*X = 2^lam*n+u*Y := by
      dsimp [X,Y]
      calc
        3*k+3*n*2^(s-c)+u*(A*k+3*n*2^(s-c)*Gt)
            = (A*u+3)*k+3*n*2^(s-c)*(1+u*Gt) := by ring
        _ = C*u*2^p+n*2^lam*(1+u*Rt) := hEq0'
        _ = 2^lam*n+u*(C*u*2^p+2^lam*n*Rt) := by ring

    have hLamD : lam+d+3 ≤ s := by omega
    have hpowN : 2^lam*n < 2^(lam+d) := by
      calc
        2^lam*n < 2^lam*2^d :=
          Nat.mul_lt_mul_of_pos_left hnlt (Nat.pow_pos (by decide))
        _ = 2^(lam+d) := by rw [Nat.pow_add]
    have h8lamN : 8*2^lam*n < u := by
      calc
        8*2^lam*n = 2^3*(2^lam*n) := by norm_num
        _ < 2^3*2^(lam+d) :=
          Nat.mul_lt_mul_of_pos_left hpowN (by decide)
        _ = 2^(lam+d+3) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2^s := pow_two_mono hLamD
        _ = u := rfl
    have h8tailN : 8*n*2^(s-c) < u := by
      calc
        8*n*2^(s-c) < 2^c*2^(s-c) :=
          Nat.mul_lt_mul_of_pos_right h8n (Nat.pow_pos (by decide))
        _ = 2^s := by rw [← Nat.pow_add]; congr 1; omega
        _ = u := rfl
    have h64k : 64*k < u+16 := by
      have hmul : M*(64*k) < M*(u+16) := by
        calc
          M*(64*k) = 64*(M*k) := by ring
          _ = 64*(z+n*R) := by rw [hk]
          _ < M*u+16*M := by nlinarith [hRatio,hnrM]
          _ = M*(u+16) := by ring
      exact (Nat.mul_lt_mul_left hMpos).mp hmul
    have hu16 : 16 ≤ u := by
      dsimp [u]
      have h := pow_two_mono (by omega : 4 ≤ s)
      norm_num at h ⊢
    have h32k : 32*k < u := by omega
    have hsmallLeft : 3*k+3*n*2^(s-c) < u := by
      nlinarith [h32k,h8tailN]
    have hsmallRight : 2^lam*n < u := by omega
    have hExact : 3*k+3*n*2^(s-c)=2^lam*n := by
      by_cases hXY : X=Y
      · subst Y
        omega
      · by_cases hXY' : X<Y
        · have hdiff : Y=X+(Y-X) := by omega
          have hEqDiff :
              3*k+3*n*2^(s-c) =
                2^lam*n+u*(Y-X) := by
            rw [hdiff,Nat.mul_add] at hEq2
            omega
          have hUle : u ≤ u*(Y-X) :=
            Nat.mul_le_mul_left u (by omega)
          omega
        · have hYX : Y<X := by omega
          have hdiff : X=Y+(X-Y) := by omega
          have hEqDiff :
              2^lam*n =
                3*k+3*n*2^(s-c)+u*(X-Y) := by
            rw [hdiff,Nat.mul_add] at hEq2
            omega
          have hUle : u ≤ u*(X-Y) :=
            Nat.mul_le_mul_left u (by omega)
          omega

    have hdiv3k : n ∣ 3*k := by
      have hdivA : n ∣ 2^lam*n := ⟨2^lam,by ring⟩
      have hdivB : n ∣ 3*n*2^(s-c) := ⟨3*2^(s-c),by ring⟩
      have h := Nat.dvd_sub hdivA hdivB
      have hsub : 2^lam*n-3*n*2^(s-c)=3*k := by omega
      rw [hsub] at h
      exact h
    let n3 := 3^(2*r-2)
    have hn3 : n=3*n3 := by
      dsimp [n,n3]
      rw [show 2*r-1=(2*r-2)+1 by omega, Nat.pow_succ]
    have hdivK : n3 ∣ k := by
      rcases hdiv3k with ⟨t,ht⟩
      have ht' : 3*k=3*(n3*t) := by rw [hn3] at ht; nlinarith [ht]
      exact ⟨t,Nat.mul_left_cancel (by decide : 0<3) ht'⟩
    have hdivKM : n3 ∣ M*k := by
      rcases hdivK with ⟨t,ht⟩
      refine ⟨M*t, ?_⟩
      rw [ht]
      ring
    have hdivNR : n3 ∣ n*R := by
      refine ⟨3*R, ?_⟩
      rw [hn3]
      ring
    have hdivZ : n3 ∣ z := by
      have h := Nat.dvd_sub hdivKM hdivNR
      have hsub : M*k-n*R=z := by omega [hk]
      rw [hsub] at h
      exact h
    have hdivDz : n3 ∣ D*z := by
      rcases hdivZ with ⟨t,ht⟩
      refine ⟨D*t, ?_⟩
      rw [ht]
      ring
    have hdiv3nS : n3 ∣ 3*n*S := by
      refine ⟨9*S, ?_⟩
      rw [hn3]
      ring
    have hdivCpow : n3 ∣ C*2^e := by
      have h := Nat.dvd_add hdivDz hdiv3nS
      rw [hZeq] at h
      exact h
    have hcopPow : n3.Coprime (2^e) := by
      dsimp [n3]
      have h := Nat.Coprime.pow_left (2*r-2) (by decide : Nat.Coprime 3 2)
      exact Nat.Coprime.pow_right e h
    have hdivC : n3 ∣ C := by
      apply hcopPow.dvd_of_dvd_mul_right
      simpa [Nat.mul_comm] using hdivCpow

    let B := 22*s-10
    have hBpos : 0 < B := by dsimp [B]; omega
    have hCsplit : C=165*n+5*B := by
      dsimp [C,B]
      omega
    have hdiv165n : n3 ∣ 165*n := by
      refine ⟨495, ?_⟩
      rw [hn3]
      ring
    have hdiv5B : n3 ∣ 5*B := by
      have h := Nat.dvd_sub hdivC hdiv165n
      have hsub : C-165*n=5*B := by rw [hCsplit]; omega
      rw [hsub] at h
      exact h
    have hcop5 : n3.Coprime 5 := by
      dsimp [n3]
      exact Nat.Coprime.pow_left (2*r-2) (by decide : Nat.Coprime 3 5)
    have hdivB : n3 ∣ B := by
      apply hcop5.dvd_of_dvd_mul_right
      simpa [Nat.mul_comm] using hdiv5B

    cases j with
    | zero =>
        have hrEq : r=50 := by dsimp [r]; omega
        have hn3mod : n3%22=5 := by
          dsimp [n3]
          rw [show 2*r-2=98 by rw [hrEq]; norm_num]
          norm_num
        have hBlt : B<n := by
          have hmul : 97*(22*s) <97*(n+10) := by
            nlinarith [h97,hnpos]
          have h22 : 22*s<n+10 :=
            (Nat.mul_lt_mul_left (by decide : 0<97)).mp hmul
          dsimp [B]
          omega
        rcases hdivB with ⟨qB,hqB⟩
        have hqpos : 0<qB := by
          by_contra hnot
          have hzero :qB=0 := by omega
          rw [hzero] at hqB
          simp at hqB
          omega
        have hqsmall : qB<3 := by
          rw [hn3] at hBlt
          have hmul : n3*qB<n3*3 := by
            simpa [hqB] using hBlt
          exact (Nat.mul_lt_mul_left (by positivity : 0<n3)).mp hmul
        have hBmod : B%22=12 := by
          have hrepr : B=22*(s-1)+12 := by dsimp [B]; omega
          rw [hrepr]
          omega
        have hqcases : qB=1 ∨ qB=2 := by omega
        rcases hqcases with hq1|hq2
        · have hmod : B%22=n3%22 := by rw [hqB,hq1]
          omega
        · have hmod : B%22=(2*n3)%22 := by rw [hqB,hq2]
          have h2mod : (2*n3)%22=10 := by omega
          omega
    | succ j =>
        have hr160 : 160≤r := by dsimp [r]; omega
        have h317 : 317*s≤3*n+5 := by
          have hr317 :317≤2*r-3 := by omega
          exact (Nat.mul_le_mul_right s hr317).trans h2aupper
        have hmul : 317*(66*s) <317*(n+30) := by
          nlinarith [h317,hnpos]
        have h66 :66*s<n+30 :=
          (Nat.mul_lt_mul_left (by decide : 0<317)).mp hmul
        have hB3 :3*B<n := by dsimp [B]; omega
        have hBltN3 :B<n3 := by
          rw [hn3] at hB3
          exact (Nat.mul_lt_mul_left (by decide : 0<3)).mp hB3
        have hle :n3≤B := Nat.le_of_dvd hBpos hdivB
        omega

#print axioms no_parent_second_digit


#print axioms no_offset_one_divisor
#print axioms no_second_parent_offset_one

end BB6.Agent46.OffsetOneSecondParent
