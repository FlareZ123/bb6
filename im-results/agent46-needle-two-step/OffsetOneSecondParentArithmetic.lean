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

#print axioms no_offset_one_divisor
#print axioms no_second_parent_offset_one

end BB6.Agent46.OffsetOneSecondParent
