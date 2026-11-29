import ResetChain
import T0PhaseRootLeaf

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace CascadeT0EightOfNine

open CascadeResetInverse CascadeSweep

def entry (a K : Nat) : Nat :=
  8*2^K + K -
    (((2*K+7)*2^(K+4-a) + 2*K+1 - 16*2^K) / 3)

private theorem pow_period_two (n : Nat) :
    2^(n+2)%3 = 2^n%3 := by
  rw [Nat.pow_add]
  simp [Nat.mul_mod]

private theorem pow_mod_two (n : Nat) :
    2^n%3 = 2^(n%2)%3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 2
    · simp [Nat.mod_eq_of_lt hn]
    · have hm : n-2<n := by omega
      have he : n=(n-2)+2 := by omega
      rw [he,pow_period_two]
      rw [ih (n-2) hm]
      have hemod : ((n-2)+2)%2=(n-2)%2 := by omega
      rw [hemod]

private theorem pow_two_mod3_even (n : Nat) (hn : n%2=0) :
    2^n%3=1 := by
  have hp := pow_mod_two n
  rw [hn] at hp
  have hzero : 2^0%3=1 := by decide
  rw [hzero] at hp
  exact hp

private theorem pow_period_eighteen (n : Nat) :
    2^(n+18)%27 = 2^n%27 := by
  rw [Nat.pow_add]
  simp [Nat.mul_mod]

private theorem pow_mod_eighteen (n : Nat) :
    2^n%27 = 2^(n%18)%27 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 18
    · simp [Nat.mod_eq_of_lt hn]
    · have hm : n-18<n := by omega
      have he : n=(n-18)+18 := by omega
      rw [he,pow_period_eighteen]
      rw [ih (n-18) hm]
      have hemod : ((n-18)+18)%18=(n-18)%18 := by omega
      rw [hemod]

private theorem pow_two_mono (m n : Nat) (hmn : m≤n) :
    2^m≤2^n :=
  Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hmn

private theorem four_mul_le_pow (n : Nat) :
    4≤n → 4*n≤2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    by_cases hs : n<4
    · have hn3 : n=3 := by omega
      subst n
      decide
    · have hp := ih (by omega)
      rw [Nat.pow_succ]
      omega

private def t0KResidue (j v : Nat) : Nat :=
  (6*v+2+108-12*j)%54

private def t0RResidue (j v : Nat) : Nat :=
  (t0KResidue j v+22-2*j)%18

private def t0TResidue (j v : Nat) : Nat :=
  (80*2^(t0KResidue j v%18)+2*t0KResidue j v+13)%27

private def t0BResidue (j v : Nat) : Nat :=
  (2*(2*t0KResidue j v+7)*2^(t0RResidue j v))%27

/-- The 9-by-9 residue table: the unique zero row is rho=20. -/
private theorem t0_mod27_table (j v : Nat)
    (hj : j<9) (hv : v<9) (hv3 : v≠3) :
    t0TResidue j v ≠ t0BResidue j v := by
  interval_cases j <;> interval_cases v <;>
    norm_num [t0TResidue,t0BResidue,t0KResidue,t0RResidue] at *

/-- For every even a and K=2 mod 6, the t=0 fatal numerator is
    nonzero modulo 27 outside the single rho=20 phase. -/
private theorem t0_threeX_mod27_nonzero (a K B X : Nat)
    (haEven : a%2=0) (haK : a≤K) (hK6 : K%6=2)
    (hrho : (K+6*a)%54≠20)
    (hB : B=(2*K+7)*2^(K+4-a))
    (hEq : 3*X+2*B=80*2^K+2*K+13) :
    (3*X)%27≠0 := by
  let j := (a%18)/2
  let v := ((K+6*a)%54)/6
  have ha18 : a%18=2*j := by
    dsimp [j]
    have hdiv := Nat.mod_add_div (a%18) 2
    have hmod : (a%18)%2=0 := by omega
    omega
  have hj : j<9 := by
    dsimp [j]
    have hlt := Nat.mod_lt a (by decide : 0<18)
    omega
  have hrhoLt : (K+6*a)%54<54 :=
    Nat.mod_lt _ (by decide)
  have hrhoMod6 : ((K+6*a)%54)%6=2 := by omega
  have hrhoEq : (K+6*a)%54=6*v+2 := by
    dsimp [v]
    have hdiv := Nat.mod_add_div ((K+6*a)%54) 6
    omega
  have hv : v<9 := by omega
  have hv3 : v≠3 := by
    intro h
    rw [h,hrhoEq] at hrho
    norm_num at hrho
  have hKdiv := Nat.mod_add_div K 54
  have hSdiv := Nat.mod_add_div (K+6*a) 54
  have haDiv := Nat.mod_add_div a 18
  have hKmod54 : K%54=t0KResidue j v := by
    dsimp [t0KResidue]
    omega
  have hKdiv18 := Nat.mod_add_div K 18
  have hK18 : K%18=(t0KResidue j v)%18 := by
    rw [hKmod54]
    omega
  have hKdiv27 := Nat.mod_add_div K 27
  have hK27 : K%27=(t0KResidue j v)%27 := by
    rw [hKmod54]
    omega
  have hExpDiv := Nat.mod_add_div (K+4-a) 18
  have hExp18 : (K+4-a)%18=t0RResidue j v := by
    dsimp [t0RResidue]
    rw [hKmod54,ha18]
    omega
  have hp27 : (2^K)%27=2^((t0KResidue j v)%18)%27 := by
    rw [pow_mod_eighteen,hK18]
  have hrp27 : (2^(K+4-a))%27=2^(t0RResidue j v)%27 := by
    rw [pow_mod_eighteen,hExp18]
  have hc27 : (2*K+7)%27=(2*t0KResidue j v+7)%27 := by omega
  have hT27 : (80*2^K+2*K+13)%27=t0TResidue j v := by
    dsimp [t0TResidue]
    simp only [Nat.add_mod,Nat.mul_mod]
    rw [hp27,hK27]
    omega
  have hB27 : (2*B)%27=t0BResidue j v := by
    rw [hB]
    dsimp [t0BResidue]
    simp only [Nat.mul_mod]
    rw [hc27,hrp27]
    omega
  have hneq : (80*2^K+2*K+13)%27 ≠ (2*B)%27 := by
    rw [hT27,hB27]
    exact t0_mod27_table j v hj hv hv3
  have hEqMod := congrArg (fun z : Nat => z%27) hEq
  rw [Nat.add_mod] at hEqMod
  intro hzero
  have hBlt : (2*B)%27<27 := Nat.mod_lt _ (by decide)
  have hEq2 : (2*B)%27=(80*2^K+2*K+13)%27 := by
    simpa [hzero,Nat.mod_eq_of_lt hBlt] using hEqMod
  exact hneq hEq2.symm

/-- Eight of the nine t=0 phases have no authentic blank-root entry.
    The only phase not covered is rho=20. -/
theorem entry_not_root_eight_of_nine (a K : Nat)
    (haEven : a%2=0)
    (hK6 : K%6=2)
    (hKlarge : 266≤K)
    (haK : a≤K)
    (hlo : 97*2^a≤64*(2*K+7))
    (hhi : 8*(2*K+7)≤13*2^a)
    (hrho : (K+6*a)%54≠20) :
    ¬ReachC (2,0) (entry a K,0) := by
  let p : Nat := 2^K
  let r : Nat := K+4-a
  let c : Nat := 2*K+7
  let B : Nat := c*2^r
  let N : Nat := B+2*K+1-16*p
  let D : Nat := N/3
  let E : Nat := 8*p+K-D
  let X : Nat := 2*E+5
  let d : Nat := X/3
  let h : Nat := 2*d-(4*p+K+4)

  have hEntry : entry a K=E := by
    simp [entry,p,r,c,B,N,D,E]

  have hK3 : K%3=2 := by omega
  have hK2 : K%2=0 := by omega
  have ha2 : a%2=0 := haEven
  have hra : r+a=K+4 := by
    dsimp [r]
    omega
  have hr2 : r%2=0 := by omega
  have hp3 : p%3=1 := by
    dsimp [p]
    exact pow_two_mod3_even K hK2
  have hrp3 : 2^r%3=1 := pow_two_mod3_even r hr2
  have hc3 : c%3=2 := by dsimp [c]; omega

  have hpowK4 : 2^(K+4)=16*p := by
    dsimp [p]
    rw [Nat.pow_add]
    simp [Nat.mul_comm]
  have hpowAr : 2^a*2^r=16*p := by
    calc
      2^a*2^r = 2^(a+r) := (Nat.pow_add 2 a r).symm
      _ = 2^(K+4) := by congr 1 <;> omega
      _ = 16*p := hpowK4

  have hhi' : 8*c≤13*2^a := by simpa [c] using hhi
  have hBupper : 8*B≤208*p := by
    calc
      8*B = (8*c)*2^r := by
        dsimp [B]
        exact (Nat.mul_assoc 8 c (2^r)).symm
      _ ≤ (13*2^a)*2^r := Nat.mul_le_mul_right (2^r) hhi'
      _ = 13*(2^a*2^r) := Nat.mul_assoc 13 (2^a) (2^r)
      _ = 13*(16*p) := by rw [hpowAr]
      _ = 208*p := by omega
  have hBupper' : B≤26*p := by omega
  have hlo' : 97*2^a≤64*c := by simpa [c] using hlo
  have hmul := Nat.mul_le_mul_right (2^r) hlo'
  have hBlower : 97*p≤4*B := by
    have hbig : 97*(16*p)≤64*B := by
      calc
        97*(16*p) = 97*(2^a*2^r) := by rw [hpowAr]
        _ = (97*2^a)*2^r := (Nat.mul_assoc 97 (2^a) (2^r)).symm
        _ ≤ (64*c)*2^r := hmul
        _ = 64*B := by
          dsimp [B]
          exact Nat.mul_assoc 64 c (2^r)
    omega

  have hNadd : N+16*p=B+2*K+1 := by
    dsimp [N]
    omega
  have hB3 : B%3=2 := by
    change (c*2^r)%3=2
    rw [Nat.mul_mod,hc3,hrp3]
    decide
  have h2K3 : (2*K)%3=1 := by
    rw [Nat.mul_mod,hK3]
    decide
  have hA3 : (B+2*K+1)%3=1 := by
    rw [Nat.add_mod,Nat.add_mod,hB3,h2K3]
    decide
  have h16p3 : (16*p)%3=1 := by
    rw [Nat.mul_mod,hp3]
    decide
  have hNmodEq := congrArg (fun z : Nat => z%3) hNadd
  rw [Nat.add_mod,h16p3,hA3] at hNmodEq
  have hNmod : N%3=0 := by omega
  have hDmul : 3*D=N := by
    dsimp [D]
    have hdv := Nat.mod_add_div N 3
    omega
  have hNupper : N≤24*p+3*K := by
    have hNupper' : N+16*p≤26*p+2*K+1 := by
      rw [hNadd]
      omega
    omega
  have hDle : D≤8*p+K := by omega
  have hEadd : E+D=8*p+K := by
    dsimp [E]
    exact Nat.sub_add_cancel hDle
  have hDplus : 3*D+16*p=B+2*K+1 := by omega
  have hp4 : 4*K≤p := by
    dsimp [p]
    exact four_mul_le_pow K (by omega)
  have hDupper : 3*D+16*p≤26*p+2*K+1 := by
    rw [hDplus]
    omega
  have hDlt : D<4*p+K := by omega
  have hDlower : 12*D≥33*p+8*K+4 := by
    have hfour := congrArg (fun z : Nat => 4*z) hDplus
    omega
  have h9p : 4*K+8<9*p := by omega
  have hDgt : 2*p+K+1<D := by omega
  have hElo : 4*p<E := by omega
  have hEhi : E<6*p-1 := by omega

  have h3Xeq : 3*X+2*B=80*p+2*K+13 := by
    change 3*(2*E+5)+2*B=80*p+2*K+13
    omega
  have hBdef : B=(2*K+7)*2^(K+4-a) := by
    dsimp [B,c,r]
  have h3Xmod : (3*X)%27≠0 :=
    t0_threeX_mod27_nonzero a K B X haEven haK hK6 hrho hBdef h3Xeq
  have h3Xrepr : 3*X=27*(X/9)+3*(X%9) := by
    have hxdiv := Nat.mod_add_div X 9
    omega
  have h3Xmod' : (3*X)%27=3*(X%9) := by
    have hxlt := Nat.mod_lt X (by decide : 0<9)
    rw [h3Xrepr]
    omega
  have hXmod9ne : X%9≠0 := by
    intro hx
    rw [hx] at h3Xmod'
    simp at h3Xmod'
    exact h3Xmod h3Xmod'

  have hpK1 : 2^K=2*2^(K-1) := by
    have he : K=(K-1)+1 := by omega
    rw [he,Nat.pow_succ]
    omega
  have hpK2 : 2^K=4*2^(K-2) := by
    have he : K=(K-2)+2 := by omega
    rw [he,Nat.pow_add]
    simp [Nat.mul_comm]
  have hscaleK1 : 6*2^(K-1)=3*p := by
    dsimp [p]
    rw [hpK1]
    omega
  have hscaleK2 : 8*2^(K-2)=2*p := by
    dsimp [p]
    rw [hpK2]
    omega

  have hNoEvenE : ∀q, (∃k, (6*2^k-1≤E ∧ E≤8*2^k-3) ∧
      2*E=8*2^k+q+k) → False := by
    intro q hp
    rcases hp with ⟨k,hband,heq⟩
    by_cases hk : k<K
    · have hpow := pow_two_mono k (K-1) (by omega)
      have hscale : 8*2^k≤4*p := by
        have hs : 8*2^(K-1)=4*p := by
          dsimp [p]
          rw [hpK1]
          omega
        omega
      have htop : E≤4*p-3 := by omega
      omega
    · have hpow := pow_two_mono K k (by omega)
      have hlow : 6*p-1≤6*2^k-1 := by dsimp [p]; omega
      omega

  have hEne : E≠2 := by omega
  by_cases hX3 : X%3=0
  · have hXmod9 : X%9=3 ∨ X%9=6 := by
      have hxdiv9 := Nat.mod_add_div X 9
      have hxdiv3 := Nat.mod_add_div X 3
      have hxlt9 := Nat.mod_lt X (by decide : 0<9)
      have hxmod9 : (X%9)%3=0 := by omega
      omega
    have hXeq : X=3*d := by
      have hxdiv := Nat.mod_add_div X 3
      dsimp [d]
      omega
    have hdrepr : X=9*(d/3)+3*(d%3) := by
      have hddiv := Nat.mod_add_div d 3
      omega
    have hdmod3 : d%3=1 ∨ d%3=2 := by
      have hdlt := Nat.mod_lt d (by decide : 0<3)
      rw [hdrepr] at hXmod9
      omega
    have hXodd : X%2=1 := by dsimp [X]; omega
    have hdodd : d%2=1 := by
      have hmul : (3*d)%2=d%2 := by
        rw [Nat.mul_mod]
        omega
      rw [hXeq] at hXodd
      omega
    have h9d : 9*d+2*B=80*p+2*K+13 := by
      calc
        9*d+2*B = 3*X+2*B := by rw [hXeq]; omega
        _ = 80*p+2*K+13 := h3Xeq
    have hdlo : 3*p<d := by omega
    have h18d : 18*d+4*B=160*p+4*K+26 := by omega
    have hdhi : d<4*p := by omega
    have hsub : 4*p+K+4≤2*d := by
      have h6 : 6*p<2*d := by omega
      omega
    have hAdd : h+4*p+K+4=2*d := by
      dsimp [h]
      omega
    have h18dlo : 56*p+4*K+26≤18*d := by omega
    have hpGap : 5*K+10<2*p := by omega
    have h18dneed : 54*p+9*K+36<18*d := by omega
    have hhlo : 2*p<h := by omega
    have h18dhi : 18*d≤63*p+4*K+26 := by omega
    have h18dneedHi : 18*d<63*p+9*K+27 := by omega
    have hhhi : h<3*p-1 := by omega
    have hmodEq := congrArg (fun z : Nat => z%3) hAdd
    have hmodh : h%3≠2 := by
      rcases hdmod3 with hd1|hd2
      · rw [hd1] at hmodEq
        omega
      · rw [hd2] at hmodEq
        omega

    have hNoParentH : ∀q, ¬ResetParent q h := by
      intro q hp
      rcases hp with ⟨k,hband,heq⟩ | ⟨k,t,d',hd',hband,hout,heq⟩
      · by_cases hk : k<K-1
        · have hpow := pow_two_mono k (K-2) (by omega)
          have hscale : 8*2^k≤2*p := by omega
          have htop : 8*2^k-3≤2*p-3 := by omega
          omega
        · have hpow := pow_two_mono (K-1) k (by omega)
          have hlow : 3*p-1≤6*2^k-1 := by omega
          omega
      · have hdiv : 3∣2*h+5 := by
          refine ⟨3^t*d', ?_⟩
          calc
            2*h+5 = 3^(t+1)*d' := hout
            _ = 3*(3^t*d') := by rw [Nat.pow_succ]; simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        have hmodout : (2*h+5)%3≠0 := by omega
        have hmodzero := Nat.mod_eq_zero_of_dvd hdiv
        exact hmodout hmodzero

    have hParentUnique : ∀q, ResetParent q E → q=h := by
      intro q hp
      rcases hp with heven | hodd
      · exact False.elim (hNoEvenE q heven)
      · rcases hodd with ⟨k,t,d',hd',hband,hout,heq⟩
        have ht : t=0 := by
          by_contra htn
          have htpos : 1≤t := by omega
          have hpow : 3^(t+1)=9*3^(t-1) := by
            have he : t+1=(t-1)+2 := by omega
            rw [he,Nat.pow_add]
            simp [Nat.mul_comm]
          have hdiv9 : 9∣X := by
            refine ⟨3^(t-1)*d', ?_⟩
            have houtX : X=3^(t+1)*d' := by simpa [X] using hout
            calc
              X = 3^(t+1)*d' := houtX
              _ = 9*(3^(t-1)*d') := by rw [hpow]; simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          have hmod9zero := Nat.mod_eq_zero_of_dvd hdiv9
          omega
        subst t
        have houtX : X=3*d' := by simpa [X] using hout
        have hdEq : d'=d := by
          have hmul : 3*d'=3*d := by
            calc
              3*d' = X := houtX.symm
              _ = 3*d := hXeq
          exact Nat.mul_left_cancel hmul
        subst d'
        have hkEq : k=K-1 := by
          by_cases hkl : k<K-1
          · have hpow := pow_two_mono k (K-2) (by omega)
            have hscale : 8*2^k≤2*p := by omega
            have htop : d≤2*p-1 := by omega
            omega
          · by_cases hku : K-1<k
            · have hpow := pow_two_mono K k (by omega)
              have hscale : 6*p≤6*2^k := by dsimp [p]; omega
              have hlow : 6*p+1≤6*2^k+1 := by omega
              omega
            · omega
        subst k
        have hscale : 8*2^(K-1)=4*p := by
          dsimp [p]
          rw [hpK1]
          omega
        have heq'' : 2*d=4*p+q+(K-1)+5 := by
          simpa only [Nat.pow_zero, one_mul] using heq
        rw [hscale] at heq''
        omega

    have hHne : h≠2 := by omega
    exact no_root_reach_of_unique_parent_leaf hEne hHne hParentUnique hNoParentH
  · have hNoParentE : ∀q, ¬ResetParent q E := by
      intro q hp
      rcases hp with heven | hodd
      · exact hNoEvenE q heven
      · rcases hodd with ⟨k,t,d',hd',hband,hout,heq⟩
        have hdiv : 3∣X := by
          refine ⟨3^t*d', ?_⟩
          have houtX : X=3^(t+1)*d' := by simpa [X] using hout
          calc
            X = 3^(t+1)*d' := houtX
            _ = 3*(3^t*d') := by rw [Nat.pow_succ]; simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        have hmodzero := Nat.mod_eq_zero_of_dvd hdiv
        omega
    exact no_root_reach_of_parentless hEne hNoParentE

  rw [hEntry]

#print axioms entry_not_root_eight_of_nine

end CascadeT0EightOfNine
