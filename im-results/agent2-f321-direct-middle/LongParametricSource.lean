import LongParametric
import LongRootSource
set_option maxRecDepth 10000
set_option exponentiation.threshold 3000
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent2F321DirectMiddleEntry

private theorem minq_fold (w : List Letter) (c : Coeff) (n h : Nat)
    (hq : 2^n+2^h-1≤c.q) :
    2^(n+wordWeight w)+2^(h+highCount w)-1≤(w.foldl advance c).q := by
  induction w generalizing c n h with
  | nil => simpa [wordWeight,highCount] using hq
  | cons l w ih =>
    cases l with
    | high =>
      change 2^(n+(1+wordWeight w))+2^(h+(1+highCount w))-1≤
        (w.foldl advance (advance c .high)).q
      rw [←Nat.add_assoc,←Nat.add_assoc]
      apply ih
      rw [Int.pow_succ,Int.pow_succ]
      simp only [advance]
      omega
    | far =>
      change 2^(n+(2+wordWeight w))+2^(h+highCount w)-1≤
        (w.foldl advance (advance c .far)).q
      rw [←Nat.add_assoc]
      apply ih
      rw [Int.pow_add,show (2:Int)^2=4 by decide]
      simp only [advance]
      have hp : 1≤(2:Int)^h := by have := Int.pow_pos (n:=2) (m:=h) (by decide); omega
      omega

theorem high_head_min_complement (w : List Letter) :
    2^wordWeight w+2^highCount w-1≤(coeffs (.high::w)).q :=
  by simpa [coeffs] using minq_fold w (advance initial .high) 0 0 (by decide)

theorem tail_large_complement {v : List Letter}
    (hv : ∃ w, v=.high::w) (hb : 6≤wordWeight v)
    (hH : highCount v%6=4) : 39≤(coeffs v).q := by
  obtain ⟨w,rfl⟩ := hv
  have hh := high_head_min_complement w
  have hW : 5≤wordWeight w := by change 6≤1+wordWeight w at hb; omega
  have hC : 3≤highCount w := by simp [highCount] at hH; omega
  have h2 : (2:Int)^5≤2^wordWeight w := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hW
  have h3 : (2:Int)^3≤2^highCount w := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hC
  change 32≤(2:Int)^wordWeight w at h2
  change 8≤(2:Int)^highCount w at h3
  omega

private theorem weight_le_complement {v : List Letter} (hv : ∃ w, v=.high::w) :
    (wordWeight v:Int)≤(coeffs v).q := by
  obtain ⟨w,rfl⟩ := hv
  have hh := high_head_min_complement w
  have hb : (wordWeight (.high::w):Int)=(wordWeight w:Int)+1 := by
    simp [wordWeight,bitWeight]
    omega
  have hpow : (wordWeight w:Int)<2^wordWeight w := by
    exact_mod_cast Nat.lt_two_pow_self (n:=wordWeight w)
  have hc : 0<(2:Int)^highCount w := Int.pow_pos (by decide)
  omega

private theorem intpowmono {a b : Int} (ha : 0≤a) (hab : a≤b) (e : Nat) :
    a^e≤b^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha)
      (Int.mul_le_mul_of_nonneg_left hab (Int.pow_nonneg (by omega)))

private theorem intpowexpmono {a : Int} (ha : 1≤a) {e E : Nat} (he : e≤E) :
    a^e≤a^E := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [Int.pow_add]
  have h : 1≤a^d := by
    have := intpowmono (a:=1) (b:=a) (by decide) ha d
    simpa only [Int.one_pow] using this
  have hh := Int.mul_le_mul_of_nonneg_left h (Int.pow_nonneg (by omega : 0≤a) (m:=e))
  simpa using hh

/-- All exceptional long histories must lie beyond a huge parameter
floor, even before imposing higher-order predecessor constraints. -/
theorem parametric_parameter_floor {k e : Nat} {q : Int}
    (hq : 39≤q) (he : 12*q<(e:Int)) (hpow : q^e<88*((k:Int)+1)) :
    2^2470<k+1 := by
  have he' : 469≤e := by omega
  have hh := intpowmono (a:=39) (b:=q) (by decide) hq 469
  have hh' := intpowexpmono (a:=q) (by omega) he'
  have hc : (88:Int)*2^2470<39^469 := by decide
  have hk : (2:Int)^2470<(k:Int)+1 := by omega
  exact_mod_cast hk

/-- Source-root parametric theorem. All arbitrary alternating tails in
the separated region are captured by these two exact exponential
families, with a large unconditional lower parameter floor. -/
theorem long_root_parametric {k j h z c a d A D r : Nat} {v : List Letter}
    (hr : Root z c) (hc : c=1∨c=2) (h0 : HighBlock h z c a d)
    (hs : Guarded (List.replicate r .far++v) a d A D)
    (hv0 : ∃ w, v=.high::w) (hv1 : ∃ w, v=w++[.high])
    (hb : 2≤wordWeight v) (hj : k+1≤2^j)
    (hbig : longCut (wordWeight v) ((24*k+21)/(wordWeight v+2*r)) j+
      longExp (wordWeight v) ((24*k+21)/(wordWeight v+2*r))+2≤wordWeight v+2*r)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D) (hhi : D≤3*A+1) (hphase : (D-A)%2=1) :
    let b := wordWeight v
    let n := b+2*r
    let m := 24*k+21
    let q := (coeffs v).q
    let f := (coeffs v).offset
    b%2=0 ∧ highCount v%6=4 ∧ 6≤b ∧ 39≤q ∧
    2^2470<k+1 ∧ 2^b≤2*(j+10) ∧
    ∃ e : Nat, 12*q<(e:Int) ∧ e≤j+10 ∧ q^e<88*((k:Int)+1) ∧
      ((c=2 ∧ h=m ∧ n*e=24*k+20 ∧ q^e%7=4 ∧
        14*(r:Int)*((e:Int)-12*q)=8*(16+35*q)*q^e-7*(b:Int)*(e:Int)-36-28*f) ∨
       (c=1 ∧ h=m+1 ∧ n*e=24*k+22 ∧ q^e%7=2 ∧
        14*(r:Int)*((e:Int)-12*q)=16*(2+7*q)*q^e-7*(b:Int)*(e:Int)-22-28*f)) := by
  let b := wordWeight v
  let n := b+2*r
  let m := 24*k+21
  let t := m/n
  let s := m%n
  let q := (coeffs v).q
  let f := (coeffs v).offset
  let T : Int := 42*(k:Int)+44+7*f
  obtain ⟨hb2,hqt,htj,hbj,hdiv,hcase⟩ :=
    long_root_extremal hr hc h0 hs hv0 hv1 hb hj hbig ht hlo hhi hphase
  change t<j+10 at htj
  have hcap : 7*(A+D+5)<64*2^m := by dsimp [m]; omega
  have hrl := far_length_bound hs hcap
  have ⟨hr2,_,_⟩ := separated_length_bounds hb hrl hbig
  have hbq := weight_le_complement hv0
  have hq : 2≤q := by dsimp [q]; omega
  obtain ⟨w,hv⟩ := hv0
  have hf := (high_head_bounds w).2.2.2.2.2
  rw [←hv] at hf
  have hm : n*t+s=m := Nat.div_add_mod m n
  have hcases :
      (c=2 ∧ h=m ∧ s=1 ∧ 1≤t ∧ 2*(16+35*q)*q^t+42*(r:Int)*q=T) ∨
      (c=1 ∧ h=m+1 ∧ s+1=n ∧ 4*(2+7*q)*q^(t+1)+42*(r:Int)*q=T) := hcase
  rcases hcases with ⟨hc2,hh,hs1,ht1,heq⟩|⟨hc1,hh,hs1,heq⟩
  · have hm' : n*t=24*k+20 := by dsimp [m] at hm; omega
    obtain ⟨he,hrr,hpow,hmod⟩ := parametric_five hq hbq hf (by omega : 0<r) ht1 hm' heq
    have ⟨hH,hb6⟩ := parametric_word_filters hb hb2 hdiv (Or.inl hmod)
    have hq39 := tail_large_complement ⟨w,hv⟩ hb6 hH
    have hfloor := parametric_parameter_floor hq39 he hpow
    exact ⟨hb2,hH,hb6,hq39,hfloor,hbj,t,he,Nat.le_of_lt htj,hpow,
      Or.inl ⟨hc2,hh,hm',hmod,hrr⟩⟩
  · have hm' : n*(t+1)=24*k+22 := by rw [Nat.mul_add,Nat.mul_one]; dsimp [m] at hm; omega
    obtain ⟨he,hrr,hpow,hmod⟩ := parametric_eight hq hbq hf (by omega : 0<r) (Nat.succ_pos t) hm' heq
    have ⟨hH,hb6⟩ := parametric_word_filters hb hb2 hdiv (Or.inr hmod)
    have hq39 := tail_large_complement ⟨w,hv⟩ hb6 hH
    have hfloor := parametric_parameter_floor hq39 he hpow
    exact ⟨hb2,hH,hb6,hq39,hfloor,hbj,t+1,he,htj,hpow,
      Or.inr ⟨hc1,hh,hm',hmod,hrr⟩⟩

#print axioms high_head_min_complement
#print axioms parametric_parameter_floor
#print axioms long_root_parametric
end BB6.Agent2F321LongTail
