import TerminalLongSource
set_option maxRecDepth 10000
set_option exponentiation.threshold 3000
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent2F321DirectMiddleEntry

private theorem scale_mod3 (g : Nat) : (2:Int)^(2*g)%3=1 := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [show 2*(g+1)=2*g+2 by omega,Int.pow_add,Int.mul_emod,ih]
    decide

theorem terminal_word_filters {v : List Letter} {k g : Nat} {L : Int}
    (hv0 : ∃ w, v=.high::w) (hb2 : wordWeight v%2=0)
    (hL : (2:Int)^(2*g)*L=42*(k:Int)+44)
    (hdiv : (coeffs v).q∣L+7*(coeffs v).offset) :
    highCount v%6=4 ∧ 4≤wordWeight v ∧ 15≤(coeffs v).q := by
  have ⟨hweight,hcost⟩ := word_counts v
  obtain ⟨hpar,hq3,hf3⟩ := word_mod_invariant v
  have hS2 : (coeffs v).cost%2=0 := by omega
  have hq30 : (coeffs v).q%3=0 := by omega
  have hmod := congrArg (fun x : Int => x%3) hL
  rw [Int.mul_emod,scale_mod3] at hmod
  simp only [Int.one_mul] at hmod
  have hL3 : L%3=2 := by omega
  have hd3 : (3:Int)∣L+7*(coeffs v).offset :=
    Int.dvd_trans (Int.dvd_iff_emod_eq_zero.mpr hq30) hdiv
  have hz := Int.emod_eq_zero_of_dvd hd3
  have hH : highCount v%6=4 := by omega
  have hW : 4≤wordWeight v := by omega
  obtain ⟨w,rfl⟩ := hv0
  have hh := high_head_min_complement w
  have hW' : 3≤wordWeight w := by change 4≤1+wordWeight w at hW; omega
  have hC : 3≤highCount w := by simp [highCount] at hH; omega
  have h2 : (2:Int)^3≤2^wordWeight w := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hW'
  have h3 : (2:Int)^3≤2^highCount w := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hC
  change 8≤(2:Int)^wordWeight w at h2
  change 8≤(2:Int)^highCount w at h3
  exact ⟨hH,hW,by omega⟩

private theorem intpowmono' {a b : Int} (ha : 0≤a) (hab : a≤b) (e : Nat) :
    a^e≤b^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha)
      (Int.mul_le_mul_of_nonneg_left hab (Int.pow_nonneg (m:=e) (show 0≤b by omega)))

private theorem intpowexpmono' {a : Int} (ha : 1≤a) {e E : Nat} (he : e≤E) :
    a^e≤a^E := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [Int.pow_add]
  have h : 1≤a^d := by
    have := intpowmono' (a:=1) (b:=a) (by decide) ha d
    simpa only [Int.one_pow] using this
  have hp : 0≤a^e := Int.pow_nonneg (by omega : 0≤a)
  have hh := Int.mul_le_mul_of_nonneg_left h hp
  simpa using hh

theorem terminal_parameter_floor {k g e : Nat} {q : Int}
    (hg : 1≤g) (hq : 15≤q) (he : 12*2^(2*g)*q<(e:Int))
    (hpow : 2^(2*g)*q^e<42*(k:Int)+44) :
    2^2813<k+1 := by
  have hG : (4:Int)≤2^(2*g) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (show 2≤2*g by omega)
  have he' : 721≤e := by
    have hh := Int.mul_le_mul_of_nonneg_right hG (show 0≤q by omega)
    rw [show 12*(2:Int)^(2*g)*q=12*((2:Int)^(2*g)*q) by ac_rfl] at he
    omega
  have hh := intpowmono' (a:=15) (b:=q) (by decide) hq 721
  have hh' := intpowexpmono' (a:=q) (by omega) he'
  have hGG := Int.mul_le_mul_of_nonneg_right hG (show 0≤q^e from Int.pow_nonneg (by omega))
  have hc : (44:Int)*2^2813<4*15^721 := by decide
  have hk : (2:Int)^2813<(k:Int)+1 := by omega
  exact_mod_cast hk

theorem terminal_source_floor {k j h z c a d A D r g : Nat} {v : List Letter}
    (hr : Root z c) (hc : c=1∨c=2) (h0 : HighBlock h z c a d)
    (hs : Guarded ((List.replicate r .far++v)++List.replicate g .far) a d A D)
    (hv0 : ∃ w, v=.high::w) (hv1 : ∃ w, v=w++[.high])
    (hb : 2≤wordWeight v) (hg : 1≤g) (hj : k+1≤2^j)
    (hbig : scaledCut (wordWeight v) ((24*k+21-2*g)/(wordWeight v+2*r)) j g+
      scaledExp (wordWeight v) ((24*k+21-2*g)/(wordWeight v+2*r)) g+2≤wordWeight v+2*r)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D) (hhi : D≤3*A+1) (hphase : (D-A)%2=1) :
    highCount v%6=4 ∧ 4≤wordWeight v ∧ 15≤(coeffs v).q ∧ 2^2813<k+1 := by
  obtain ⟨hb2,hqt,hej,hbe,heG,hqG,hd1,hd2,hdlt,hne,hMg,C,L,u,hC,hL0,hL,hu0,hu2,hu8,hu,huq,hrr⟩ :=
    terminal_source_parametric hr hc h0 hs hv0 hv1 hb hg hj hbig ht hlo hhi hphase
  have hdiv : (coeffs v).q∣L+7*(coeffs v).offset := ⟨_,huq.symm⟩
  obtain ⟨hH,hW,hq⟩ := terminal_word_filters hv0 hb2 hL hdiv
  exact ⟨hH,hW,hq,terminal_parameter_floor hg hq heG hqG⟩

#print axioms terminal_word_filters
#print axioms terminal_parameter_floor
#print axioms terminal_source_floor
end BB6.Agent2F321LongTail
