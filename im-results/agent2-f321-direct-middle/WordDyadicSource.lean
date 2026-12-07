import WordAffineSource
import WordDyadic
namespace BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent31F321Density

def wordLow (v : List Letter) (k c h t n : Nat) : Nat :=
  (lowInverse (coeffs v).p
    (((42*k+44:Nat):Int)/2^(2*t)+7*(coeffs v).p*((c:Int)+3+(h:Int))+7*(coeffs v).offset) n).toNat

theorem small_target (k : Nat) : 42*k+44<2^(24*k+21) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 24*(k+1)+21=24*k+21+24 by omega,Nat.pow_add,
      show (2:Nat)^24=16777216 by decide]
    omega

private theorem target_cast (k : Nat) : ((42*k+44:Nat):Int)<(2:Int)^(24*k+21) := by
  exact_mod_cast small_target k

theorem source_far_tail_log {v : List Letter} {k r c h a d A D C t : Nat}
    (h0 : HighBlock h r c a d) (hs : Guarded (v++List.replicate t .far) a d A D)
    (hw : d+3=C*2^(24*k+21))
    (ht : 7*A+42*k+58=16*2^(24*k+21)) :
    2*t≤(42*k+44).log2 := by
  have he := source_word_equation h0 hs hw ht
  simp only [Int.natCast_pow] at he
  apply far_tail_log (L:=42*k+44) (by omega) (target_cast k)
  simpa [Int.natCast_add,Int.natCast_mul] using he

theorem source_word_window {v : List Letter} {k r c h a d A D C t n : Nat}
    (hv : v=[] ∨ ∃ u, v=u++[.high])
    (h0 : HighBlock h r c a d) (hs : Guarded (v++List.replicate t .far) a d A D)
    (hw : d+3=C*2^(24*k+21))
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hn : n+2*t≤24*k+21) :
    2^n∣7*(r+2)+wordLow v k c h t n := by
  let K := ((42*k+44:Nat):Int)/2^(2*t)+7*(coeffs v).p*((c:Int)+3+(h:Int))+7*(coeffs v).offset
  have ⟨hl,_,hcong⟩ := lowInverse_spec (K:=K) (core_odd hv) n
  have he := source_word_equation h0 hs hw ht
  simp only [Int.natCast_pow] at he
  have he' : let w := v++List.replicate t .far
      7*(coeffs w).p*((r:Int)+2)+(((42*k+44:Nat):Int)+7*(coeffs w).p*((c:Int)+3+(h:Int))+7*(coeffs w).offset)=
        (16+7*((coeffs w).p+(coeffs w).q)*(C:Int))*2^(24*k+21) := by
    simpa [Int.natCast_add,Int.natCast_mul] using he
  have hd := core_window hv (by omega : 0<((42*k+44:Nat):Int)) (target_cast k) he' hn hcong
  have hh : (wordLow v k c h t n : Int)=lowInverse (coeffs v).p K n := Int.toNat_of_nonneg hl
  have hd' : ((2^n:Nat):Int)∣((7*(r+2)+wordLow v k c h t n:Nat):Int) := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,hh]
    exact hd
  exact Int.natCast_dvd_natCast.mp hd'

#print axioms source_far_tail_log
#print axioms source_word_window
end BB6.Agent2F321WordAffine
