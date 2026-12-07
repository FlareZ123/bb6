import LongTailSource
import EvenLongObstruction
import DualTailSource
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent31F321Density

/-- Strengthen the small phase-one signature: a large 6 mod8 shifted
anchor would have an Equal predecessor b=b with b divisible by 4.
That predecessor has neither a High nor a Far parent, and is not
a small reset or the seed. -/
private theorem root_diag_not_four {a d : Nat} (hr : Root a d)
    (he : a=d) (ha : a%4=0) (hl : 1<a) : False := by
  cases hr with
  | seed => omega
  | @step x y A D hroot hm =>
    cases hm <;> omega

theorem root_one_not_six_mod8 {A : Nat} (hr : ShiftRoot A 1)
    (hlarge : 8<A) : A%8≠6 := by
  intro h6
  have hA := hr.1
  obtain ⟨b,hb,hout⟩ := root_one_two_mod4_equal hr.2 rfl (by omega)
  have h4 : b%4=0 := by omega
  have hb' : 1<b := by omega
  exact root_diag_not_four hb rfl h4 hb'

/-- The arithmetic large-q alternative is impossible for every
authentic even-tail feeder. The exclusion uses only exact balances
and two generations of the root signature, with no finite-k scan. -/
theorem even_long_root_impossible {k A c T e h r b j : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b)
    (hr : ShiftRoot A c) (hb2 : b%2=0) (hj : k+1≤2^j)
    (hbig : tailCut b ((24*k+21)/(b+2*r)) j+
      tailExp b ((24*k+21)/(b+2*r))+2≤b+2*r) : False := by
  obtain ⟨C,hC,hbM,hrM,hm⟩ := source_tail_congruence ht hs hj
  obtain ⟨hb6,hres⟩ := even_long_tail_residue (by have := hs.2.2.2.1; omega)
    hb2 hs.2.2.1 hbM hrM hC hj hbig hm
  have hb3 : 3≤b := by omega
  have hmod := long_tail_mod8 ht hs hb3
  obtain ⟨_,hfloor,_⟩ := anchor_low ht hs
  have hm4 : 4≤M k := by unfold M; omega
  have hp : 16≤2^M k := Nat.pow_le_pow_right (by decide : 0<2) hm4
  have hlarge : 8<A := by omega
  rcases long_tail_root ht hs hr hb3 with ⟨hc,hh,hpar,_⟩|⟨hc,hh,hpar,_⟩|⟨hc,hh,hpar,h4⟩
  · omega
  · have hA6 : A%8=6 := by
      unfold anchorLow at hmod
      unfold M at hh
      omega
    exact root_one_not_six_mod8 (hc ▸ hr) hlarge hA6
  · unfold anchorLow at hmod h4
    unfold M at hh
    omega

/-- No authentic H^h F^r H^b M feeder can occupy the separated long
region, for either parity of b. This removes the exceptional
divisibility branch from the general arithmetic bound. -/
theorem root_tail_short {k A c T e h r b j : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b)
    (hr : ShiftRoot A c) (hj : k+1≤2^j) :
    b+2*r<tailCut b ((24*k+21)/(b+2*r)) j+
      tailExp b ((24*k+21)/(b+2*r))+2 := by
  by_cases hb : b%2=0
  · by_cases hbig : tailCut b ((24*k+21)/(b+2*r)) j+
      tailExp b ((24*k+21)/(b+2*r))+2≤b+2*r
    · exact False.elim (even_long_root_impossible ht hs hr hb hj hbig)
    · omega
  · have hr1 := (odd_tail_single_far ht hs hr (by omega)).2.2
    unfold tailCut tailExp
    omega

/-- Unconditional quadratic restriction on both run lengths of every
authentic alternating feeder of this shape. -/
theorem root_tail_quadratic_windows {k A c T e h r b j : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b)
    (hr : ShiftRoot A c) (hj : k+1≤2^j) :
    let q := b+2*r
    let m := 24*k+21
    (q*q<2*b*m+(3*b+15)*q ∨ q*q<b*m+(2*b+j+18)*q) ∧
      b*b<2*r*m+(2*r+j+17)*b := by
  have hshort := root_tail_short ht hs hr hj
  exact ⟨short_tail_quadratic (by have := hs.2.2.1; omega) hshort,
    source_dual_tail_quadratic ht hs hj⟩

#print axioms root_one_not_six_mod8
#print axioms even_long_root_impossible
#print axioms root_tail_short
#print axioms root_tail_quadratic_windows
end BB6.Agent2F321AlternatingBudget
