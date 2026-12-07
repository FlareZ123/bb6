import ArbitraryFar
import ArbitraryLeadingArithmetic

set_option maxHeartbeats 150000
namespace BB6.Agent2F321ArbitraryLeading
open BB6.Agent31F321ArbitraryFar

/-- At the low leading scale, two initial consecutive Far letters
cannot occur in an epoch with subexponential Far count. This is
independent of how many later Far/High alternations occur. -/
theorem arbitrary_low_first_high {k j a d A D : Nat}
    (hs : Packets j a d A D) (hj : 2≤j)
    (hw : d+3≤4*2^(24*k+21))
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D) (hcap : 7*(A+D+5)<64*2^(24*k+21))
    (hbudget : 4*((24*k+27)*j)≤2^(24*k+21)) :
    (d-3*a)+2≤4*a+6 := by
  obtain ⟨hf,hcase⟩ := packets_first hs (by omega)
  rcases hcase with hh | hh | ⟨hA,hD⟩
  · exact hh
  · have hupper := packet_upper (m:=24*k+21) hs hcap
    have hc := low_leading_cost hw hh ht hlo (by simpa [show 24*k+21+6=24*k+27 by omega] using hupper)
    omega
  · have hrank := packet_rank hs
    omega

/-- At the high leading scale, if at least two Far packets occur,
the first two Far letters must be consecutive. No Far-count bound. -/
theorem arbitrary_high_first_far {k j a d A D : Nat}
    (hs : Packets j a d A D) (hj : 2≤j)
    (hw : 8*2^(24*k+21)≤d+3)
    (hcap : 7*(A+D+5)<64*2^(24*k+21)) :
    3*(4*a+6)+3≤d-3*a := by
  obtain ⟨hf,hcase⟩ := packets_first hs (by omega)
  have hrank := packet_rank hs
  rcases hcase with hh | hh | ⟨hA,hD⟩
  · exact False.elim (high_leading_no_high hw hf hcap (by omega) hh)
  · exact hh
  · omega

/-- Source-boundary form, holding for either Middle reset phase.
The upper and lower Middle guards establish the rank cap automatically. -/
theorem arbitrary_leading_partition {k j a d A D : Nat}
    (hs : Packets j a d A D) (hj : 2≤j)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A<D) (hhi : D<3*A+1) :
    (d+3≤4*2^(24*k+21) →
      4*((24*k+27)*j)≤2^(24*k+21) → (d-3*a)+2≤4*a+6) ∧
    (8*2^(24*k+21)≤d+3 → 3*(4*a+6)+3≤d-3*a) := by
  have hcap : 7*(A+D+5)<64*2^(24*k+21) := by omega
  exact ⟨fun hw hb => arbitrary_low_first_high hs hj hw ht (by omega) hcap hb,
    fun hw => arbitrary_high_first_far hs hj hw hcap⟩

#print axioms arbitrary_low_first_high
#print axioms arbitrary_high_first_far
#print axioms arbitrary_leading_partition
end BB6.Agent2F321ArbitraryLeading
