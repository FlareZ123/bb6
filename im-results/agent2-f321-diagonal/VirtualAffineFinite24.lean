import VirtualAffineCheck

namespace BB6.Agent2VirtualRay
open BB6.Agent31F321Density
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Each half-open interval is checked separately to bound kernel memory.
    No native_decide or external arithmetic oracle is used. -/
private theorem checked0 : safe 128 0 1048576 (initial 0)=true := by
  decide +kernel

private theorem checked1 : safe 128 0 2097152 (initial 1048576)=true := by
  decide +kernel

private theorem checked2 : safe 128 0 3145728 (initial 2097152)=true := by
  decide +kernel

private theorem checked3 : safe 128 0 4194304 (initial 3145728)=true := by
  decide +kernel

private theorem checked4 : safe 128 0 5242880 (initial 4194304)=true := by
  decide +kernel

private theorem checked5 : safe 128 0 6291456 (initial 5242880)=true := by
  decide +kernel

private theorem checked6 : safe 128 0 7340032 (initial 6291456)=true := by
  decide +kernel

private theorem checked7 : safe 128 0 8388608 (initial 7340032)=true := by
  decide +kernel

private theorem checked8 : safe 128 0 9437184 (initial 8388608)=true := by
  decide +kernel

private theorem checked9 : safe 128 0 10485760 (initial 9437184)=true := by
  decide +kernel

private theorem checked10 : safe 128 0 11534336 (initial 10485760)=true := by
  decide +kernel

private theorem checked11 : safe 128 0 12582912 (initial 11534336)=true := by
  decide +kernel

private theorem checked12 : safe 128 0 13631488 (initial 12582912)=true := by
  decide +kernel

private theorem checked13 : safe 128 0 14680064 (initial 13631488)=true := by
  decide +kernel

private theorem checked14 : safe 128 0 15728640 (initial 14680064)=true := by
  decide +kernel

private theorem checked15 : safe 128 0 16777216 (initial 15728640)=true := by
  decide +kernel

theorem first2pow24_farOne_unreachable {k A t : Nat} (hk : k<16777216)
    (hA : 7*A+42*k+58=2^(24*k+25)) :
    ¬ CounterReach 1 1 t A (3*A+1) := by
  by_cases h0 : k<1048576
  · exact interval_farOne_unreachable checked0 (by omega) h0 hA
  by_cases h1 : k<2097152
  · exact interval_farOne_unreachable checked1 (by omega) h1 hA
  by_cases h2 : k<3145728
  · exact interval_farOne_unreachable checked2 (by omega) h2 hA
  by_cases h3 : k<4194304
  · exact interval_farOne_unreachable checked3 (by omega) h3 hA
  by_cases h4 : k<5242880
  · exact interval_farOne_unreachable checked4 (by omega) h4 hA
  by_cases h5 : k<6291456
  · exact interval_farOne_unreachable checked5 (by omega) h5 hA
  by_cases h6 : k<7340032
  · exact interval_farOne_unreachable checked6 (by omega) h6 hA
  by_cases h7 : k<8388608
  · exact interval_farOne_unreachable checked7 (by omega) h7 hA
  by_cases h8 : k<9437184
  · exact interval_farOne_unreachable checked8 (by omega) h8 hA
  by_cases h9 : k<10485760
  · exact interval_farOne_unreachable checked9 (by omega) h9 hA
  by_cases h10 : k<11534336
  · exact interval_farOne_unreachable checked10 (by omega) h10 hA
  by_cases h11 : k<12582912
  · exact interval_farOne_unreachable checked11 (by omega) h11 hA
  by_cases h12 : k<13631488
  · exact interval_farOne_unreachable checked12 (by omega) h12 hA
  by_cases h13 : k<14680064
  · exact interval_farOne_unreachable checked13 (by omega) h13 hA
  by_cases h14 : k<15728640
  · exact interval_farOne_unreachable checked14 (by omega) h14 hA
  exact interval_farOne_unreachable checked15 (by omega) hk hA

#print axioms first2pow24_farOne_unreachable
end BB6.Agent2VirtualRay
