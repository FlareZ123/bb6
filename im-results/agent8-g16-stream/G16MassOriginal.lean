import G16AllOriginal
import G16MassFinite

namespace G16MassOriginal
open Agent27.G16 G16MassRoot G16MassFinite

/-- All sixteen literal source machines are covered at every bound
provided the elementary virgin mass word avoids a first six. -/
theorem covers_of_first_six (B : Nat)
    (h : ∀ k d,sixAvoid d (rootPrefix k)) : G16AllOriginal.Covers B :=
  G16AllOriginal.covers_of_powerAvoidance B
    (global_safe_iff_power_avoidance.mp (global_safe_iff_first_six.mpr h))

/-- A single finite checker parameter suffices; no universal depth index
remains in the source-facing coverage hypothesis. -/
theorem covers_of_checkSix (B : Nat)
    (h : ∀ k,checkSix ((118+64*k)/3) (rootPrefix k)=true) :
    G16AllOriginal.Covers B :=
  G16AllOriginal.covers_of_powerAvoidance B
    (global_safe_iff_power_avoidance.mp (global_safe_iff_checkSix.mpr h))

#print axioms covers_of_first_six
#print axioms covers_of_checkSix
end G16MassOriginal
