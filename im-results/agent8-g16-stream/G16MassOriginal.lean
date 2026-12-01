import G16AllOriginal
import G16MassRoot

namespace G16MassOriginal
open Agent27.G16 G16MassRoot

/-- All sixteen literal source machines are covered at every bound
provided the elementary virgin mass word avoids a first six. -/
theorem covers_of_first_six (B : Nat)
    (h : ∀ k d,sixAvoid d (rootPrefix k)) : G16AllOriginal.Covers B :=
  G16AllOriginal.covers_of_powerAvoidance B
    (global_safe_iff_power_avoidance.mp (global_safe_iff_first_six.mpr h))

#print axioms covers_of_first_six
end G16MassOriginal
