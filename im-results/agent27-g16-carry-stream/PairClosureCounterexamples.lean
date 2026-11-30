import CarryStream

namespace Agent27.G16.PeriodicPair

-- Pure driver of grouped mass 128 (carry c=124, no additions).
-- It has an empty next-gate candidate set for every prepared pair.
-- Yet its growing suffix can hit after a safe odd birth, without
-- a geometric chain. These are literal source arithmetic transitions.
theorem mass128_first :
    drive (.carry 124) [10,7] = ([68,40,37], some 73) := by decide

theorem mass128_second :
    drive (.carry 124) [68,40,37] = ([97,71,105], none) := by decide

theorem mass128_third :
    drive (.carry 124) [97,71,105] = ([114,182,105], none) := by decide

theorem mass128_hit :
    (drive (.carry 124) [114,182,105]).2 = some 254 := by decide

theorem mass65_first :
    drive (.carry 61) [66,63] = ([67,127], none) := by decide

theorem mass65_second :
    drive (.carry 61) [67,127] = ([65,96,48,24,12,6,3,4,1], some 190) := by decide

theorem mass65_hit :
    (drive (.carry 61) [65,96,48,24,12,6,3,4,1]).2 = some 6 := by decide

end Agent27.G16.PeriodicPair

#print axioms Agent27.G16.PeriodicPair.mass128_hit
#print axioms Agent27.G16.PeriodicPair.mass65_hit
