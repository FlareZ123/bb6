import CarryStream

namespace Agent27.G16.FixedDepth

def altOrbit (root : List Nat) : Nat → List Nat
  | 0 => root
  | n+1 => sourceStep (altOrbit root n)

/-- A different root of the same total mass 19 can hit: mass alone cannot
    supply a G16 induction. The true G16 root is [9,10], not this pair. -/
theorem equal_mass_root_hit :
    ([5,14] : List Nat).sum=19 ∧
    sourceTopP (altOrbit [5,14] 9)=some 30 := by decide

theorem second_equal_mass_root_hit :
    ([14,5] : List Nat).sum=19 ∧
    sourceTopP (altOrbit [14,5] 1)=some 14 := by decide

end Agent27.G16.FixedDepth
#print axioms Agent27.G16.FixedDepth.equal_mass_root_hit
#print axioms Agent27.G16.FixedDepth.second_equal_mass_root_hit
