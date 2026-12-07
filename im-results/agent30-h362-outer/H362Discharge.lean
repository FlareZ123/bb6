import H362MixedCarry
set_option maxHeartbeats 0
namespace BB6.Agent30H362
open BB6Coverage Agent31Pump

theorem b0TwoOnes (L R : Bits) :
    run0 table 3 (B0 L (true::true::R)) =
      some (D0 (true::L) (false::R)) := rfl

theorem discharge001 (n : Nat) (L R : Bits) :
    run0 table (2*n+2) (D1 L (q n ++ false::false::true::R)) =
      some (D0 (p (n+1) ++ L) (true::R)) := by
  exact join0 (d1Sweep n L (false::false::true::R))
    (d1Zeros (p n ++ L) (true::R))

theorem dischargeTwo (n m : Nat) (L R : Bits) :
    run0 table (2*n+4*m+5)
      (D1 L (q n ++ true::(q (m+1) ++ true::R))) =
      some (D0 (true::(o m ++ false::false::(p n ++ L))) (false::R)) := by
  have h1 := d1Sweep n L (true::(q (m+1) ++ true::R))
  have h2 := d1ToB (p n ++ L) (true::(q m ++ true::R))
  have H := join0 h1 h2
  have eq := shift m (true::R)
  rw [eq] at H
  have h3 := b0Sweep m (false::false::(p n ++ L)) (true::true::R)
  have h4 := b0TwoOnes (o m ++ false::false::(p n ++ L)) R
  have J := join0 (join0 H h3) h4
  rw [show 2*n+2+4*m+3=2*n+4*m+5 by omega] at J
  exact J

#print axioms discharge001
#print axioms dischargeTwo
end BB6.Agent30H362
