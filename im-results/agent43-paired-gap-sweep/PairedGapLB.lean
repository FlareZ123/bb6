import PairedGapPeriodic
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- LB differs precisely at E0: a 100 prefix becomes a left recursive
    call with right continuation 110. This works over every opaque tail. -/
theorem exit_LB_100 (W U Z : List Bool) (n m : Nat) (p q : Q)
    (h : RightExit .LB B W n p U)
    (hs : ScanN .LB p U [true,true,false] m q Z) :
    RightExit .LB B ([true,false,false]++W) (3+n+m) q Z := by
  intro R
  have h1 : run .LB 3 (lc B ([true,false,false]++W) R) =
    some (lc B W ([true,true,false]++R)) := by rfl
  exact chain .LB (chain .LB h1 (h ([true,true,false]++R))) (hs R)

/-- LB negative terminal with arbitrary-length alternating suffix. -/
theorem exit_LB_100_alt (b : Nat) :
    RightExit .LB B ([true,false,false]++xs b) (8*b+17) A (true::xs (b+3)) := by
  have h := exit_B_alt .LB b
  have h1 : ScanN .LB C (xs (b+1)) [true] (4*(b+1)+5) A (true::xs (b+2)) := by
    have hh := exit_C_from_BC .LB (exit_B_alt .LB (b+1))
    rw [show 4*(b+1)+3+2=4*(b+1)+5 by omega] at hh
    exact hh
  have h2 := nscan_A1 .LB (true::xs (b+2))
  have h3 := nscan_C0 .LB (false::true::xs (b+2))
  have hs := ScanN.cat .LB (ScanN.cat .LB h1 h2) h3
  have hr := exit_LB_100 (xs b) (xs (b+1)) (true::xs (b+3)) _ _ C A h hs
  rw [show 3+(4*b+3)+(4*(b+1)+5+1+1)=8*b+17 by omega] at hr
  exact hr

/-- LB negative terminal with arbitrary separator rank and at least
    two final X's. The suffix loses exactly two X's and its old
    intervening gaps are all preserved. -/
theorem exit_LB_100_gap (a b : Nat) (gs : List Nat) :
    RightExit .LB B ([true,false,false]++sepWord a gs (b+2))
      (8*a+19+2*sepCost gs b) A (gapWord (a+5) gs b) := by
  have h := sep_right_exit .LB gs a (b+1)
  have h1 := nscan_C1 .LB (a+2) gs b
  have h2 := nscan_A1 .LB (gapWord (a+4) gs b)
  have h3 := nscan_C0 .LB (false::gapWord (a+4) gs b)
  have hs := ScanN.cat .LB (ScanN.cat .LB h1 h2) h3
  have hr := exit_LB_100 (sepWord a gs (b+2)) (sepWord (a+2) gs (b+1))
    (gapWord (a+5) gs b) _ _ C A h hs
  rw [sepCost_shift gs b 1] at hr
  rw [show 3+(4*a+(sepCost gs b+4*1))+(4*(a+2)+sepCost gs b+2+1+1)=
    8*a+19+2*sepCost gs b by omega] at hr
  exact hr

#print axioms exit_LB_100
#print axioms exit_LB_100_alt
#print axioms exit_LB_100_gap
end BB6.Agent43.PairedGapSweep
