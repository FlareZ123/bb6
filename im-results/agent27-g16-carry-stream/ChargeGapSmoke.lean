import ChargeRope
open Agent27.G16.ChargeRope Agent27.G16.ChargeGrowth G16MassWords G16MassRope G16RopeKernel G16MassRoot G16MassLengthCert G16MassPeriodicCert
namespace G16ChargeGapGen
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def w0 : Word := none
def t1 : Tail := .lit [18,75]
def w1 : Word := some (25, t1)
def t2 : Tail := .lit []
def w2 : Word := some (64, t2)
def t3 : Tail := .lit [64]
def w3 : Word := some (64, t3)
def t4 : Tail := .lit [18,75,64,64]
def w4 : Word := some (25, t4)
theorem rep0 : RepeatCert w0 0 := .zero
theorem rep1 : RepeatCert w2 1 := .one
theorem rep2 : RepeatCert w3 2 := RepeatCert.join rep1 rep1 rfl (by decide)
theorem rootA : RootCert w4 2 := RootCert.intro rep2 rfl

def t5 : Tail := .lit [46,55]
def w5 : Word := some (28, t5)

theorem ev1 : Checked w4 0 60 57 w5 := Checked.intro rfl

def t6 : Tail := .lit [72]
def w6 : Word := some (15, t6)

theorem ev2 : Checked w5 0 42 0 w6 := Checked.intro rfl

theorem ev3 : Checked w6 0 42 45 w0 := Checked.intro rfl

theorem tailDone : SingleCharge 0 w0 0 := .done
theorem tail4 : PairCharge 1 w0 53 0 81 := PairCharge.odd (checked_nil 0) (by decide) (by decide) tailDone rfl rfl
theorem tail3 : PairCharge 2 w0 106 0 215 := PairCharge.even (checked_nil 0) (by decide) (by decide) tail4 rfl rfl
theorem tail2 : PairCharge 3 w6 80 132 491 := PairCharge.even ev3 (by decide) (by decide) tail3 rfl rfl
theorem tail1 : PairCharge 4 w5 118 306 1062 := PairCharge.even ev2 (by decide) (by decide) tail2 rfl rfl
theorem tail0 : PairCharge 5 w4 62 786 2185 := PairCharge.even ev1 (by decide) (by decide) tail1 rfl rfl
theorem exclude10 : ∀ j,62+rootCharge j≠2^10 := all_k_power_gap_of_pair (m := 10) rootA tail0 (by decide) (by decide)
#print axioms exclude10
theorem exclude11 : ∀ j,62+rootCharge j≠2^11 := all_k_power_gap_of_pair (m := 11) rootA tail0 (by decide) (by decide)
#print axioms exclude11
end G16ChargeGapGen
