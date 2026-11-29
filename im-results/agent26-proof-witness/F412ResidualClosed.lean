import F412F1Registry
import F412Residual1RA
import F412Residual1RE

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412ResidualClosed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412ResidualTree BB6.Agent26F412F1Registry

def known (p : PartialMachine) : Bool :=
  allTables.any (BB6.Agent26F412Tree.tableEq p)

theorem known_sound {p : PartialMachine} (h : known p = true) : p ∈ allTables := by
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  have hpq : p = q := BB6.Agent26F412Tree.tableEq_sound he
  simpa [hpq] using hq

theorem certificate (B : Nat) (hB : 24908 ≤ B)
    (p : PartialMachine) (ext : List PartialMachine) (t : ResidualTree)
    (hc : verify ext p t 5 = true) (he : ext.all known = true)
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  apply soundAt B (by omega) ext m _ p t 5 hc hm
  intro q hq hqm
  exact allTables_sound B hB q (known_sound (List.all_eq_true.mp he q hq)) m hqm

namespace Case1RA_0
-- 1RB1RD1LC0RA1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p0
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext0 BB6.Agent26F412Residual1RA.t0
    BB6.Agent26F412Residual1RA.c0.checked (by decide)
#print axioms bound
end Case1RA_0

namespace Case1RA_1
-- 1RB1RD1LC0RB1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p1
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext1 BB6.Agent26F412Residual1RA.t1
    BB6.Agent26F412Residual1RA.c1.checked (by decide)
#print axioms bound
end Case1RA_1

namespace Case1RA_2
-- 1RB1RD1LC0RC1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p2
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext2 BB6.Agent26F412Residual1RA.t2
    BB6.Agent26F412Residual1RA.c2.checked (by decide)
#print axioms bound
end Case1RA_2

namespace Case1RA_3
-- 1RB1RD1LC0RD1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p3
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext3 BB6.Agent26F412Residual1RA.t3
    BB6.Agent26F412Residual1RA.c3.checked (by decide)
#print axioms bound
end Case1RA_3

namespace Case1RA_4
-- 1RB1RD1LC0RE1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p4
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext4 BB6.Agent26F412Residual1RA.t4
    BB6.Agent26F412Residual1RA.c4.checked (by decide)
#print axioms bound
end Case1RA_4

namespace Case1RA_5
-- 1RB1RD1LC0RF1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p5
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext5 BB6.Agent26F412Residual1RA.t5
    BB6.Agent26F412Residual1RA.c5.checked (by decide)
#print axioms bound
end Case1RA_5

namespace Case1RA_6
-- 1RB1RD1LC1LA1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p6
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext6 BB6.Agent26F412Residual1RA.t6
    BB6.Agent26F412Residual1RA.c6.checked (by decide)
#print axioms bound
end Case1RA_6

namespace Case1RA_7
-- 1RB1RD1LC1LB1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p7
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext7 BB6.Agent26F412Residual1RA.t7
    BB6.Agent26F412Residual1RA.c7.checked (by decide)
#print axioms bound
end Case1RA_7

namespace Case1RA_8
-- 1RB1RD1LC1LC1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p8
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext8 BB6.Agent26F412Residual1RA.t8
    BB6.Agent26F412Residual1RA.c8.checked (by decide)
#print axioms bound
end Case1RA_8

namespace Case1RA_9
-- 1RB1RD1LC1LD1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p9
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext9 BB6.Agent26F412Residual1RA.t9
    BB6.Agent26F412Residual1RA.c9.checked (by decide)
#print axioms bound
end Case1RA_9

namespace Case1RA_10
-- 1RB1RD1LC1LE1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p10
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext10 BB6.Agent26F412Residual1RA.t10
    BB6.Agent26F412Residual1RA.c10.checked (by decide)
#print axioms bound
end Case1RA_10

namespace Case1RA_11
-- 1RB1RD1LC1LF1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p11
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext11 BB6.Agent26F412Residual1RA.t11
    BB6.Agent26F412Residual1RA.c11.checked (by decide)
#print axioms bound
end Case1RA_11

namespace Case1RA_12
-- 1RB1RD1LC1RA1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p12
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext12 BB6.Agent26F412Residual1RA.t12
    BB6.Agent26F412Residual1RA.c12.checked (by decide)
#print axioms bound
end Case1RA_12

namespace Case1RA_13
-- 1RB1RD1LC1RB1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p13
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext13 BB6.Agent26F412Residual1RA.t13
    BB6.Agent26F412Residual1RA.c13.checked (by decide)
#print axioms bound
end Case1RA_13

namespace Case1RA_14
-- 1RB1RD1LC1RC1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p14
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext14 BB6.Agent26F412Residual1RA.t14
    BB6.Agent26F412Residual1RA.c14.checked (by decide)
#print axioms bound
end Case1RA_14

namespace Case1RA_15
-- 1RB1RD1LC1RD1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p15
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext15 BB6.Agent26F412Residual1RA.t15
    BB6.Agent26F412Residual1RA.c15.checked (by decide)
#print axioms bound
end Case1RA_15

namespace Case1RA_16
-- 1RB1RD1LC1RE1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p16
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext16 BB6.Agent26F412Residual1RA.t16
    BB6.Agent26F412Residual1RA.c16.checked (by decide)
#print axioms bound
end Case1RA_16

namespace Case1RA_17
-- 1RB1RD1LC1RF1RF0LD0RE1LB1RC---0LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p17
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext17 BB6.Agent26F412Residual1RA.t17
    BB6.Agent26F412Residual1RA.c17.checked (by decide)
#print axioms bound
end Case1RA_17

namespace Case1RA_18
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0LE1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p18
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext18 BB6.Agent26F412Residual1RA.t18
    BB6.Agent26F412Residual1RA.c18.checked (by decide)
#print axioms bound
end Case1RA_18

namespace Case1RA_19
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0LF1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p19
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext19 BB6.Agent26F412Residual1RA.t19
    BB6.Agent26F412Residual1RA.c19.checked (by decide)
#print axioms bound
end Case1RA_19

namespace Case1RA_20
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RA1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p20
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext20 BB6.Agent26F412Residual1RA.t20
    BB6.Agent26F412Residual1RA.c20.checked (by decide)
#print axioms bound
end Case1RA_20

namespace Case1RA_21
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RB1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p21
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext21 BB6.Agent26F412Residual1RA.t21
    BB6.Agent26F412Residual1RA.c21.checked (by decide)
#print axioms bound
end Case1RA_21

namespace Case1RA_22
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RC1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p22
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext22 BB6.Agent26F412Residual1RA.t22
    BB6.Agent26F412Residual1RA.c22.checked (by decide)
#print axioms bound
end Case1RA_22

namespace Case1RA_23
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p23
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext23 BB6.Agent26F412Residual1RA.t23
    BB6.Agent26F412Residual1RA.c23.checked (by decide)
#print axioms bound
end Case1RA_23

namespace Case1RA_24
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RE1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p24
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext24 BB6.Agent26F412Residual1RA.t24
    BB6.Agent26F412Residual1RA.c24.checked (by decide)
#print axioms bound
end Case1RA_24

namespace Case1RA_25
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RF1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p25
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext25 BB6.Agent26F412Residual1RA.t25
    BB6.Agent26F412Residual1RA.c25.checked (by decide)
#print axioms bound
end Case1RA_25

namespace Case1RA_26
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LA1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p26
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext26 BB6.Agent26F412Residual1RA.t26
    BB6.Agent26F412Residual1RA.c26.checked (by decide)
#print axioms bound
end Case1RA_26

namespace Case1RA_27
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LB1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p27
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext27 BB6.Agent26F412Residual1RA.t27
    BB6.Agent26F412Residual1RA.c27.checked (by decide)
#print axioms bound
end Case1RA_27

namespace Case1RA_28
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LC1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p28
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext28 BB6.Agent26F412Residual1RA.t28
    BB6.Agent26F412Residual1RA.c28.checked (by decide)
#print axioms bound
end Case1RA_28

namespace Case1RA_29
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p29
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext29 BB6.Agent26F412Residual1RA.t29
    BB6.Agent26F412Residual1RA.c29.checked (by decide)
#print axioms bound
end Case1RA_29

namespace Case1RA_30
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LE1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p30
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext30 BB6.Agent26F412Residual1RA.t30
    BB6.Agent26F412Residual1RA.c30.checked (by decide)
#print axioms bound
end Case1RA_30

namespace Case1RA_31
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LF1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p31
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext31 BB6.Agent26F412Residual1RA.t31
    BB6.Agent26F412Residual1RA.c31.checked (by decide)
#print axioms bound
end Case1RA_31

namespace Case1RA_32
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RA1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p32
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext32 BB6.Agent26F412Residual1RA.t32
    BB6.Agent26F412Residual1RA.c32.checked (by decide)
#print axioms bound
end Case1RA_32

namespace Case1RA_33
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RB1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p33
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext33 BB6.Agent26F412Residual1RA.t33
    BB6.Agent26F412Residual1RA.c33.checked (by decide)
#print axioms bound
end Case1RA_33

namespace Case1RA_34
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RC1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p34
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext34 BB6.Agent26F412Residual1RA.t34
    BB6.Agent26F412Residual1RA.c34.checked (by decide)
#print axioms bound
end Case1RA_34

namespace Case1RA_35
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RD1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p35
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext35 BB6.Agent26F412Residual1RA.t35
    BB6.Agent26F412Residual1RA.c35.checked (by decide)
#print axioms bound
end Case1RA_35

namespace Case1RA_36
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RE1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p36
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext36 BB6.Agent26F412Residual1RA.t36
    BB6.Agent26F412Residual1RA.c36.checked (by decide)
#print axioms bound
end Case1RA_36

namespace Case1RA_37
-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RF1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p37
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext37 BB6.Agent26F412Residual1RA.t37
    BB6.Agent26F412Residual1RA.c37.checked (by decide)
#print axioms bound
end Case1RA_37

namespace Case1RA_38
-- 1RB1RE1LC---1RF0LD0RE1LB1RC------1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p38
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext38 BB6.Agent26F412Residual1RA.t38
    BB6.Agent26F412Residual1RA.c38.checked (by decide)
#print axioms bound
end Case1RA_38

namespace Case1RA_39
-- 1RB1RF1LC---1RF0LD0RE1LB1RC------1RA
def p : PartialMachine := BB6.Agent26F412Residual1RA.p39
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RA.ext39 BB6.Agent26F412Residual1RA.t39
    BB6.Agent26F412Residual1RA.c39.checked (by decide)
#print axioms bound
end Case1RA_39

namespace Case1RE_0
-- 1RB1RE1LC---1RF0LD0RE1LB1RC1RC1LA1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p0
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext0 BB6.Agent26F412Residual1RE.t0
    BB6.Agent26F412Residual1RE.c0.checked (by decide)
#print axioms bound
end Case1RE_0

namespace Case1RE_1
-- 1RB1RF1LC---1RF0LD0RE1LB1RC1RC1LA1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p1
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext1 BB6.Agent26F412Residual1RE.t1
    BB6.Agent26F412Residual1RE.c1.checked (by decide)
#print axioms bound
end Case1RE_1

namespace Case1RE_2
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1LB1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p2
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext2 BB6.Agent26F412Residual1RE.t2
    BB6.Agent26F412Residual1RE.c2.checked (by decide)
#print axioms bound
end Case1RE_2

namespace Case1RE_3
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1LC1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p3
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext3 BB6.Agent26F412Residual1RE.t3
    BB6.Agent26F412Residual1RE.c3.checked (by decide)
#print axioms bound
end Case1RE_3

namespace Case1RE_4
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1LD1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p4
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext4 BB6.Agent26F412Residual1RE.t4
    BB6.Agent26F412Residual1RE.c4.checked (by decide)
#print axioms bound
end Case1RE_4

namespace Case1RE_5
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1LE1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p5
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext5 BB6.Agent26F412Residual1RE.t5
    BB6.Agent26F412Residual1RE.c5.checked (by decide)
#print axioms bound
end Case1RE_5

namespace Case1RE_6
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1LF1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p6
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext6 BB6.Agent26F412Residual1RE.t6
    BB6.Agent26F412Residual1RE.c6.checked (by decide)
#print axioms bound
end Case1RE_6

namespace Case1RE_7
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1RA1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p7
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext7 BB6.Agent26F412Residual1RE.t7
    BB6.Agent26F412Residual1RE.c7.checked (by decide)
#print axioms bound
end Case1RE_7

namespace Case1RE_8
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1RB1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p8
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext8 BB6.Agent26F412Residual1RE.t8
    BB6.Agent26F412Residual1RE.c8.checked (by decide)
#print axioms bound
end Case1RE_8

namespace Case1RE_9
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1RC1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p9
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext9 BB6.Agent26F412Residual1RE.t9
    BB6.Agent26F412Residual1RE.c9.checked (by decide)
#print axioms bound
end Case1RE_9

namespace Case1RE_10
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1RD1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p10
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext10 BB6.Agent26F412Residual1RE.t10
    BB6.Agent26F412Residual1RE.c10.checked (by decide)
#print axioms bound
end Case1RE_10

namespace Case1RE_11
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1RE1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p11
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext11 BB6.Agent26F412Residual1RE.t11
    BB6.Agent26F412Residual1RE.c11.checked (by decide)
#print axioms bound
end Case1RE_11

namespace Case1RE_12
-- 1RB---1LC---1RF0LD0RE1LB1RC1RC1RF1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p12
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext12 BB6.Agent26F412Residual1RE.t12
    BB6.Agent26F412Residual1RE.c12.checked (by decide)
#print axioms bound
end Case1RE_12

namespace Case1RE_13
-- 1RB---1LC---1RF0LD0RE1LB1RC1RD---1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p13
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext13 BB6.Agent26F412Residual1RE.t13
    BB6.Agent26F412Residual1RE.c13.checked (by decide)
#print axioms bound
end Case1RE_13

namespace Case1RE_14
-- 1RB---1LC---1RF0LD0RE1LB1RC1RE---1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p14
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext14 BB6.Agent26F412Residual1RE.t14
    BB6.Agent26F412Residual1RE.c14.checked (by decide)
#print axioms bound
end Case1RE_14

namespace Case1RE_15
-- 1RB---1LC---1RF0LD0RE1LB1RC1RF---1RE
def p : PartialMachine := BB6.Agent26F412Residual1RE.p15
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  certificate B hB p BB6.Agent26F412Residual1RE.ext15 BB6.Agent26F412Residual1RE.t15
    BB6.Agent26F412Residual1RE.c15.checked (by decide)
#print axioms bound
end Case1RE_15

end BB6.Agent26F412ResidualClosed
