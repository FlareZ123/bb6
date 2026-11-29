import F412ResidualTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412Residual1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412ResidualTree

structure RootCert where
  parent : PartialMachine
  external : List PartialMachine
  tree : ResidualTree
  checked : verify external parent tree 5 = true

-- 1RB1RD1LC0RA1RF0LD0RE1LB1RC---0LD1RA
def p0 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨false,true,0⟩)) (5,false) (some ⟨false,false,3⟩)
def ext0 : List PartialMachine := []
def t0 : ResidualTree := .cycle 10 7 true (0)
def c0 : RootCert := ⟨p0, ext0, t0, by decide⟩

-- 1RB1RD1LC0RB1RF0LD0RE1LB1RC---0LD1RA
def p1 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨false,true,1⟩)) (5,false) (some ⟨false,false,3⟩)
def ext1 : List PartialMachine := []
def t1 : ResidualTree := .cycle 7 20 true (-2)
def c1 : RootCert := ⟨p1, ext1, t1, by decide⟩

-- 1RB1RD1LC0RC1RF0LD0RE1LB1RC---0LD1RA
def p2 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨false,true,2⟩)) (5,false) (some ⟨false,false,3⟩)
def ext2 : List PartialMachine := []
def t2 : ResidualTree := .cycle 11 7 true (1)
def c2 : RootCert := ⟨p2, ext2, t2, by decide⟩

-- 1RB1RD1LC0RD1RF0LD0RE1LB1RC---0LD1RA
def p3 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨false,true,3⟩)) (5,false) (some ⟨false,false,3⟩)
def ext3 : List PartialMachine := []
def t3 : ResidualTree := .cycle 6 11 true (-2)
def c3 : RootCert := ⟨p3, ext3, t3, by decide⟩

-- 1RB1RD1LC0RE1RF0LD0RE1LB1RC---0LD1RA
def p4 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨false,true,4⟩)) (5,false) (some ⟨false,false,3⟩)
def ext4 : List PartialMachine := []
def t4 : ResidualTree := .last 17 (4,true)
def c4 : RootCert := ⟨p4, ext4, t4, by decide⟩

-- 1RB1RD1LC0RF1RF0LD0RE1LB1RC---0LD1RA
def p5 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨false,true,5⟩)) (5,false) (some ⟨false,false,3⟩)
def ext5 : List PartialMachine := []
def t5 : ResidualTree := .last 27 (4,true)
def c5 : RootCert := ⟨p5, ext5, t5, by decide⟩

-- 1RB1RD1LC1LA1RF0LD0RE1LB1RC---0LD1RA
def p6 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,false,0⟩)) (5,false) (some ⟨false,false,3⟩)
def ext6 : List PartialMachine := []
def t6 : ResidualTree := .cycle 27 5 false (-1)
def c6 : RootCert := ⟨p6, ext6, t6, by decide⟩

-- 1RB1RD1LC1LB1RF0LD0RE1LB1RC---0LD1RA
def p7 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,false,1⟩)) (5,false) (some ⟨false,false,3⟩)
def ext7 : List PartialMachine := []
def t7 : ResidualTree := .cycle 20 8 false (-1)
def c7 : RootCert := ⟨p7, ext7, t7, by decide⟩

-- 1RB1RD1LC1LC1RF0LD0RE1LB1RC---0LD1RA
def p8 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,false,2⟩)) (5,false) (some ⟨false,false,3⟩)
def ext8 : List PartialMachine := []
def t8 : ResidualTree := .cycle 8 9 true (-2)
def c8 : RootCert := ⟨p8, ext8, t8, by decide⟩

-- 1RB1RD1LC1LD1RF0LD0RE1LB1RC---0LD1RA
def p9 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,false,3⟩)) (5,false) (some ⟨false,false,3⟩)
def ext9 : List PartialMachine := []
def t9 : ResidualTree := .last 18 (4,true)
def c9 : RootCert := ⟨p9, ext9, t9, by decide⟩

-- 1RB1RD1LC1LE1RF0LD0RE1LB1RC---0LD1RA
def p10 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,false,4⟩)) (5,false) (some ⟨false,false,3⟩)
def ext10 : List PartialMachine := []
def t10 : ResidualTree := .last 21 (4,true)
def c10 : RootCert := ⟨p10, ext10, t10, by decide⟩

-- 1RB1RD1LC1LF1RF0LD0RE1LB1RC---0LD1RA
def p11 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,false,5⟩)) (5,false) (some ⟨false,false,3⟩)
def ext11 : List PartialMachine := []
def t11 : ResidualTree := .cycle 18 4 true (-2)
def c11 : RootCert := ⟨p11, ext11, t11, by decide⟩

-- 1RB1RD1LC1RA1RF0LD0RE1LB1RC---0LD1RA
def p12 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,true,0⟩)) (5,false) (some ⟨false,false,3⟩)
def ext12 : List PartialMachine := []
def t12 : ResidualTree := .cycle 10 7 true (0)
def c12 : RootCert := ⟨p12, ext12, t12, by decide⟩

-- 1RB1RD1LC1RB1RF0LD0RE1LB1RC---0LD1RA
def p13 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,true,1⟩)) (5,false) (some ⟨false,false,3⟩)
def ext13 : List PartialMachine := []
def t13 : ResidualTree := .last 34 (4,true)
def c13 : RootCert := ⟨p13, ext13, t13, by decide⟩

-- 1RB1RD1LC1RC1RF0LD0RE1LB1RC---0LD1RA
def p14 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,true,2⟩)) (5,false) (some ⟨false,false,3⟩)
def ext14 : List PartialMachine := []
def t14 : ResidualTree := .cycle 17 14 false (3)
def c14 : RootCert := ⟨p14, ext14, t14, by decide⟩

-- 1RB1RD1LC1RD1RF0LD0RE1LB1RC---0LD1RA
def p15 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨false,false,3⟩)
def ext15 : List PartialMachine := []
def t15 : ResidualTree := .cycle 15 2 true (2)
def c15 : RootCert := ⟨p15, ext15, t15, by decide⟩

-- 1RB1RD1LC1RE1RF0LD0RE1LB1RC---0LD1RA
def p16 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨false,false,3⟩)
def ext16 : List PartialMachine := []
def t16 : ResidualTree := .last 17 (4,true)
def c16 : RootCert := ⟨p16, ext16, t16, by decide⟩

-- 1RB1RD1LC1RF1RF0LD0RE1LB1RC---0LD1RA
def p17 : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,true,5⟩)) (5,false) (some ⟨false,false,3⟩)
def ext17 : List PartialMachine := []
def t17 : ResidualTree := .cycle 14 12 true (2)
def c17 : RootCert := ⟨p17, ext17, t17, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0LE1RA
def p18 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨false,false,4⟩)
def ext18 : List PartialMachine := []
def t18 : ResidualTree := .split 15 (4,true) [.cycle 10 6 true (0),
.last 16 (1,true),
.cycle 11 6 true (1),
.last 20 (1,true),
.cycle 23 5 false (-1),
.last 24 (1,true),
.last 32 (1,true),
.last 23 (1,true),
.cycle 13 3 true (3),
.cycle 11 5 true (1),
.cycle 12 4 true (2),
.cycle 12 5 true (2),
.last 18 (1,true),
.last 16 (1,true),
.last 24 (1,true),
.last 20 (1,true),
.last 20 (1,true),
.cycle 9 7 true (-1),
.last 20 (1,true),
.last 22 (1,true),
.cycle 13 3 true (3),
.cycle 11 5 true (1),
.cycle 12 4 true (2),
.cycle 14 2 true (3)]
def c18 : RootCert := ⟨p18, ext18, t18, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0LF1RA
def p19 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨false,false,5⟩)
def ext19 : List PartialMachine := []
def t19 : ResidualTree := .split 20 (1,true) [.last 28 (4,true),
.cycle 21 16 false (1),
.cycle 66 59 false (4),
.cycle 21 16 false (3),
.last 26 (4,true),
.cycle 37 1 false (-3),
.last 23 (4,true),
.cycle 7 15 true (-2),
.cycle 15 10 true (2),
.last 27 (4,true),
.last 21 (4,true),
.cycle 14 11 true (2),
.cycle 31 5 false (-1),
.cycle 24 8 false (-1),
.last 25 (4,true),
.last 22 (4,true),
.last 25 (4,true),
.cycle 24 4 true (1),
.last 23 (4,true),
.last 38 (4,true),
.cycle 21 14 false (3),
.cycle 19 2 true (2),
.last 21 (4,true),
.cycle 14 10 true (2)]
def c19 : RootCert := ⟨p19, ext19, t19, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RA1RA
def p20 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨false,true,0⟩)
def ext20 : List PartialMachine := []
def t20 : ResidualTree := .split 28 (1,true) [.last 41 (4,true),
.cycle 25 16 false (1),
.last 33 (4,true),
.cycle 23 16 false (3),
.last 34 (4,true),
.last 42 (4,true),
.last 31 (4,true),
.cycle 7 46 true (-2),
.last 36 (4,true),
.last 35 (4,true),
.last 29 (4,true),
.last 51 (4,true),
.cycle 27 5 false (-1),
.cycle 28 8 false (-1),
.last 33 (4,true),
.last 30 (4,true),
.last 37 (4,true),
.cycle 27 4 true (-3),
.last 31 (4,true),
.last 38 (4,true),
.cycle 23 14 false (3),
.cycle 27 2 true (-2),
.last 29 (4,true),
.cycle 31 24 true (1)]
def c20 : RootCert := ⟨p20, ext20, t20, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RB1RA
def p21 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨false,true,1⟩)
def ext21 : List PartialMachine := []
def t21 : ResidualTree := .split 22 (1,true) [.last 25 (4,true),
.cycle 25 16 false (1),
.cycle 39 20 true (-4),
.cycle 25 16 false (3),
.last 23 (4,true),
.last 47 (4,true),
.last 25 (4,true),
.cycle 7 17 true (-2),
.cycle 16 10 true (4),
.last 37 (4,true),
.last 23 (4,true),
.cycle 14 12 true (4),
.cycle 39 5 false (-1),
.cycle 28 8 false (-1),
.last 33 (4,true),
.last 26 (4,true),
.last 23 (4,true),
.cycle 21 4 true (3),
.last 25 (4,true),
.last 50 (4,true),
.cycle 29 14 false (3),
.cycle 21 2 true (4),
.last 23 (4,true),
.cycle 14 12 true (4)]
def c21 : RootCert := ⟨p21, ext21, t21, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RC1RA
def p22 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨false,true,2⟩)
def ext22 : List PartialMachine := []
def t22 : ResidualTree := .cycle 13 2 true (3)
def c22 : RootCert := ⟨p22, ext22, t22, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RD1RA
def p23 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨false,true,3⟩)
def ext23 : List PartialMachine := []
def t23 : ResidualTree := .cycle 11 4 true (1)
def c23 : RootCert := ⟨p23, ext23, t23, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RE1RA
def p24 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨false,true,4⟩)
def ext24 : List PartialMachine := []
def t24 : ResidualTree := .cycle 12 3 true (2)
def c24 : RootCert := ⟨p24, ext24, t24, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---0RF1RA
def p25 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨false,true,5⟩)
def ext25 : List PartialMachine := []
def t25 : ResidualTree := .cycle 14 1 true (4)
def c25 : RootCert := ⟨p25, ext25, t25, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LA1RA
def p26 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,false,0⟩)
def ext26 : List PartialMachine := []
def t26 : ResidualTree := .split 17 (1,true) [.last 20 (4,true),
.cycle 19 16 false (1),
.cycle 16 20 true (1),
.cycle 18 16 false (2),
.last 18 (4,true),
.last 62 (4,true),
.cycle 10 8 true (0),
.cycle 7 21 true (-2),
.cycle 11 8 true (1),
.last 35 (4,true),
.last 18 (4,true),
.cycle 55 3 true (7),
.cycle 31 5 false (-1),
.cycle 22 8 false (-1),
.last 31 (4,true),
.last 24 (4,true),
.last 18 (4,true),
.cycle 15 4 true (2),
.cycle 10 8 true (0),
.last 40 (4,true),
.cycle 21 14 false (3),
.cycle 16 2 true (3),
.last 18 (4,true),
.cycle 14 13 true (3)]
def c26 : RootCert := ⟨p26, ext26, t26, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LB1RA
def p27 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,false,1⟩)
def ext27 : List PartialMachine := []
def t27 : ResidualTree := .split 15 (1,true) [.last 18 (4,true),
.cycle 17 16 false (1),
.cycle 15 20 true (1),
.cycle 16 16 false (2),
.last 16 (4,true),
.last 51 (4,true),
.cycle 10 6 true (0),
.cycle 7 19 true (-2),
.cycle 11 6 true (1),
.last 33 (4,true),
.last 16 (4,true),
.last 49 (4,true),
.cycle 29 5 false (-1),
.cycle 20 8 false (-1),
.last 29 (4,true),
.last 22 (4,true),
.last 16 (4,true),
.cycle 15 4 true (2),
.cycle 10 6 true (0),
.last 38 (4,true),
.cycle 19 14 false (3),
.cycle 15 2 true (3),
.last 16 (4,true),
.cycle 14 11 true (3)]
def c27 : RootCert := ⟨p27, ext27, t27, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LC1RA
def p28 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,false,2⟩)
def ext28 : List PartialMachine := []
def t28 : ResidualTree := .split 20 (1,true) [.last 33 (4,true),
.cycle 17 16 false (1),
.last 33 (4,true),
.cycle 15 16 false (3),
.last 26 (4,true),
.cycle 17 20 false (1),
.last 23 (4,true),
.cycle 7 22 true (-2),
.last 28 (4,true),
.last 27 (4,true),
.last 21 (4,true),
.cycle 23 11 true (1),
.cycle 19 5 false (-1),
.cycle 20 8 false (-1),
.last 25 (4,true),
.last 22 (4,true),
.last 29 (4,true),
.cycle 23 4 true (-3),
.last 23 (4,true),
.last 30 (4,true),
.cycle 15 14 false (3),
.cycle 19 2 true (-2),
.last 21 (4,true),
.cycle 23 7 true (1)]
def c28 : RootCert := ⟨p28, ext28, t28, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LD1RA
def p29 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,false,3⟩)
def ext29 : List PartialMachine := []
def t29 : ResidualTree := .split 16 (1,true) [.last 24 (4,true),
.cycle 17 16 false (1),
.cycle 19 23 false (1),
.cycle 17 16 false (3),
.cycle 8 10 true (-2),
.last 43 (4,true),
.cycle 10 10 true (0),
.cycle 7 21 true (-2),
.cycle 2 15 true (-2),
.last 38 (4,true),
.last 17 (4,true),
.cycle 9 8 true (-1),
.cycle 27 5 false (-1),
.cycle 20 8 false (-1),
.last 32 (4,true),
.last 18 (4,true),
.last 21 (4,true),
.cycle 18 4 true (-2),
.cycle 10 10 true (0),
.last 40 (4,true),
.cycle 17 14 false (3),
.cycle 15 2 true (2),
.last 17 (4,true),
.cycle 9 8 true (-1)]
def c29 : RootCert := ⟨p29, ext29, t29, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LE1RA
def p30 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,false,4⟩)
def ext30 : List PartialMachine := []
def t30 : ResidualTree := .split 15 (4,true) [.last 26 (1,true),
.last 16 (1,true),
.last 25 (1,true),
.last 20 (1,true),
.cycle 23 5 false (-1),
.last 18 (1,true),
.cycle 10 6 true (0),
.last 16 (1,true),
.cycle 11 6 true (1),
.last 26 (1,true),
.cycle 12 5 true (2),
.last 30 (1,true),
.last 18 (1,true),
.last 16 (1,true),
.last 24 (1,true),
.last 20 (1,true),
.last 20 (1,true),
.last 19 (1,true),
.cycle 10 6 true (0),
.last 16 (1,true),
.last 18 (1,true),
.last 17 (1,true),
.cycle 12 5 true (2),
.last 21 (1,true)]
def c30 : RootCert := ⟨p30, ext30, t30, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1LF1RA
def p31 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,false,5⟩)
def ext31 : List PartialMachine := []
def t31 : ResidualTree := .cycle 9 6 true (-1)
def c31 : RootCert := ⟨p31, ext31, t31, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RA1RA
def p32 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,true,0⟩)
def ext32 : List PartialMachine := []
def t32 : ResidualTree := .split 19 (1,true) [.last 22 (4,true),
.cycle 21 16 false (1),
.cycle 15 20 true (1),
.cycle 20 16 false (2),
.last 20 (4,true),
.cycle 57 9 false (1),
.last 22 (4,true),
.cycle 7 14 true (-2),
.cycle 15 10 true (3),
.last 37 (4,true),
.last 20 (4,true),
.last 79 (4,true),
.cycle 33 5 false (-1),
.cycle 24 8 false (-1),
.last 33 (4,true),
.last 26 (4,true),
.last 20 (4,true),
.cycle 18 4 true (2),
.last 22 (4,true),
.last 42 (4,true),
.cycle 23 14 false (3),
.cycle 18 2 true (3),
.last 20 (4,true),
.cycle 14 9 true (3)]
def c32 : RootCert := ⟨p32, ext32, t32, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RB1RA
def p33 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,true,1⟩)
def ext33 : List PartialMachine := []
def t33 : ResidualTree := .split 18 (1,true) [.last 26 (4,true),
.cycle 19 16 false (1),
.cycle 58 51 false (4),
.cycle 19 16 false (3),
.last 24 (4,true),
.last 45 (4,true),
.last 21 (4,true),
.cycle 7 13 true (-2),
.cycle 15 10 true (2),
.last 25 (4,true),
.last 19 (4,true),
.last 37 (4,true),
.cycle 29 5 false (-1),
.cycle 22 8 false (-1),
.last 23 (4,true),
.last 20 (4,true),
.last 23 (4,true),
.cycle 20 4 true (1),
.last 21 (4,true),
.last 36 (4,true),
.cycle 19 14 false (3),
.cycle 17 2 true (2),
.last 19 (4,true),
.cycle 14 8 true (2)]
def c33 : RootCert := ⟨p33, ext33, t33, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RC1RA
def p34 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,true,2⟩)
def ext34 : List PartialMachine := []
def t34 : ResidualTree := .cycle 13 2 true (3)
def c34 : RootCert := ⟨p34, ext34, t34, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RD1RA
def p35 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,true,3⟩)
def ext35 : List PartialMachine := []
def t35 : ResidualTree := .cycle 11 4 true (1)
def c35 : RootCert := ⟨p35, ext35, t35, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RE1RA
def p36 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,true,4⟩)
def ext36 : List PartialMachine := []
def t36 : ResidualTree := .cycle 12 3 true (2)
def c36 : RootCert := ⟨p36, ext36, t36, by decide⟩

-- 1RB1RD1LC---1RF0LD0RE1LB1RC---1RF1RA
def p37 : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,3⟩)) (5,false) (some ⟨true,true,5⟩)
def ext37 : List PartialMachine := []
def t37 : ResidualTree := .cycle 14 1 true (4)
def c37 : RootCert := ⟨p37, ext37, t37, by decide⟩

-- 1RB1RE1LC---1RF0LD0RE1LB1RC------1RA
def p38 : PartialMachine := refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,4⟩)
def ext38 : List PartialMachine := []
def t38 : ResidualTree := .split 13 (5,false) [.cycle 10 4 true (0),
.split 14 (1,true) [.cycle 10 5 true (0),
.cycle 15 16 false (1),
.cycle 14 20 true (-3),
.cycle 15 50 false (3),
.last 15 (4,true),
.cycle 33 9 false (1),
.cycle 26 28 true (0),
.cycle 7 17 true (-2),
.cycle 12 3 true (2),
.cycle 11 5 true (1),
.cycle 11 4 true (1),
.cycle 43 18 false (1),
.last 16 (4,true),
.last 23 (4,true),
.cycle 21 10 false (0),
.last 20 (4,true),
.last 15 (4,true),
.cycle 9 6 true (-1),
.cycle 10 15 true (0),
.cycle 16 22 false (2),
.cycle 12 3 true (2),
.cycle 11 5 true (1),
.cycle 11 4 true (1),
.cycle 13 2 true (2)],
.split 16 (1,true) [.cycle 14 25 false (2),
.cycle 16 16 false (0),
.cycle 30 20 true (-5),
.cycle 14 50 false (3),
.last 17 (4,true),
.localWindow ⟨3,0xc0004045,0xfff5ffff,#[(.branch (.branch (.branch (.branch (.branch .leaf (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) .empty)) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))))) (.branch (.branch (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))))) (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))))))),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf))) (.branch (.branch .empty (.branch .empty .leaf)) .empty)) .empty) .empty),(.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .empty (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) .empty)) (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf))))) .empty)) (.branch (.branch (.branch (.branch .leaf (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .leaf (.branch .empty (.branch .empty (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))))) (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))))))),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) .empty)) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))))) (.branch (.branch (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .leaf (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .leaf (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))))) (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))))))),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf))))) (.branch (.branch .leaf (.branch .empty (.branch .empty (.branch .empty .leaf)))) .empty)) (.branch (.branch (.branch .empty (.branch .leaf (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .leaf (.branch .empty (.branch .empty .leaf))))) .empty)) (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))))) .leaf)),(.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .empty (.branch .leaf .leaf))))) (.branch (.branch .leaf (.branch .leaf (.branch .empty (.branch .leaf .leaf)))) .empty)) (.branch (.branch (.branch .empty (.branch .leaf (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .empty (.branch .leaf .leaf))))) .empty)) (.branch (.branch (.branch (.branch .leaf (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) .empty)) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))))))),(.branch (.branch (.branch (.branch .empty .leaf) .empty) .leaf) .empty),(.branch (.branch (.branch (.branch (.branch .leaf (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .leaf (.branch .empty (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .leaf (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) .empty)) (.branch (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf))))))) .empty),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty .leaf))) (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch (.branch .leaf (.branch .empty (.branch .empty .leaf))) .empty)) (.branch (.branch (.branch .empty (.branch .empty (.branch .empty .leaf))) (.branch .empty (.branch .empty (.branch .empty .leaf)))) .empty)) (.branch (.branch (.branch .leaf .leaf) .empty) .empty)),.empty,(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) .empty)) (.branch (.branch (.branch .empty (.branch .leaf (.branch .empty (.branch .empty .leaf)))) (.branch .leaf (.branch .leaf (.branch .empty (.branch .empty .leaf))))) .empty)) (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .empty .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .empty .leaf)))))) .empty)),(.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))))) (.branch (.branch (.branch .leaf (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .leaf (.branch .leaf (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf))))))) (.branch (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty) .empty))]⟩,
.cycle 10 7 true (0),
.cycle 7 20 true (-2),
.cycle 32 10 true (-2),
.cycle 14 12 false (2),
.last 17 (4,true),
.cycle 54 34 true (-1),
.last 18 (4,true),
.last 23 (4,true),
.cycle 14 10 false (2),
.last 20 (4,true),
.last 17 (4,true),
.last 19 (4,true),
.cycle 10 7 true (0),
.cycle 14 22 false (2),
.cycle 5 18 false (3),
.cycle 15 2 true (0),
.last 17 (4,true),
.cycle 13 13 true (0)],
.split 15 (1,true) [.cycle 16 25 false (2),
.cycle 15 16 false (1),
.cycle 43 20 true (-8),
.cycle 14 50 false (2),
.last 16 (4,true),
.localWindow ⟨3,0xc0004045,0xfff0f755,#[(.branch (.branch (.branch (.branch (.branch .leaf (.branch .empty (.branch .empty (.branch .leaf .leaf)))) .empty) .empty) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))))) (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) .empty) (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))))) (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))))))),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty) .empty) .empty),(.branch (.branch (.branch (.branch (.branch .empty (.branch .leaf (.branch .empty (.branch .empty .leaf)))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .leaf (.branch .empty (.branch .empty (.branch .leaf .leaf)))) .empty) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))))) (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))))))),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .leaf .leaf)))) .empty) .empty) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) .empty) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))))) (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) .empty) (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .leaf (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))))) (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))))))),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty .leaf) .empty) (.branch (.branch .empty .leaf) (.branch .empty .leaf))) .leaf)),(.branch (.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .leaf (.branch .empty (.branch .empty (.branch .leaf .leaf)))) .empty) .empty) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))))))),(.branch (.branch (.branch .empty .leaf) .leaf) .empty),(.branch (.branch (.branch (.branch (.branch .leaf (.branch .empty (.branch .empty (.branch .leaf .leaf)))) .empty) .empty) (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) .empty) (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf))))))) .empty),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty .leaf))) .empty) .empty) (.branch (.branch .leaf .leaf) .empty)) .leaf),.empty,(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) .empty) .empty) (.branch (.branch .empty .leaf) .empty)) .empty),(.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) .empty) (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))))) (.branch (.branch (.branch .empty (.branch .leaf (.branch .leaf (.branch .leaf .leaf)))) (.branch .leaf (.branch .leaf (.branch .leaf (.branch .leaf .leaf))))) (.branch (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf)))) (.branch .empty (.branch .empty (.branch .leaf (.branch .leaf .leaf))))))) (.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty))]⟩,
.cycle 10 6 true (0),
.cycle 7 19 true (-2),
.cycle 11 7 true (1),
.cycle 21 12 false (1),
.last 16 (4,true),
.cycle 14 35 true (-2),
.last 17 (4,true),
.last 23 (4,true),
.cycle 19 10 false (1),
.last 23 (4,true),
.last 16 (4,true),
.last 18 (4,true),
.cycle 10 6 true (0),
.cycle 18 22 false (2),
.cycle 5 20 false (3),
.cycle 14 2 true (1),
.last 16 (4,true),
.cycle 13 12 true (1)],
.split 14 (4,true) [.cycle 10 5 true (0),
.last 15 (1,true),
.last 17 (1,true),
.last 16 (1,true),
.cycle 17 5 false (-1),
.last 20 (1,true),
.last 25 (1,true),
.last 22 (1,true),
.cycle 12 3 true (2),
.cycle 11 5 true (1),
.cycle 11 4 true (1),
.cycle 11 5 true (1),
.cycle 14 2 true (1),
.last 15 (1,true),
.last 17 (1,true),
.last 16 (1,true),
.last 29 (1,true),
.cycle 9 6 true (-1),
.last 19 (1,true),
.last 18 (1,true),
.cycle 12 3 true (2),
.cycle 11 5 true (1),
.cycle 11 4 true (1),
.cycle 13 2 true (2)],
.split 19 (1,true) [.cycle 20 25 false (2),
.cycle 19 16 false (1),
.cycle 5 23 false (4),
.cycle 18 50 false (2),
.last 20 (4,true),
.cycle 47 1 false (-3),
.cycle 10 15 true (0),
.cycle 7 14 true (-2),
.cycle 14 10 true (1),
.cycle 25 12 false (1),
.last 20 (4,true),
.cycle 13 11 true (1),
.last 21 (4,true),
.last 27 (4,true),
.cycle 23 10 false (1),
.last 27 (4,true),
.last 20 (4,true),
.last 22 (4,true),
.cycle 10 15 true (0),
.cycle 22 22 false (2),
.cycle 5 24 false (4),
.cycle 18 2 true (1),
.last 20 (4,true),
.cycle 13 10 true (1)],
.split 24 (1,true) [.cycle 22 25 false (2),
.cycle 24 16 false (0),
.cycle 38 20 true (-5),
.cycle 23 50 false (3),
.last 25 (4,true),
.cycle 22 34 false (2),
.cycle 10 25 true (0),
.last 30 (4,true),
.cycle 8 20 true (-2),
.cycle 22 12 false (2),
.last 25 (4,true),
.last 52 (4,true),
.last 26 (4,true),
.last 31 (4,true),
.cycle 22 10 false (2),
.last 28 (4,true),
.last 25 (4,true),
.last 27 (4,true),
.cycle 10 25 true (0),
.cycle 22 22 false (2),
.cycle 19 26 false (5),
.cycle 23 2 true (0),
.last 25 (4,true),
.cycle 13 24 true (0)],
.split 21 (1,true) [.cycle 32 25 false (2),
.cycle 23 16 false (1),
.cycle 38 20 true (-5),
.cycle 20 50 false (4),
.last 22 (4,true),
.cycle 46 27 false (2),
.cycle 10 17 true (0),
.cycle 7 16 true (-2),
.cycle 15 10 true (3),
.cycle 24 12 false (2),
.last 22 (4,true),
.cycle 13 12 true (3),
.last 23 (4,true),
.last 31 (4,true),
.cycle 22 10 false (2),
.last 31 (4,true),
.last 22 (4,true),
.last 24 (4,true),
.cycle 10 17 true (0),
.cycle 34 22 false (2),
.cycle 5 32 false (6),
.cycle 20 2 true (3),
.last 22 (4,true),
.cycle 13 12 true (3)],
.cycle 12 2 true (2),
.cycle 11 4 true (1),
.cycle 11 3 true (1),
.cycle 13 1 true (3),
.split 15 (4,true) [.cycle 10 6 true (0),
.last 16 (1,true),
.last 18 (1,true),
.last 17 (1,true),
.cycle 18 7 false (0),
.last 21 (1,true),
.last 26 (1,true),
.last 23 (1,true),
.cycle 12 4 true (2),
.cycle 11 6 true (1),
.cycle 11 5 true (1),
.last 18 (1,true),
.cycle 14 2 true (2),
.last 16 (1,true),
.last 18 (1,true),
.last 17 (1,true),
.last 31 (1,true),
.cycle 9 7 true (-1),
.last 20 (1,true),
.last 19 (1,true),
.cycle 12 4 true (2),
.cycle 11 6 true (1),
.cycle 11 5 true (1),
.cycle 13 3 true (2)],
.split 14 (1,true) [.cycle 20 25 false (2),
.cycle 15 16 false (1),
.cycle 14 20 true (-3),
.cycle 14 50 false (3),
.last 15 (4,true),
.cycle 30 27 false (2),
.cycle 10 5 true (0),
.cycle 7 18 true (-2),
.cycle 11 6 true (1),
.cycle 25 12 false (0),
.last 15 (4,true),
.cycle 53 18 false (1),
.last 16 (4,true),
.last 23 (4,true),
.cycle 21 10 false (0),
.last 20 (4,true),
.last 15 (4,true),
.last 17 (4,true),
.cycle 10 5 true (0),
.cycle 22 22 false (2),
.cycle 5 22 false (3),
.cycle 14 2 true (2),
.last 15 (4,true),
.cycle 13 11 true (2)],
.split 16 (1,true) [.cycle 14 25 false (2),
.cycle 16 16 false (0),
.cycle 30 20 true (-5),
.cycle 15 50 false (3),
.last 17 (4,true),
.cycle 17 20 false (2),
.cycle 10 12 true (0),
.cycle 7 11 true (-2),
.cycle 14 10 true (0),
.cycle 14 12 false (2),
.last 17 (4,true),
.cycle 14 11 true (0),
.last 18 (4,true),
.last 23 (4,true),
.cycle 14 10 false (2),
.last 20 (4,true),
.last 17 (4,true),
.last 19 (4,true),
.cycle 10 12 true (0),
.cycle 14 22 false (2),
.cycle 5 18 false (3),
.cycle 15 2 true (0),
.last 17 (4,true),
.cycle 13 7 true (0)],
.split 15 (1,true) [.cycle 16 25 false (2),
.cycle 15 16 false (1),
.last 26 (4,true),
.cycle 14 50 false (2),
.last 16 (4,true),
.last 57 (4,true),
.last 17 (4,true),
.cycle 7 20 true (-2),
.cycle 8 20 true (-2),
.cycle 21 12 false (1),
.last 16 (4,true),
.cycle 9 7 true (-1),
.last 17 (4,true),
.last 23 (4,true),
.cycle 19 10 false (1),
.last 23 (4,true),
.last 16 (4,true),
.last 18 (4,true),
.last 17 (4,true),
.cycle 24 22 false (2),
.cycle 5 20 false (3),
.cycle 14 2 true (1),
.last 16 (4,true),
.cycle 9 7 true (-1)],
.split 14 (4,true) [.last 19 (1,true),
.last 15 (1,true),
.last 17 (1,true),
.last 16 (1,true),
.cycle 17 5 false (-1),
.last 17 (1,true),
.cycle 10 5 true (0),
.last 15 (1,true),
.cycle 11 6 true (1),
.last 19 (1,true),
.cycle 11 5 true (1),
.last 23 (1,true),
.cycle 14 2 true (1),
.last 15 (1,true),
.last 17 (1,true),
.last 16 (1,true),
.last 29 (1,true),
.cycle 9 9 true (-1),
.cycle 10 5 true (0),
.last 15 (1,true),
.last 17 (1,true),
.last 16 (1,true),
.cycle 11 5 true (1),
.last 20 (1,true)],
.cycle 9 5 true (-1),
.split 18 (1,true) [.cycle 24 25 false (2),
.cycle 19 16 false (1),
.cycle 18 20 true (-3),
.cycle 14 50 false (5),
.last 19 (4,true),
.cycle 47 9 false (1),
.cycle 10 14 true (0),
.cycle 7 13 true (-2),
.cycle 14 10 true (2),
.cycle 29 12 false (0),
.last 19 (4,true),
.last 92 (4,true),
.last 20 (4,true),
.last 27 (4,true),
.cycle 25 10 false (0),
.last 24 (4,true),
.last 19 (4,true),
.last 21 (4,true),
.cycle 10 14 true (0),
.cycle 26 22 false (2),
.cycle 5 26 false (5),
.cycle 17 2 true (2),
.last 19 (4,true),
.cycle 13 9 true (2)],
.split 17 (1,true) [.cycle 18 25 false (2),
.cycle 17 16 false (1),
.cycle 5 19 false (4),
.cycle 16 50 false (2),
.last 18 (4,true),
.cycle 24 33 false (2),
.cycle 10 13 true (0),
.cycle 7 12 true (-2),
.cycle 14 10 true (1),
.cycle 23 12 false (1),
.last 18 (4,true),
.localWindow ⟨5,0x404034000cf0000044e0280054005045,0x14000cf0000000f03c0004501455,#[(.branch (.branch (.branch (.branch (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) .empty)) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf))) .empty)) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty)) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty)) (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty)))) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty)) (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty))) .empty))) (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty)) .empty) .empty) (.branch (.branch (.branch .empty (.branch (.branch .leaf (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty)) (.branch .empty (.branch (.branch .leaf (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty))) (.branch (.branch .empty (.branch (.branch .leaf (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) .empty)) .empty))) .empty))),(.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) .empty) .empty) .empty) (.branch .empty (.branch (.branch (.branch (.branch .empty (.branch .empty .leaf)) .empty) (.branch (.branch .empty (.branch .empty .leaf)) (.branch .empty (.branch .empty .leaf)))) .empty))) .empty),(.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .leaf (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch .empty (.branch .empty (.branch .empty .leaf)))))) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .leaf (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty))) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty))) (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty))))) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .leaf (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .leaf))) (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .leaf (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .leaf)))) .empty))) .empty)),(.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty))) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty))) .empty) .empty) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty))) (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty)))) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty))) .empty))) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty))) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty))) (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty))))) .empty))) (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) .empty))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .leaf (.branch (.branch .empty .leaf) .leaf)) .leaf))) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .leaf (.branch (.branch .empty .leaf) .leaf)) .empty))) (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .leaf (.branch (.branch .empty .leaf) .leaf)) .empty))))) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .leaf (.branch (.branch .empty .leaf) .leaf)) .empty))) (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .leaf (.branch (.branch .empty .leaf) .leaf)) .empty)))) .empty))) .empty)),(.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf)))) .empty) .empty) .empty) .empty) .empty) (.branch .empty (.branch (.branch .leaf (.branch .empty .leaf)) .empty))),(.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .leaf (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) .empty)) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .empty))) (.branch .empty (.branch .empty (.branch .leaf .leaf))))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch .empty (.branch .empty .leaf)))) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch .empty (.branch .empty .leaf)))))) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch .empty (.branch .empty .leaf)))) (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch .empty (.branch .empty .leaf))))) .empty))) (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf))) .empty)) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch (.branch .leaf (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf))) .empty)) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf))) .empty))) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch (.branch .leaf (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .leaf .leaf) .leaf))) .leaf)) .empty))) .empty))),(.branch (.branch .empty (.branch (.branch (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty))) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty))) (.branch .empty (.branch (.branch .empty (.branch (.branch .empty (.branch .leaf .leaf)) (.branch (.branch .empty .leaf) .empty))) (.branch (.branch .empty (.branch (.branch .empty .leaf) (.branch .leaf .leaf))) .empty))))) .empty))) .empty),(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .empty))) (.branch .empty (.branch .empty (.branch .leaf .leaf)))) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch .empty (.branch .empty .leaf))) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch .empty (.branch .empty .leaf)))) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch .empty (.branch .empty .leaf))) .empty))) (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .leaf))) .empty) .empty) (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .leaf))) .empty) (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .leaf))) .leaf))) .empty))) .empty),(.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch .empty (.branch .empty .leaf))) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch .empty (.branch .empty .leaf))) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch .empty (.branch .empty .leaf))) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch .empty (.branch .empty .leaf)))) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch .empty (.branch .empty .leaf))) .empty))) .empty))),.empty,(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) (.branch .empty (.branch .empty (.branch .empty (.branch .empty .leaf))))) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) .empty) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty))) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty)) .empty))) (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty)) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) .empty))) .empty))),(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .empty (.branch .leaf .leaf)) .empty))) .empty) .empty) .empty) .empty) .empty) (.branch (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .leaf))) .empty) .empty) .empty) (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .empty))) .empty) (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .empty))) .empty)) (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .empty))) .empty) .empty))) (.branch (.branch (.branch (.branch (.branch .empty (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .empty))) .empty) .empty) (.branch (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .empty))) .empty) (.branch (.branch .leaf (.branch (.branch .empty (.branch (.branch .empty .leaf) .leaf)) (.branch (.branch .leaf (.branch .leaf .leaf)) .empty))) .empty))) .empty))) (.branch (.branch (.branch (.branch (.branch (.branch .empty .leaf) .empty) .empty) .empty) (.branch .empty (.branch (.branch (.branch .empty .leaf) (.branch .empty .leaf)) .empty))) .empty))]⟩,
.last 19 (4,true),
.last 25 (4,true),
.cycle 21 10 false (1),
.last 25 (4,true),
.last 18 (4,true),
.last 20 (4,true),
.cycle 10 13 true (0),
.cycle 20 22 false (2),
.cycle 5 22 false (4),
.cycle 16 2 true (1),
.last 18 (4,true),
.cycle 13 8 true (1)],
.cycle 12 2 true (2),
.cycle 11 4 true (1),
.cycle 11 3 true (1),
.cycle 13 1 true (3)]
def c38 : RootCert := ⟨p38, ext38, t38, by decide⟩

-- 1RB1RF1LC---1RF0LD0RE1LB1RC------1RA
def p39 : PartialMachine := refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,5⟩)
def ext39 : List PartialMachine := [refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,5⟩)) (1,true) (some ⟨true,false,3⟩)) (5,false) (some ⟨false,false,3⟩)]
def t39 : ResidualTree := .split 11 (5,false) [.cycle 10 2 true (0),
.split 12 (1,true) [.cycle 0 19 false (1),
.cycle 12 16 false (0),
.cycle 5 8 false (1),
.cycle 3 12 false (1),
.last 13 (4,true),
.cycle 13 9 false (1),
.cycle 26 32 true (-2),
.cycle 7 15 true (-2),
.cycle 11 3 true (0),
.cycle 11 5 true (0),
.cycle 11 4 true (0),
.cycle 5 10 false (1),
.cycle 12 16 true (-2),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 5 8 false (1),
.last 16 (4,true),
.last 13 (4,true),
.cycle 9 4 true (-1),
.cycle 12 10 true (-1),
.cycle 5 14 false (1),
.cycle 11 3 true (0),
.cycle 11 5 true (0),
.cycle 11 4 true (0),
.cycle 11 2 true (0)],
.split 14 (1,true) [.cycle 0 15 false (1),
.cycle 12 16 false (0),
.cycle 17 20 true (-4),
.cycle 3 12 false (1),
.last 23 (4,true),
.cycle 5 18 false (1),
.cycle 5 17 false (1),
.cycle 7 18 true (-2),
.cycle 5 15 false (1),
.cycle 6 9 false (1),
.last 15 (4,true),
.cycle 5 13 false (1),
.cycle 9 9 false (1),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 8 7 false (1),
.last 16 (4,true),
.cycle 4 11 false (1),
.cycle 22 19 true (-4),
.cycle 5 12 false (1),
.cycle 5 12 false (1),
.cycle 5 10 false (1),
.cycle 13 2 true (-2),
.last 15 (4,true),
.cycle 11 13 true (-2)],
.split 13 (1,true) [.cycle 6 10 false (1),
.cycle 13 16 false (-1),
.cycle 12 20 true (-3),
.cycle 6 8 false (1),
.last 14 (4,true),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf))]⟩,
.cycle 1 16 false (1),
.cycle 7 17 true (-2),
.cycle 11 7 true (-1),
.cycle 1 14 false (1),
.last 14 (4,true),
.cycle 16 24 false (2),
.cycle 9 6 true (-2),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 2 12 false (1),
.external 0,
.last 14 (4,true),
.cycle 9 18 true (-2),
.cycle 10 4 true (-1),
.cycle 5 16 false (1),
.cycle 5 12 false (1),
.cycle 12 2 true (-1),
.last 14 (4,true),
.cycle 11 12 true (-1)],
.split 12 (4,true) [.cycle 0 19 false (1),
.last 13 (1,true),
.cycle 5 8 false (1),
.last 14 (1,true),
.cycle 13 5 false (-1),
.last 18 (1,true),
.last 30 (1,true),
.last 20 (1,true),
.cycle 11 3 true (0),
.cycle 11 5 true (0),
.cycle 11 4 true (0),
.cycle 11 5 true (0),
.last 19 (1,true),
.last 13 (1,true),
.cycle 5 8 false (1),
.last 14 (1,true),
.cycle 4 11 false (1),
.cycle 9 4 true (-1),
.last 17 (1,true),
.last 16 (1,true),
.cycle 11 3 true (0),
.cycle 11 5 true (0),
.cycle 11 4 true (0),
.cycle 11 2 true (0)],
.split 17 (1,true) [.cycle 10 49 false (2),
.cycle 17 16 false (-1),
.cycle 12 20 true (-3),
.cycle 3 28 false (2),
.last 18 (4,true),
.cycle 27 1 false (-3),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf))]⟩,
.cycle 7 12 true (-2),
.cycle 12 10 true (-1),
.last 34 (4,true),
.last 18 (4,true),
.cycle 11 11 true (-1),
.cycle 12 14 true (-2),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf))]⟩,
.cycle 15 16 false (1),
.last 36 (4,true),
.last 18 (4,true),
.cycle 9 14 true (-2),
.cycle 13 10 true (-1),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf))]⟩,
.cycle 5 16 false (2),
.cycle 16 2 true (-1),
.last 18 (4,true),
.cycle 11 10 true (-1)],
.split 22 (1,true) [.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 19 16 false (1),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 18 16 false (2),
.last 28 (4,true),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf))]⟩,
.cycle 12 106 true (-2),
.cycle 7 28 true (-2),
.cycle 8 18 true (-2),
.cycle 60 101 true (-4),
.last 23 (4,true),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩,
.cycle 37 38 true (-1),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.last 24 (4,true),
.last 48 (4,true),
.cycle 24 32 true (-2),
.cycle 63 32 true (2),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 17 18 false (3),
.cycle 21 2 true (-2),
.last 23 (4,true),
.cycle 11 24 true (-2)],
.split 19 (1,true) [.cycle 20 18 false (2),
.cycle 19 16 false (1),
.cycle 53 39 false (3),
.cycle 18 48 false (4),
.last 20 (4,true),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf))]⟩,
.cycle 0 23 true (-2),
.cycle 7 14 true (-2),
.cycle 13 10 true (1),
.cycle 25 29 true (-3),
.last 20 (4,true),
.cycle 11 12 true (1),
.cycle 14 14 true (0),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.last 34 (4,true),
.last 20 (4,true),
.cycle 9 16 true (-1),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 57 24 false (3),
.cycle 5 24 false (4),
.cycle 18 2 true (1),
.last 20 (4,true),
.cycle 11 12 true (1)],
.cycle 11 2 true (1),
.cycle 11 4 true (1),
.cycle 11 3 true (1),
.cycle 11 1 true (1),
.split 18 (1,true) [.cycle 9 17 true (-1),
.cycle 18 16 false (0),
.cycle 16 14 false (2),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.last 19 (4,true),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf))]⟩,
.cycle 9 13 true (-1),
.cycle 7 13 true (-2),
.cycle 13 10 true (0),
.cycle 81 59 false (4),
.last 19 (4,true),
.cycle 20 3 true (2),
.cycle 9 15 true (-1),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 22 45 false (3),
.last 22 (4,true),
.last 19 (4,true),
.cycle 9 15 true (-1),
.cycle 9 13 true (-1),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 5 20 false (3),
.cycle 17 2 true (0),
.last 19 (4,true),
.cycle 11 11 true (0)],
.split 12 (1,true) [.cycle 0 19 false (1),
.cycle 12 16 false (0),
.cycle 5 8 false (1),
.cycle 3 12 false (1),
.last 13 (4,true),
.cycle 12 37 false (2),
.cycle 10 3 true (0),
.cycle 7 16 true (-2),
.cycle 11 6 true (0),
.cycle 5 10 false (1),
.last 13 (4,true),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩,
.cycle 9 5 true (-1),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 5 8 false (1),
.last 16 (4,true),
.last 13 (4,true),
.cycle 9 17 true (-1),
.cycle 10 3 true (0),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 5 14 false (1),
.cycle 12 2 true (0),
.last 13 (4,true),
.cycle 11 11 true (0)],
.split 14 (1,true) [.cycle 0 15 false (1),
.cycle 12 16 false (0),
.cycle 2 15 false (1),
.cycle 3 12 false (1),
.last 20 (4,true),
.cycle 12 20 false (0),
.cycle 2 15 false (1),
.cycle 7 9 true (-2),
.cycle 12 10 true (-2),
.cycle 6 9 false (1),
.last 15 (4,true),
.cycle 12 11 true (-2),
.cycle 9 9 false (1),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 8 7 false (1),
.last 16 (4,true),
.cycle 4 11 false (1),
.cycle 17 11 true (-3),
.cycle 5 12 false (1),
.cycle 5 12 false (1),
.cycle 5 10 false (1),
.cycle 13 2 true (-2),
.last 15 (4,true),
.cycle 11 7 true (-2)],
.split 13 (1,true) [.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 13 16 false (-1),
.cycle 5 18 false (2),
.cycle 6 8 false (1),
.last 14 (4,true),
.last 37 (4,true),
.cycle 9 19 true (-1),
.cycle 7 18 true (-2),
.cycle 1 18 false (1),
.cycle 1 14 false (1),
.last 14 (4,true),
.cycle 9 5 true (-1),
.cycle 9 23 true (-2),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 2 12 false (1),
.last 32 (4,true),
.last 14 (4,true),
.cycle 9 7 true (-2),
.cycle 9 17 true (-1),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 5 12 false (1),
.cycle 12 2 true (-1),
.last 14 (4,true),
.cycle 9 5 true (-1)],
.split 12 (4,true) [.cycle 0 19 false (1),
.last 13 (1,true),
.cycle 5 8 false (1),
.last 14 (1,true),
.cycle 13 5 false (-1),
.last 15 (1,true),
.cycle 10 3 true (0),
.last 13 (1,true),
.cycle 11 6 true (0),
.cycle 5 10 false (1),
.cycle 11 5 true (0),
.last 31 (1,true),
.cycle 9 5 true (-1),
.last 13 (1,true),
.cycle 5 8 false (1),
.last 14 (1,true),
.cycle 4 11 false (1),
.last 20 (1,true),
.cycle 10 3 true (0),
.last 13 (1,true),
.last 15 (1,true),
.last 14 (1,true),
.cycle 11 5 true (0),
.last 18 (1,true)],
.cycle 9 3 true (-1),
.split 16 (1,true) [.cycle 10 11 true (-1),
.cycle 16 16 false (0),
.cycle 14 12 false (2),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.last 17 (4,true),
.cycle 27 9 false (1),
.cycle 10 9 true (0),
.cycle 7 11 true (-2),
.cycle 12 10 true (0),
.cycle 69 53 false (4),
.last 17 (4,true),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩,
.cycle 10 11 true (-1),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 20 39 false (3),
.last 20 (4,true),
.last 17 (4,true),
.cycle 9 13 true (-1),
.cycle 10 9 true (0),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 5 18 false (3),
.cycle 15 2 true (0),
.last 17 (4,true),
.cycle 11 9 true (0)],
.split 15 (1,true) [.cycle 10 37 false (2),
.cycle 15 16 false (-1),
.cycle 12 20 true (-3),
.cycle 3 24 false (2),
.last 16 (4,true),
.cycle 12 37 false (2),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 7 10 true (-2),
.cycle 12 10 true (-1),
.last 30 (4,true),
.last 16 (4,true),
.localWindow ⟨0,0xf,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) .empty),(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .leaf .leaf) (.branch .leaf .leaf)),(.branch (.branch .leaf .leaf) (.branch .leaf .leaf))]⟩,
.cycle 12 12 true (-2),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 13 14 false (1),
.last 32 (4,true),
.last 16 (4,true),
.cycle 9 12 true (-2),
.cycle 12 8 true (-1),
.localWindow ⟨0,0xd,0xf,#[(.branch (.branch .leaf .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),(.branch (.branch .empty .leaf) (.branch .leaf .leaf)),.leaf,(.branch (.branch .leaf .leaf) .empty),(.branch .leaf .leaf),.empty,(.branch (.branch .empty .leaf) (.branch .empty .leaf)),(.branch (.branch .empty .leaf) (.branch .empty .leaf))]⟩,
.cycle 5 14 false (2),
.cycle 14 2 true (-1),
.last 16 (4,true),
.cycle 11 8 true (-1)],
.cycle 11 2 true (1),
.cycle 11 4 true (1),
.cycle 11 3 true (1),
.cycle 11 1 true (1)]
def c39 : RootCert := ⟨p39, ext39, t39, by decide⟩

def certs : List RootCert := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39]
def rootTables : List PartialMachine := certs.map RootCert.parent
def openTables : List PartialMachine := certs.flatMap RootCert.external

theorem all_disposition (B : Nat) (hB : 10008 ≤ B)
    (p : PartialMachine) (hp : p ∈ rootTables)
    (m : Machine) (hm : compatible p m) :
    WeightedBound B m ∨ ∃ q ∈ openTables, compatible q m := by
  rcases List.mem_map.mp hp with ⟨c,hc,rfl⟩
  rcases disposition B hB c.external m c.parent c.tree 5 c.checked hm with hb | ⟨q,hq,hcompat⟩
  · exact Or.inl hb
  · exact Or.inr ⟨q,List.mem_flatMap.mpr ⟨c,hc,hq⟩,hcompat⟩

#print axioms all_disposition
end BB6.Agent26F412Residual1RA
