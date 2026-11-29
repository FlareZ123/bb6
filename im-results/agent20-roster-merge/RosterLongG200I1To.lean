import RosterWeightedLongData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

def long_g200_i1_to_c100 : RelCfg := longCfg 2 1 1 28670 15
theorem long_g200_i1_to_step100 : runR (table long_g200_i1_w.canon) 100 (some (root (perm long_g200_i1_w.f₂ 0))) = some long_g200_i1_to_c100 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some (root (perm long_g200_i1_w.f₂ 0)))).symm.trans (by decide)
def long_g200_i1_to_c200 : RelCfg := longCfg 3 0 0 1816283 21
theorem long_g200_i1_to_step200 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c100) = some long_g200_i1_to_c200 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c100)).symm.trans (by decide)
def long_g200_i1_to_c300 : RelCfg := longCfg 0 2 2 8220086 23
theorem long_g200_i1_to_step300 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c200) = some long_g200_i1_to_c300 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c200)).symm.trans (by decide)
def long_g200_i1_to_c400 : RelCfg := longCfg 0 1316 11 917247 20
theorem long_g200_i1_to_step400 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c300) = some long_g200_i1_to_c400 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c300)).symm.trans (by decide)
def long_g200_i1_to_c500 : RelCfg := longCfg 1 9362 14 3668991 22
theorem long_g200_i1_to_step500 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c400) = some long_g200_i1_to_c500 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c400)).symm.trans (by decide)
def long_g200_i1_to_c600 : RelCfg := longCfg 0 2 2 60112465334 36
theorem long_g200_i1_to_step600 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c500) = some long_g200_i1_to_c600 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c500)).symm.trans (by decide)
def long_g200_i1_to_c700 : RelCfg := longCfg 3 2340 12 234796763 28
theorem long_g200_i1_to_step700 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c600) = some long_g200_i1_to_c700 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c600)).symm.trans (by decide)
def long_g200_i1_to_c800 : RelCfg := longCfg 5 345131301 29 14043 14
theorem long_g200_i1_to_step800 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c700) = some long_g200_i1_to_c800 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c700)).symm.trans (by decide)
def long_g200_i1_to_c900 : RelCfg := longCfg 1 38347923 26 262143 18
theorem long_g200_i1_to_step900 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c800) = some long_g200_i1_to_c900 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c800)).symm.trans (by decide)
def long_g200_i1_to_c1000 : RelCfg := longCfg 0 613566610 30 16310 14
theorem long_g200_i1_to_step1000 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c900) = some long_g200_i1_to_c1000 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c900)).symm.trans (by decide)
def long_g200_i1_to_c1100 : RelCfg := longCfg 4 2396740 22 3894710 22
theorem long_g200_i1_to_step1100 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1000) = some long_g200_i1_to_c1100 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1000)).symm.trans (by decide)
def long_g200_i1_to_c1200 : RelCfg := longCfg 3 9817199177 34 7167 13
theorem long_g200_i1_to_step1200 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1100) = some long_g200_i1_to_c1200 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1100)).symm.trans (by decide)
def long_g200_i1_to_c1300 : RelCfg := longCfg 1 329 9 30786325544956 45
theorem long_g200_i1_to_step1300 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1200) = some long_g200_i1_to_c1300 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1200)).symm.trans (by decide)
def long_g200_i1_to_c1400 : RelCfg := longCfg 0 146 8 123145302179254 47
theorem long_g200_i1_to_step1400 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1300) = some long_g200_i1_to_c1400 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1300)).symm.trans (by decide)
def long_g200_i1_to_c1500 : RelCfg := longCfg 3 36 6 1970324834727643 51
theorem long_g200_i1_to_step1500 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1400) = some long_g200_i1_to_c1500 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1400)).symm.trans (by decide)
def long_g200_i1_to_c1600 : RelCfg := longCfg 4 613566758 30 469762047 29
theorem long_g200_i1_to_step1600 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1500) = some long_g200_i1_to_c1600 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1500)).symm.trans (by decide)
def long_g200_i1_to_c1700 : RelCfg := longCfg 1 2454266953 32 117440364 27
theorem long_g200_i1_to_step1700 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1600) = some long_g200_i1_to_c1700 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1600)).symm.trans (by decide)
def long_g200_i1_to_c1800 : RelCfg := longCfg 5 38347913 26 7516042971 33
theorem long_g200_i1_to_step1800 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1700) = some long_g200_i1_to_c1800 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1700)).symm.trans (by decide)
def long_g200_i1_to_c1900 : RelCfg := longCfg 3 9586996 24 30055184091 35
theorem long_g200_i1_to_step1900 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1800) = some long_g200_i1_to_c1900 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1800)).symm.trans (by decide)
def long_g200_i1_to_c2000 : RelCfg := longCfg 5 643370148205129 50 447 9
theorem long_g200_i1_to_step2000 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1900) = some long_g200_i1_to_c2000 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c1900)).symm.trans (by decide)
def long_g200_i1_to_c2100 : RelCfg := longCfg 3 613574948 30 460175067 29
theorem long_g200_i1_to_step2100 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2000) = some long_g200_i1_to_c2100 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2000)).symm.trans (by decide)
def long_g200_i1_to_c2200 : RelCfg := longCfg 3 39268422217 36 33554431 25
theorem long_g200_i1_to_step2200 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2100) = some long_g200_i1_to_c2200 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2100)).symm.trans (by decide)
def long_g200_i1_to_c2300 : RelCfg := longCfg 3 21065 15 562949953421018 49
theorem long_g200_i1_to_step2300 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2200) = some long_g200_i1_to_c2300 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2200)).symm.trans (by decide)
def long_g200_i1_to_c2400 : RelCfg := longCfg 4 345196836 29 34359738366 35
theorem long_g200_i1_to_step2400 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2300) = some long_g200_i1_to_c2400 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2300)).symm.trans (by decide)
def long_g200_i1_to_c2500 : RelCfg := longCfg 0 345056402 29 34359738294 35
theorem long_g200_i1_to_step2500 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2400) = some long_g200_i1_to_c2500 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2400)).symm.trans (by decide)
def long_g200_i1_to_c2600 : RelCfg := longCfg 4 1381124388 31 8589934518 33
theorem long_g200_i1_to_step2600 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2500) = some long_g200_i1_to_c2600 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2500)).symm.trans (by decide)
def long_g200_i1_to_c2700 : RelCfg := longCfg 0 84114 17 140737469181366 47
theorem long_g200_i1_to_step2700 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2600) = some long_g200_i1_to_c2700 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2600)).symm.trans (by decide)
def long_g200_i1_to_c2800 : RelCfg := longCfg 4 338212 19 35184352914870 45
theorem long_g200_i1_to_step2800 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2700) = some long_g200_i1_to_c2800 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2700)).symm.trans (by decide)
def long_g200_i1_to_c2900 : RelCfg := longCfg 5 87126479433 37 134217435 27
theorem long_g200_i1_to_step2900 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2800) = some long_g200_i1_to_c2900 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2800)).symm.trans (by decide)
def long_g200_i1_to_c3000 : RelCfg := longCfg 4 99270192679204 47 131070 17
theorem long_g200_i1_to_step3000 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2900) = some long_g200_i1_to_c3000 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c2900)).symm.trans (by decide)
def long_g200_i1_to_c3100 : RelCfg := longCfg 0 1487796305470610 51 8190 13
theorem long_g200_i1_to_step3100 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c3000) = some long_g200_i1_to_c3100 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_to_c3000)).symm.trans (by decide)
theorem long_g200_i1_to_step3149 : runR (table long_g200_i1_w.canon) 49 (some long_g200_i1_to_c3100) = some long_g200_i1_common :=
  (fastRun_eq (table long_g200_i1_w.canon) 49 (some long_g200_i1_to_c3100)).symm.trans (by decide)
theorem long_g200_i1_to_run0_200 : runR (table long_g200_i1_w.canon) 200 (some (root (perm long_g200_i1_w.f₂ 0))) = some long_g200_i1_to_c200 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some (root (perm long_g200_i1_w.f₂ 0))) long_g200_i1_to_c100 long_g200_i1_to_c200 long_g200_i1_to_step100 long_g200_i1_to_step200
theorem long_g200_i1_to_run200_400 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c200) = some long_g200_i1_to_c400 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c200) long_g200_i1_to_c300 long_g200_i1_to_c400 long_g200_i1_to_step300 long_g200_i1_to_step400
theorem long_g200_i1_to_run0_400 : runR (table long_g200_i1_w.canon) 400 (some (root (perm long_g200_i1_w.f₂ 0))) = some long_g200_i1_to_c400 := by
  exact runR_compose (table long_g200_i1_w.canon) 200 200 (some (root (perm long_g200_i1_w.f₂ 0))) long_g200_i1_to_c200 long_g200_i1_to_c400 long_g200_i1_to_run0_200 long_g200_i1_to_run200_400
theorem long_g200_i1_to_run400_600 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c400) = some long_g200_i1_to_c600 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c400) long_g200_i1_to_c500 long_g200_i1_to_c600 long_g200_i1_to_step500 long_g200_i1_to_step600
theorem long_g200_i1_to_run600_800 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c600) = some long_g200_i1_to_c800 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c600) long_g200_i1_to_c700 long_g200_i1_to_c800 long_g200_i1_to_step700 long_g200_i1_to_step800
theorem long_g200_i1_to_run400_800 : runR (table long_g200_i1_w.canon) 400 (some long_g200_i1_to_c400) = some long_g200_i1_to_c800 := by
  exact runR_compose (table long_g200_i1_w.canon) 200 200 (some long_g200_i1_to_c400) long_g200_i1_to_c600 long_g200_i1_to_c800 long_g200_i1_to_run400_600 long_g200_i1_to_run600_800
theorem long_g200_i1_to_run0_800 : runR (table long_g200_i1_w.canon) 800 (some (root (perm long_g200_i1_w.f₂ 0))) = some long_g200_i1_to_c800 := by
  exact runR_compose (table long_g200_i1_w.canon) 400 400 (some (root (perm long_g200_i1_w.f₂ 0))) long_g200_i1_to_c400 long_g200_i1_to_c800 long_g200_i1_to_run0_400 long_g200_i1_to_run400_800
theorem long_g200_i1_to_run800_1000 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c800) = some long_g200_i1_to_c1000 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c800) long_g200_i1_to_c900 long_g200_i1_to_c1000 long_g200_i1_to_step900 long_g200_i1_to_step1000
theorem long_g200_i1_to_run1000_1200 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c1000) = some long_g200_i1_to_c1200 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c1000) long_g200_i1_to_c1100 long_g200_i1_to_c1200 long_g200_i1_to_step1100 long_g200_i1_to_step1200
theorem long_g200_i1_to_run800_1200 : runR (table long_g200_i1_w.canon) 400 (some long_g200_i1_to_c800) = some long_g200_i1_to_c1200 := by
  exact runR_compose (table long_g200_i1_w.canon) 200 200 (some long_g200_i1_to_c800) long_g200_i1_to_c1000 long_g200_i1_to_c1200 long_g200_i1_to_run800_1000 long_g200_i1_to_run1000_1200
theorem long_g200_i1_to_run1200_1400 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c1200) = some long_g200_i1_to_c1400 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c1200) long_g200_i1_to_c1300 long_g200_i1_to_c1400 long_g200_i1_to_step1300 long_g200_i1_to_step1400
theorem long_g200_i1_to_run1400_1600 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c1400) = some long_g200_i1_to_c1600 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c1400) long_g200_i1_to_c1500 long_g200_i1_to_c1600 long_g200_i1_to_step1500 long_g200_i1_to_step1600
theorem long_g200_i1_to_run1200_1600 : runR (table long_g200_i1_w.canon) 400 (some long_g200_i1_to_c1200) = some long_g200_i1_to_c1600 := by
  exact runR_compose (table long_g200_i1_w.canon) 200 200 (some long_g200_i1_to_c1200) long_g200_i1_to_c1400 long_g200_i1_to_c1600 long_g200_i1_to_run1200_1400 long_g200_i1_to_run1400_1600
theorem long_g200_i1_to_run800_1600 : runR (table long_g200_i1_w.canon) 800 (some long_g200_i1_to_c800) = some long_g200_i1_to_c1600 := by
  exact runR_compose (table long_g200_i1_w.canon) 400 400 (some long_g200_i1_to_c800) long_g200_i1_to_c1200 long_g200_i1_to_c1600 long_g200_i1_to_run800_1200 long_g200_i1_to_run1200_1600
theorem long_g200_i1_to_run0_1600 : runR (table long_g200_i1_w.canon) 1600 (some (root (perm long_g200_i1_w.f₂ 0))) = some long_g200_i1_to_c1600 := by
  exact runR_compose (table long_g200_i1_w.canon) 800 800 (some (root (perm long_g200_i1_w.f₂ 0))) long_g200_i1_to_c800 long_g200_i1_to_c1600 long_g200_i1_to_run0_800 long_g200_i1_to_run800_1600
theorem long_g200_i1_to_run1600_1800 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c1600) = some long_g200_i1_to_c1800 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c1600) long_g200_i1_to_c1700 long_g200_i1_to_c1800 long_g200_i1_to_step1700 long_g200_i1_to_step1800
theorem long_g200_i1_to_run1800_2000 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c1800) = some long_g200_i1_to_c2000 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c1800) long_g200_i1_to_c1900 long_g200_i1_to_c2000 long_g200_i1_to_step1900 long_g200_i1_to_step2000
theorem long_g200_i1_to_run1600_2000 : runR (table long_g200_i1_w.canon) 400 (some long_g200_i1_to_c1600) = some long_g200_i1_to_c2000 := by
  exact runR_compose (table long_g200_i1_w.canon) 200 200 (some long_g200_i1_to_c1600) long_g200_i1_to_c1800 long_g200_i1_to_c2000 long_g200_i1_to_run1600_1800 long_g200_i1_to_run1800_2000
theorem long_g200_i1_to_run2000_2200 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c2000) = some long_g200_i1_to_c2200 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c2000) long_g200_i1_to_c2100 long_g200_i1_to_c2200 long_g200_i1_to_step2100 long_g200_i1_to_step2200
theorem long_g200_i1_to_run2200_2400 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c2200) = some long_g200_i1_to_c2400 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c2200) long_g200_i1_to_c2300 long_g200_i1_to_c2400 long_g200_i1_to_step2300 long_g200_i1_to_step2400
theorem long_g200_i1_to_run2000_2400 : runR (table long_g200_i1_w.canon) 400 (some long_g200_i1_to_c2000) = some long_g200_i1_to_c2400 := by
  exact runR_compose (table long_g200_i1_w.canon) 200 200 (some long_g200_i1_to_c2000) long_g200_i1_to_c2200 long_g200_i1_to_c2400 long_g200_i1_to_run2000_2200 long_g200_i1_to_run2200_2400
theorem long_g200_i1_to_run1600_2400 : runR (table long_g200_i1_w.canon) 800 (some long_g200_i1_to_c1600) = some long_g200_i1_to_c2400 := by
  exact runR_compose (table long_g200_i1_w.canon) 400 400 (some long_g200_i1_to_c1600) long_g200_i1_to_c2000 long_g200_i1_to_c2400 long_g200_i1_to_run1600_2000 long_g200_i1_to_run2000_2400
theorem long_g200_i1_to_run2400_2600 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c2400) = some long_g200_i1_to_c2600 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c2400) long_g200_i1_to_c2500 long_g200_i1_to_c2600 long_g200_i1_to_step2500 long_g200_i1_to_step2600
theorem long_g200_i1_to_run2600_2800 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c2600) = some long_g200_i1_to_c2800 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c2600) long_g200_i1_to_c2700 long_g200_i1_to_c2800 long_g200_i1_to_step2700 long_g200_i1_to_step2800
theorem long_g200_i1_to_run2400_2800 : runR (table long_g200_i1_w.canon) 400 (some long_g200_i1_to_c2400) = some long_g200_i1_to_c2800 := by
  exact runR_compose (table long_g200_i1_w.canon) 200 200 (some long_g200_i1_to_c2400) long_g200_i1_to_c2600 long_g200_i1_to_c2800 long_g200_i1_to_run2400_2600 long_g200_i1_to_run2600_2800
theorem long_g200_i1_to_run2800_3000 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_to_c2800) = some long_g200_i1_to_c3000 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_to_c2800) long_g200_i1_to_c2900 long_g200_i1_to_c3000 long_g200_i1_to_step2900 long_g200_i1_to_step3000
theorem long_g200_i1_to_run3000_3149 : runR (table long_g200_i1_w.canon) 149 (some long_g200_i1_to_c3000) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 100 49 (some long_g200_i1_to_c3000) long_g200_i1_to_c3100 long_g200_i1_common long_g200_i1_to_step3100 long_g200_i1_to_step3149
theorem long_g200_i1_to_run2800_3149 : runR (table long_g200_i1_w.canon) 349 (some long_g200_i1_to_c2800) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 200 149 (some long_g200_i1_to_c2800) long_g200_i1_to_c3000 long_g200_i1_common long_g200_i1_to_run2800_3000 long_g200_i1_to_run3000_3149
theorem long_g200_i1_to_run2400_3149 : runR (table long_g200_i1_w.canon) 749 (some long_g200_i1_to_c2400) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 400 349 (some long_g200_i1_to_c2400) long_g200_i1_to_c2800 long_g200_i1_common long_g200_i1_to_run2400_2800 long_g200_i1_to_run2800_3149
theorem long_g200_i1_to_run1600_3149 : runR (table long_g200_i1_w.canon) 1549 (some long_g200_i1_to_c1600) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 800 749 (some long_g200_i1_to_c1600) long_g200_i1_to_c2400 long_g200_i1_common long_g200_i1_to_run1600_2400 long_g200_i1_to_run2400_3149
theorem long_g200_i1_to_run0_3149 : runR (table long_g200_i1_w.canon) 3149 (some (root (perm long_g200_i1_w.f₂ 0))) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 1600 1549 (some (root (perm long_g200_i1_w.f₂ 0))) long_g200_i1_to_c1600 long_g200_i1_common long_g200_i1_to_run0_1600 long_g200_i1_to_run1600_3149

end BB6.RosterMerge
