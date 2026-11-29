import RosterWeightedLongData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

def long_g200_i1_from_c100 : RelCfg := longCfg 5 329 9 15 4
theorem long_g200_i1_from_step100 : runR (table long_g200_i1_w.canon) 100 (some (root (perm long_g200_i1_w.f₁ 0))) = some long_g200_i1_from_c100 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some (root (perm long_g200_i1_w.f₁ 0)))).symm.trans (by decide)
def long_g200_i1_from_c200 : RelCfg := longCfg 3 20 5 65499 16
theorem long_g200_i1_from_step200 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c100) = some long_g200_i1_from_c200 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c100)).symm.trans (by decide)
def long_g200_i1_from_c300 : RelCfg := longCfg 1 9 4 252780 18
theorem long_g200_i1_from_step300 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c200) = some long_g200_i1_from_c300 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c200)).symm.trans (by decide)
def long_g200_i1_from_c400 : RelCfg := longCfg 1 9363 14 4094 12
theorem long_g200_i1_from_step400 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c300) = some long_g200_i1_from_c400 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c300)).symm.trans (by decide)
def long_g200_i1_from_c500 : RelCfg := longCfg 0 2 2 1073741238 30
theorem long_g200_i1_from_step500 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c400) = some long_g200_i1_from_c500 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c400)).symm.trans (by decide)
def long_g200_i1_from_c600 : RelCfg := longCfg 5 1348169 21 65535 16
theorem long_g200_i1_from_step600 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c500) = some long_g200_i1_from_c600 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c500)).symm.trans (by decide)
def long_g200_i1_from_c700 : RelCfg := longCfg 4 5392676 23 65526 16
theorem long_g200_i1_from_step700 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c600) = some long_g200_i1_from_c700 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c600)).symm.trans (by decide)
def long_g200_i1_from_c800 : RelCfg := longCfg 1 1 1 1097057360749 40
theorem long_g200_i1_from_step800 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c700) = some long_g200_i1_from_c800 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c700)).symm.trans (by decide)
def long_g200_i1_from_c900 : RelCfg := longCfg 4 613566756 30 1014 10
theorem long_g200_i1_from_step900 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c800) = some long_g200_i1_from_c900 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c800)).symm.trans (by decide)
def long_g200_i1_from_c1000 : RelCfg := longCfg 1 86282825 27 56172 16
theorem long_g200_i1_from_step1000 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c900) = some long_g200_i1_from_c1000 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c900)).symm.trans (by decide)
def long_g200_i1_from_c1100 : RelCfg := longCfg 2 38347922 26 262142 18
theorem long_g200_i1_from_step1100 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1000) = some long_g200_i1_from_c1100 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1000)).symm.trans (by decide)
def long_g200_i1_from_c1200 : RelCfg := longCfg 4 0 0 1125899906842038 50
theorem long_g200_i1_from_step1200 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1100) = some long_g200_i1_from_c1200 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1100)).symm.trans (by decide)
def long_g200_i1_from_c1300 : RelCfg := longCfg 1 0 0 18014398508882796 54
theorem long_g200_i1_from_step1300 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1200) = some long_g200_i1_from_c1300 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1200)).symm.trans (by decide)
def long_g200_i1_from_c1400 : RelCfg := longCfg 1 1 1 72057593999580013 56
theorem long_g200_i1_from_step1400 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1300) = some long_g200_i1_from_c1400 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1300)).symm.trans (by decide)
def long_g200_i1_from_c1500 : RelCfg := longCfg 3 149796 18 274877904603 38
theorem long_g200_i1_from_step1500 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1400) = some long_g200_i1_from_c1500 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1400)).symm.trans (by decide)
def long_g200_i1_from_c1600 : RelCfg := longCfg 1 146 8 1125899868494701 50
theorem long_g200_i1_from_step1600 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1500) = some long_g200_i1_from_c1600 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1500)).symm.trans (by decide)
def long_g200_i1_from_c1700 : RelCfg := longCfg 5 5522100809 33 268435419 28
theorem long_g200_i1_from_step1700 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1600) = some long_g200_i1_from_c1700 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1600)).symm.trans (by decide)
def long_g200_i1_from_c1800 : RelCfg := longCfg 1 9817068105 34 67108716 26
theorem long_g200_i1_from_step1800 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1700) = some long_g200_i1_from_c1800 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1700)).symm.trans (by decide)
def long_g200_i1_from_c1900 : RelCfg := longCfg 0 1380525202 31 4294929846 32
theorem long_g200_i1_from_step1900 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1800) = some long_g200_i1_from_c1900 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1800)).symm.trans (by decide)
def long_g200_i1_from_c2000 : RelCfg := longCfg 1 153391689 28 17179269996 34
theorem long_g200_i1_from_step2000 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1900) = some long_g200_i1_from_c2000 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c1900)).symm.trans (by decide)
def long_g200_i1_from_c2100 : RelCfg := longCfg 0 88353612946 37 268398006 28
theorem long_g200_i1_from_step2100 : runR (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c2000) = some long_g200_i1_from_c2100 :=
  (fastRun_eq (table long_g200_i1_w.canon) 100 (some long_g200_i1_from_c2000)).symm.trans (by decide)
theorem long_g200_i1_from_step2140 : runR (table long_g200_i1_w.canon) 40 (some long_g200_i1_from_c2100) = some long_g200_i1_common :=
  (fastRun_eq (table long_g200_i1_w.canon) 40 (some long_g200_i1_from_c2100)).symm.trans (by decide)
theorem long_g200_i1_from_run0_200 : runR (table long_g200_i1_w.canon) 200 (some (root (perm long_g200_i1_w.f₁ 0))) = some long_g200_i1_from_c200 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some (root (perm long_g200_i1_w.f₁ 0))) long_g200_i1_from_c100 long_g200_i1_from_c200 long_g200_i1_from_step100 long_g200_i1_from_step200
theorem long_g200_i1_from_run300_500 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_from_c300) = some long_g200_i1_from_c500 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_from_c300) long_g200_i1_from_c400 long_g200_i1_from_c500 long_g200_i1_from_step400 long_g200_i1_from_step500
theorem long_g200_i1_from_run200_500 : runR (table long_g200_i1_w.canon) 300 (some long_g200_i1_from_c200) = some long_g200_i1_from_c500 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 200 (some long_g200_i1_from_c200) long_g200_i1_from_c300 long_g200_i1_from_c500 long_g200_i1_from_step300 long_g200_i1_from_run300_500
theorem long_g200_i1_from_run0_500 : runR (table long_g200_i1_w.canon) 500 (some (root (perm long_g200_i1_w.f₁ 0))) = some long_g200_i1_from_c500 := by
  exact runR_compose (table long_g200_i1_w.canon) 200 300 (some (root (perm long_g200_i1_w.f₁ 0))) long_g200_i1_from_c200 long_g200_i1_from_c500 long_g200_i1_from_run0_200 long_g200_i1_from_run200_500
theorem long_g200_i1_from_run600_800 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_from_c600) = some long_g200_i1_from_c800 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_from_c600) long_g200_i1_from_c700 long_g200_i1_from_c800 long_g200_i1_from_step700 long_g200_i1_from_step800
theorem long_g200_i1_from_run500_800 : runR (table long_g200_i1_w.canon) 300 (some long_g200_i1_from_c500) = some long_g200_i1_from_c800 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 200 (some long_g200_i1_from_c500) long_g200_i1_from_c600 long_g200_i1_from_c800 long_g200_i1_from_step600 long_g200_i1_from_run600_800
theorem long_g200_i1_from_run900_1100 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_from_c900) = some long_g200_i1_from_c1100 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_from_c900) long_g200_i1_from_c1000 long_g200_i1_from_c1100 long_g200_i1_from_step1000 long_g200_i1_from_step1100
theorem long_g200_i1_from_run800_1100 : runR (table long_g200_i1_w.canon) 300 (some long_g200_i1_from_c800) = some long_g200_i1_from_c1100 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 200 (some long_g200_i1_from_c800) long_g200_i1_from_c900 long_g200_i1_from_c1100 long_g200_i1_from_step900 long_g200_i1_from_run900_1100
theorem long_g200_i1_from_run500_1100 : runR (table long_g200_i1_w.canon) 600 (some long_g200_i1_from_c500) = some long_g200_i1_from_c1100 := by
  exact runR_compose (table long_g200_i1_w.canon) 300 300 (some long_g200_i1_from_c500) long_g200_i1_from_c800 long_g200_i1_from_c1100 long_g200_i1_from_run500_800 long_g200_i1_from_run800_1100
theorem long_g200_i1_from_run0_1100 : runR (table long_g200_i1_w.canon) 1100 (some (root (perm long_g200_i1_w.f₁ 0))) = some long_g200_i1_from_c1100 := by
  exact runR_compose (table long_g200_i1_w.canon) 500 600 (some (root (perm long_g200_i1_w.f₁ 0))) long_g200_i1_from_c500 long_g200_i1_from_c1100 long_g200_i1_from_run0_500 long_g200_i1_from_run500_1100
theorem long_g200_i1_from_run1100_1300 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_from_c1100) = some long_g200_i1_from_c1300 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_from_c1100) long_g200_i1_from_c1200 long_g200_i1_from_c1300 long_g200_i1_from_step1200 long_g200_i1_from_step1300
theorem long_g200_i1_from_run1400_1600 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_from_c1400) = some long_g200_i1_from_c1600 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_from_c1400) long_g200_i1_from_c1500 long_g200_i1_from_c1600 long_g200_i1_from_step1500 long_g200_i1_from_step1600
theorem long_g200_i1_from_run1300_1600 : runR (table long_g200_i1_w.canon) 300 (some long_g200_i1_from_c1300) = some long_g200_i1_from_c1600 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 200 (some long_g200_i1_from_c1300) long_g200_i1_from_c1400 long_g200_i1_from_c1600 long_g200_i1_from_step1400 long_g200_i1_from_run1400_1600
theorem long_g200_i1_from_run1100_1600 : runR (table long_g200_i1_w.canon) 500 (some long_g200_i1_from_c1100) = some long_g200_i1_from_c1600 := by
  exact runR_compose (table long_g200_i1_w.canon) 200 300 (some long_g200_i1_from_c1100) long_g200_i1_from_c1300 long_g200_i1_from_c1600 long_g200_i1_from_run1100_1300 long_g200_i1_from_run1300_1600
theorem long_g200_i1_from_run1700_1900 : runR (table long_g200_i1_w.canon) 200 (some long_g200_i1_from_c1700) = some long_g200_i1_from_c1900 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 100 (some long_g200_i1_from_c1700) long_g200_i1_from_c1800 long_g200_i1_from_c1900 long_g200_i1_from_step1800 long_g200_i1_from_step1900
theorem long_g200_i1_from_run1600_1900 : runR (table long_g200_i1_w.canon) 300 (some long_g200_i1_from_c1600) = some long_g200_i1_from_c1900 := by
  exact runR_compose (table long_g200_i1_w.canon) 100 200 (some long_g200_i1_from_c1600) long_g200_i1_from_c1700 long_g200_i1_from_c1900 long_g200_i1_from_step1700 long_g200_i1_from_run1700_1900
theorem long_g200_i1_from_run2000_2140 : runR (table long_g200_i1_w.canon) 140 (some long_g200_i1_from_c2000) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 100 40 (some long_g200_i1_from_c2000) long_g200_i1_from_c2100 long_g200_i1_common long_g200_i1_from_step2100 long_g200_i1_from_step2140
theorem long_g200_i1_from_run1900_2140 : runR (table long_g200_i1_w.canon) 240 (some long_g200_i1_from_c1900) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 100 140 (some long_g200_i1_from_c1900) long_g200_i1_from_c2000 long_g200_i1_common long_g200_i1_from_step2000 long_g200_i1_from_run2000_2140
theorem long_g200_i1_from_run1600_2140 : runR (table long_g200_i1_w.canon) 540 (some long_g200_i1_from_c1600) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 300 240 (some long_g200_i1_from_c1600) long_g200_i1_from_c1900 long_g200_i1_common long_g200_i1_from_run1600_1900 long_g200_i1_from_run1900_2140
theorem long_g200_i1_from_run1100_2140 : runR (table long_g200_i1_w.canon) 1040 (some long_g200_i1_from_c1100) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 500 540 (some long_g200_i1_from_c1100) long_g200_i1_from_c1600 long_g200_i1_common long_g200_i1_from_run1100_1600 long_g200_i1_from_run1600_2140
theorem long_g200_i1_from_run0_2140 : runR (table long_g200_i1_w.canon) 2140 (some (root (perm long_g200_i1_w.f₁ 0))) = some long_g200_i1_common := by
  exact runR_compose (table long_g200_i1_w.canon) 1100 1040 (some (root (perm long_g200_i1_w.f₁ 0))) long_g200_i1_from_c1100 long_g200_i1_common long_g200_i1_from_run0_1100 long_g200_i1_from_run1100_2140

end BB6.RosterMerge
