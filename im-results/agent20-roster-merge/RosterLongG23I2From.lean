import RosterWeightedLongData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

def long_g23_i2_from_c100 : RelCfg := longCfg 1 43681 16 1 1
theorem long_g23_i2_from_step100 : runR (table long_g23_i2_w.canon) 100 (some (root (perm long_g23_i2_w.f₁ 0))) = some long_g23_i2_from_c100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some (root (perm long_g23_i2_w.f₁ 0)))).symm.trans (by decide)
def long_g23_i2_from_c200 : RelCfg := longCfg 1 2 2 251221 18
theorem long_g23_i2_from_step200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c100) = some long_g23_i2_from_c200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c100)).symm.trans (by decide)
def long_g23_i2_from_c300 : RelCfg := longCfg 2 22369626 25 0 0
theorem long_g23_i2_from_step300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c200) = some long_g23_i2_from_c300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c200)).symm.trans (by decide)
def long_g23_i2_from_c400 : RelCfg := longCfg 5 5593770 23 63 6
theorem long_g23_i2_from_step400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c300) = some long_g23_i2_from_c400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c300)).symm.trans (by decide)
def long_g23_i2_from_c500 : RelCfg := longCfg 2 109226 17 4095 12
theorem long_g23_i2_from_step500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c400) = some long_g23_i2_from_c500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c400)).symm.trans (by decide)
def long_g23_i2_from_c600 : RelCfg := longCfg 1 349521 19 262058 18
theorem long_g23_i2_from_step600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c500) = some long_g23_i2_from_c600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c500)).symm.trans (by decide)
def long_g23_i2_from_c700 : RelCfg := longCfg 2 5726622762 33 126 7
theorem long_g23_i2_from_step700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c600) = some long_g23_i2_from_c700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c600)).symm.trans (by decide)
def long_g23_i2_from_c800 : RelCfg := longCfg 1 91625974442 37 124 7
theorem long_g23_i2_from_step800 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c700) = some long_g23_i2_from_c800 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c700)).symm.trans (by decide)
def long_g23_i2_from_c900 : RelCfg := longCfg 3 357913963 29 131070 17
theorem long_g23_i2_from_step900 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c800) = some long_g23_i2_from_c900 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c800)).symm.trans (by decide)
def long_g23_i2_from_c1000 : RelCfg := longCfg 3 1398101 21 134214997 27
theorem long_g23_i2_from_step1000 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c900) = some long_g23_i2_from_c1000 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c900)).symm.trans (by decide)
def long_g23_i2_from_c1100 : RelCfg := longCfg 3 21845 15 34356942165 35
theorem long_g23_i2_from_step1100 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1000) = some long_g23_i2_from_c1100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1000)).symm.trans (by decide)
def long_g23_i2_from_c1200 : RelCfg := longCfg 4 0 0 562766701483349 49
theorem long_g23_i2_from_step1200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1100) = some long_g23_i2_from_c1200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1100)).symm.trans (by decide)
def long_g23_i2_from_c1300 : RelCfg := longCfg 1 21845 15 137259996500 37
theorem long_g23_i2_from_step1300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1200) = some long_g23_i2_from_c1300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1200)).symm.trans (by decide)
def long_g23_i2_from_c1400 : RelCfg := longCfg 4 91625968980 37 130389 17
theorem long_g23_i2_from_step1400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1300) = some long_g23_i2_from_c1400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1300)).symm.trans (by decide)
def long_g23_i2_from_c1500 : RelCfg := longCfg 3 22369621 25 2136298837 31
theorem long_g23_i2_from_step1500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1400) = some long_g23_i2_from_c1500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1400)).symm.trans (by decide)
def long_g23_i2_from_c1600 : RelCfg := longCfg 1 5461 13 8612841084244 43
theorem long_g23_i2_from_step1600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1500) = some long_g23_i2_from_c1600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1500)).symm.trans (by decide)
def long_g23_i2_from_c1700 : RelCfg := longCfg 4 93824992236884 47 1877 11
theorem long_g23_i2_from_step1700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1600) = some long_g23_i2_from_c1700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1600)).symm.trans (by decide)
def long_g23_i2_from_c1800 : RelCfg := longCfg 3 21 5 33026397267383637 55
theorem long_g23_i2_from_step1800 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1700) = some long_g23_i2_from_c1800 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1700)).symm.trans (by decide)
def long_g23_i2_from_c1900 : RelCfg := longCfg 1 22906492245 35 22369620 25
theorem long_g23_i2_from_step1900 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1800) = some long_g23_i2_from_c1900 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1800)).symm.trans (by decide)
def long_g23_i2_from_c2000 : RelCfg := longCfg 3 89478485 27 22906492245 35
theorem long_g23_i2_from_step2000 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1900) = some long_g23_i2_from_c2000 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c1900)).symm.trans (by decide)
def long_g23_i2_from_c2100 : RelCfg := longCfg 3 0 0 36893488147419103230 65
theorem long_g23_i2_from_step2100 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2000) = some long_g23_i2_from_c2100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2000)).symm.trans (by decide)
def long_g23_i2_from_c2200 : RelCfg := longCfg 2 2730 12 9223372036854775802 63
theorem long_g23_i2_from_step2200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2100) = some long_g23_i2_from_c2200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2100)).symm.trans (by decide)
def long_g23_i2_from_c2300 : RelCfg := longCfg 2 0 0 151115727451828645440171 77
theorem long_g23_i2_from_step2300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2200) = some long_g23_i2_from_c2300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2200)).symm.trans (by decide)
def long_g23_i2_from_c2400 : RelCfg := longCfg 2 699050 20 2305843009213693866 61
theorem long_g23_i2_from_step2400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2300) = some long_g23_i2_from_c2400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2300)).symm.trans (by decide)
def long_g23_i2_from_c2500 : RelCfg := longCfg 2 2863311530 32 2251799813685247 51
theorem long_g23_i2_from_step2500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2400) = some long_g23_i2_from_c2500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2400)).symm.trans (by decide)
def long_g23_i2_from_c2600 : RelCfg := longCfg 2 2863311530 32 9007199254740986 53
theorem long_g23_i2_from_step2600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2500) = some long_g23_i2_from_c2600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2500)).symm.trans (by decide)
def long_g23_i2_from_c2700 : RelCfg := longCfg 2 699050 20 147573952589676063402 67
theorem long_g23_i2_from_step2700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2600) = some long_g23_i2_from_c2700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2600)).symm.trans (by decide)
def long_g23_i2_from_c2800 : RelCfg := longCfg 2 0 0 154742504910671068346886827 87
theorem long_g23_i2_from_step2800 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2700) = some long_g23_i2_from_c2800 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2700)).symm.trans (by decide)
def long_g23_i2_from_c2900 : RelCfg := longCfg 2 174762 18 2361183241434733128363 71
theorem long_g23_i2_from_step2900 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2800) = some long_g23_i2_from_c2900 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2800)).symm.trans (by decide)
def long_g23_i2_from_c3000 : RelCfg := longCfg 2 2932031007402 42 562949953421227 49
theorem long_g23_i2_from_step3000 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2900) = some long_g23_i2_from_c3000 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c2900)).symm.trans (by decide)
def long_g23_i2_from_c3100 : RelCfg := longCfg 2 2730 12 2417851639228891845536426 81
theorem long_g23_i2_from_step3100 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3000) = some long_g23_i2_from_c3100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3000)).symm.trans (by decide)
def long_g23_i2_from_c3200 : RelCfg := longCfg 2 2796202 22 2361183241433390951083 71
theorem long_g23_i2_from_step3200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3100) = some long_g23_i2_from_c3200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3100)).symm.trans (by decide)
def long_g23_i2_from_c3300 : RelCfg := longCfg 2 3002399751580330 52 8796093022202 43
theorem long_g23_i2_from_step3300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3200) = some long_g23_i2_from_c3300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3200)).symm.trans (by decide)
def long_g23_i2_from_c3400 : RelCfg := longCfg 2 170 8 154742504910297234393442987 87
theorem long_g23_i2_from_step3400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3300) = some long_g23_i2_from_c3400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3300)).symm.trans (by decide)
def long_g23_i2_from_c3500 : RelCfg := longCfg 2 750599937895082 50 140737488353963 47
theorem long_g23_i2_from_step3500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3400) = some long_g23_i2_from_c3500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3400)).symm.trans (by decide)
def long_g23_i2_from_c3600 : RelCfg := longCfg 2 0 0 158456325026991446514278771371 97
theorem long_g23_i2_from_step3600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3500) = some long_g23_i2_from_c3600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3500)).symm.trans (by decide)
def long_g23_i2_from_c3700 : RelCfg := longCfg 2 187649984473770 48 2251799813597867 51
theorem long_g23_i2_from_step3700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3600) = some long_g23_i2_from_c3700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3600)).symm.trans (by decide)
def long_g23_i2_from_c3800 : RelCfg := longCfg 2 0 0 2535301200358076167933622135466 101
theorem long_g23_i2_from_step3800 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3700) = some long_g23_i2_from_c3800 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_from_c3700)).symm.trans (by decide)
theorem long_g23_i2_from_step3864 : runR (table long_g23_i2_w.canon) 64 (some long_g23_i2_from_c3800) = some long_g23_i2_common :=
  (fastRun_eq (table long_g23_i2_w.canon) 64 (some long_g23_i2_from_c3800)).symm.trans (by decide)
theorem long_g23_i2_from_run0_200 : runR (table long_g23_i2_w.canon) 200 (some (root (perm long_g23_i2_w.f₁ 0))) = some long_g23_i2_from_c200 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some (root (perm long_g23_i2_w.f₁ 0))) long_g23_i2_from_c100 long_g23_i2_from_c200 long_g23_i2_from_step100 long_g23_i2_from_step200
theorem long_g23_i2_from_run200_400 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c200) = some long_g23_i2_from_c400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c200) long_g23_i2_from_c300 long_g23_i2_from_c400 long_g23_i2_from_step300 long_g23_i2_from_step400
theorem long_g23_i2_from_run0_400 : runR (table long_g23_i2_w.canon) 400 (some (root (perm long_g23_i2_w.f₁ 0))) = some long_g23_i2_from_c400 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some (root (perm long_g23_i2_w.f₁ 0))) long_g23_i2_from_c200 long_g23_i2_from_c400 long_g23_i2_from_run0_200 long_g23_i2_from_run200_400
theorem long_g23_i2_from_run400_600 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c400) = some long_g23_i2_from_c600 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c400) long_g23_i2_from_c500 long_g23_i2_from_c600 long_g23_i2_from_step500 long_g23_i2_from_step600
theorem long_g23_i2_from_run700_900 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c700) = some long_g23_i2_from_c900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c700) long_g23_i2_from_c800 long_g23_i2_from_c900 long_g23_i2_from_step800 long_g23_i2_from_step900
theorem long_g23_i2_from_run600_900 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_from_c600) = some long_g23_i2_from_c900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_from_c600) long_g23_i2_from_c700 long_g23_i2_from_c900 long_g23_i2_from_step700 long_g23_i2_from_run700_900
theorem long_g23_i2_from_run400_900 : runR (table long_g23_i2_w.canon) 500 (some long_g23_i2_from_c400) = some long_g23_i2_from_c900 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 300 (some long_g23_i2_from_c400) long_g23_i2_from_c600 long_g23_i2_from_c900 long_g23_i2_from_run400_600 long_g23_i2_from_run600_900
theorem long_g23_i2_from_run0_900 : runR (table long_g23_i2_w.canon) 900 (some (root (perm long_g23_i2_w.f₁ 0))) = some long_g23_i2_from_c900 := by
  exact runR_compose (table long_g23_i2_w.canon) 400 500 (some (root (perm long_g23_i2_w.f₁ 0))) long_g23_i2_from_c400 long_g23_i2_from_c900 long_g23_i2_from_run0_400 long_g23_i2_from_run400_900
theorem long_g23_i2_from_run900_1100 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c900) = some long_g23_i2_from_c1100 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c900) long_g23_i2_from_c1000 long_g23_i2_from_c1100 long_g23_i2_from_step1000 long_g23_i2_from_step1100
theorem long_g23_i2_from_run1200_1400 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c1200) = some long_g23_i2_from_c1400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c1200) long_g23_i2_from_c1300 long_g23_i2_from_c1400 long_g23_i2_from_step1300 long_g23_i2_from_step1400
theorem long_g23_i2_from_run1100_1400 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_from_c1100) = some long_g23_i2_from_c1400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_from_c1100) long_g23_i2_from_c1200 long_g23_i2_from_c1400 long_g23_i2_from_step1200 long_g23_i2_from_run1200_1400
theorem long_g23_i2_from_run900_1400 : runR (table long_g23_i2_w.canon) 500 (some long_g23_i2_from_c900) = some long_g23_i2_from_c1400 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 300 (some long_g23_i2_from_c900) long_g23_i2_from_c1100 long_g23_i2_from_c1400 long_g23_i2_from_run900_1100 long_g23_i2_from_run1100_1400
theorem long_g23_i2_from_run1400_1600 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c1400) = some long_g23_i2_from_c1600 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c1400) long_g23_i2_from_c1500 long_g23_i2_from_c1600 long_g23_i2_from_step1500 long_g23_i2_from_step1600
theorem long_g23_i2_from_run1700_1900 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c1700) = some long_g23_i2_from_c1900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c1700) long_g23_i2_from_c1800 long_g23_i2_from_c1900 long_g23_i2_from_step1800 long_g23_i2_from_step1900
theorem long_g23_i2_from_run1600_1900 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_from_c1600) = some long_g23_i2_from_c1900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_from_c1600) long_g23_i2_from_c1700 long_g23_i2_from_c1900 long_g23_i2_from_step1700 long_g23_i2_from_run1700_1900
theorem long_g23_i2_from_run1400_1900 : runR (table long_g23_i2_w.canon) 500 (some long_g23_i2_from_c1400) = some long_g23_i2_from_c1900 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 300 (some long_g23_i2_from_c1400) long_g23_i2_from_c1600 long_g23_i2_from_c1900 long_g23_i2_from_run1400_1600 long_g23_i2_from_run1600_1900
theorem long_g23_i2_from_run900_1900 : runR (table long_g23_i2_w.canon) 1000 (some long_g23_i2_from_c900) = some long_g23_i2_from_c1900 := by
  exact runR_compose (table long_g23_i2_w.canon) 500 500 (some long_g23_i2_from_c900) long_g23_i2_from_c1400 long_g23_i2_from_c1900 long_g23_i2_from_run900_1400 long_g23_i2_from_run1400_1900
theorem long_g23_i2_from_run0_1900 : runR (table long_g23_i2_w.canon) 1900 (some (root (perm long_g23_i2_w.f₁ 0))) = some long_g23_i2_from_c1900 := by
  exact runR_compose (table long_g23_i2_w.canon) 900 1000 (some (root (perm long_g23_i2_w.f₁ 0))) long_g23_i2_from_c900 long_g23_i2_from_c1900 long_g23_i2_from_run0_900 long_g23_i2_from_run900_1900
theorem long_g23_i2_from_run1900_2100 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c1900) = some long_g23_i2_from_c2100 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c1900) long_g23_i2_from_c2000 long_g23_i2_from_c2100 long_g23_i2_from_step2000 long_g23_i2_from_step2100
theorem long_g23_i2_from_run2200_2400 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c2200) = some long_g23_i2_from_c2400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c2200) long_g23_i2_from_c2300 long_g23_i2_from_c2400 long_g23_i2_from_step2300 long_g23_i2_from_step2400
theorem long_g23_i2_from_run2100_2400 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_from_c2100) = some long_g23_i2_from_c2400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_from_c2100) long_g23_i2_from_c2200 long_g23_i2_from_c2400 long_g23_i2_from_step2200 long_g23_i2_from_run2200_2400
theorem long_g23_i2_from_run1900_2400 : runR (table long_g23_i2_w.canon) 500 (some long_g23_i2_from_c1900) = some long_g23_i2_from_c2400 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 300 (some long_g23_i2_from_c1900) long_g23_i2_from_c2100 long_g23_i2_from_c2400 long_g23_i2_from_run1900_2100 long_g23_i2_from_run2100_2400
theorem long_g23_i2_from_run2400_2600 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c2400) = some long_g23_i2_from_c2600 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c2400) long_g23_i2_from_c2500 long_g23_i2_from_c2600 long_g23_i2_from_step2500 long_g23_i2_from_step2600
theorem long_g23_i2_from_run2700_2900 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c2700) = some long_g23_i2_from_c2900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c2700) long_g23_i2_from_c2800 long_g23_i2_from_c2900 long_g23_i2_from_step2800 long_g23_i2_from_step2900
theorem long_g23_i2_from_run2600_2900 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_from_c2600) = some long_g23_i2_from_c2900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_from_c2600) long_g23_i2_from_c2700 long_g23_i2_from_c2900 long_g23_i2_from_step2700 long_g23_i2_from_run2700_2900
theorem long_g23_i2_from_run2400_2900 : runR (table long_g23_i2_w.canon) 500 (some long_g23_i2_from_c2400) = some long_g23_i2_from_c2900 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 300 (some long_g23_i2_from_c2400) long_g23_i2_from_c2600 long_g23_i2_from_c2900 long_g23_i2_from_run2400_2600 long_g23_i2_from_run2600_2900
theorem long_g23_i2_from_run1900_2900 : runR (table long_g23_i2_w.canon) 1000 (some long_g23_i2_from_c1900) = some long_g23_i2_from_c2900 := by
  exact runR_compose (table long_g23_i2_w.canon) 500 500 (some long_g23_i2_from_c1900) long_g23_i2_from_c2400 long_g23_i2_from_c2900 long_g23_i2_from_run1900_2400 long_g23_i2_from_run2400_2900
theorem long_g23_i2_from_run2900_3100 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c2900) = some long_g23_i2_from_c3100 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c2900) long_g23_i2_from_c3000 long_g23_i2_from_c3100 long_g23_i2_from_step3000 long_g23_i2_from_step3100
theorem long_g23_i2_from_run3200_3400 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c3200) = some long_g23_i2_from_c3400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c3200) long_g23_i2_from_c3300 long_g23_i2_from_c3400 long_g23_i2_from_step3300 long_g23_i2_from_step3400
theorem long_g23_i2_from_run3100_3400 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_from_c3100) = some long_g23_i2_from_c3400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_from_c3100) long_g23_i2_from_c3200 long_g23_i2_from_c3400 long_g23_i2_from_step3200 long_g23_i2_from_run3200_3400
theorem long_g23_i2_from_run2900_3400 : runR (table long_g23_i2_w.canon) 500 (some long_g23_i2_from_c2900) = some long_g23_i2_from_c3400 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 300 (some long_g23_i2_from_c2900) long_g23_i2_from_c3100 long_g23_i2_from_c3400 long_g23_i2_from_run2900_3100 long_g23_i2_from_run3100_3400
theorem long_g23_i2_from_run3400_3600 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_from_c3400) = some long_g23_i2_from_c3600 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_from_c3400) long_g23_i2_from_c3500 long_g23_i2_from_c3600 long_g23_i2_from_step3500 long_g23_i2_from_step3600
theorem long_g23_i2_from_run3700_3864 : runR (table long_g23_i2_w.canon) 164 (some long_g23_i2_from_c3700) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 100 64 (some long_g23_i2_from_c3700) long_g23_i2_from_c3800 long_g23_i2_common long_g23_i2_from_step3800 long_g23_i2_from_step3864
theorem long_g23_i2_from_run3600_3864 : runR (table long_g23_i2_w.canon) 264 (some long_g23_i2_from_c3600) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 100 164 (some long_g23_i2_from_c3600) long_g23_i2_from_c3700 long_g23_i2_common long_g23_i2_from_step3700 long_g23_i2_from_run3700_3864
theorem long_g23_i2_from_run3400_3864 : runR (table long_g23_i2_w.canon) 464 (some long_g23_i2_from_c3400) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 200 264 (some long_g23_i2_from_c3400) long_g23_i2_from_c3600 long_g23_i2_common long_g23_i2_from_run3400_3600 long_g23_i2_from_run3600_3864
theorem long_g23_i2_from_run2900_3864 : runR (table long_g23_i2_w.canon) 964 (some long_g23_i2_from_c2900) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 500 464 (some long_g23_i2_from_c2900) long_g23_i2_from_c3400 long_g23_i2_common long_g23_i2_from_run2900_3400 long_g23_i2_from_run3400_3864
theorem long_g23_i2_from_run1900_3864 : runR (table long_g23_i2_w.canon) 1964 (some long_g23_i2_from_c1900) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 1000 964 (some long_g23_i2_from_c1900) long_g23_i2_from_c2900 long_g23_i2_common long_g23_i2_from_run1900_2900 long_g23_i2_from_run2900_3864
theorem long_g23_i2_from_run0_3864 : runR (table long_g23_i2_w.canon) 3864 (some (root (perm long_g23_i2_w.f₁ 0))) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 1900 1964 (some (root (perm long_g23_i2_w.f₁ 0))) long_g23_i2_from_c1900 long_g23_i2_common long_g23_i2_from_run0_1900 long_g23_i2_from_run1900_3864

end BB6.RosterMerge
