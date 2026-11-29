import RosterWeightedLongData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

def long_g23_i2_to_c100 : RelCfg := longCfg 0 0 0 27306 15
theorem long_g23_i2_to_step100 : runR (table long_g23_i2_w.canon) 100 (some (root (perm long_g23_i2_w.f₂ 0))) = some long_g23_i2_to_c100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some (root (perm long_g23_i2_w.f₂ 0)))).symm.trans (by decide)
def long_g23_i2_to_c200 : RelCfg := longCfg 3 171 8 5460 13
theorem long_g23_i2_to_step200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c100) = some long_g23_i2_to_c200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c100)).symm.trans (by decide)
def long_g23_i2_to_c300 : RelCfg := longCfg 1 1 1 8387924 23
theorem long_g23_i2_to_step300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c200) = some long_g23_i2_to_c300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c200)).symm.trans (by decide)
def long_g23_i2_to_c400 : RelCfg := longCfg 1 5 3 33510740 25
theorem long_g23_i2_to_step400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c300) = some long_g23_i2_to_c400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c300)).symm.trans (by decide)
def long_g23_i2_to_c500 : RelCfg := longCfg 3 1398101 21 2037 11
theorem long_g23_i2_to_step500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c400) = some long_g23_i2_to_c500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c400)).symm.trans (by decide)
def long_g23_i2_to_c600 : RelCfg := longCfg 4 89478484 27 117 7
theorem long_g23_i2_to_step600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c500) = some long_g23_i2_to_c600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c500)).symm.trans (by decide)
def long_g23_i2_to_c700 : RelCfg := longCfg 1 357913941 29 84 7
theorem long_g23_i2_to_step700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c600) = some long_g23_i2_to_c700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c600)).symm.trans (by decide)
def long_g23_i2_to_c800 : RelCfg := longCfg 3 366503875925 39 0 0
theorem long_g23_i2_to_step800 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c700) = some long_g23_i2_to_c800 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c700)).symm.trans (by decide)
def long_g23_i2_to_c900 : RelCfg := longCfg 2 2730 12 137438953471 37
theorem long_g23_i2_to_step900 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c800) = some long_g23_i2_to_c900 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c800)).symm.trans (by decide)
def long_g23_i2_to_c1000 : RelCfg := longCfg 2 699050 20 8589934591 33
theorem long_g23_i2_to_step1000 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c900) = some long_g23_i2_to_c1000 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c900)).symm.trans (by decide)
def long_g23_i2_to_c1100 : RelCfg := longCfg 2 170 8 140737488267947 47
theorem long_g23_i2_to_step1100 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1000) = some long_g23_i2_to_c1100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1000)).symm.trans (by decide)
def long_g23_i2_to_c1200 : RelCfg := longCfg 2 2 2 36028796929485483 55
theorem long_g23_i2_to_step1200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1100) = some long_g23_i2_to_c1200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1100)).symm.trans (by decide)
def long_g23_i2_to_c1300 : RelCfg := longCfg 2 2 2 144115186644200107 57
theorem long_g23_i2_to_step1300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1200) = some long_g23_i2_to_c1300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1200)).symm.trans (by decide)
def long_g23_i2_to_c1400 : RelCfg := longCfg 2 170 8 9007198896827051 53
theorem long_g23_i2_to_step1400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1300) = some long_g23_i2_to_c1400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1300)).symm.trans (by decide)
def long_g23_i2_to_c1500 : RelCfg := longCfg 2 699050 20 8796091624107 43
theorem long_g23_i2_to_step1500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1400) = some long_g23_i2_to_c1500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1400)).symm.trans (by decide)
def long_g23_i2_to_c1600 : RelCfg := longCfg 2 183251937962 38 134217643 27
theorem long_g23_i2_to_step1600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1500) = some long_g23_i2_to_c1600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1500)).symm.trans (by decide)
def long_g23_i2_to_c1700 : RelCfg := longCfg 2 699050 20 140737398876842 47
theorem long_g23_i2_to_step1700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1600) = some long_g23_i2_to_c1700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1600)).symm.trans (by decide)
def long_g23_i2_to_c1800 : RelCfg := longCfg 2 2730 12 36028705392994987 55
theorem long_g23_i2_to_step1800 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1700) = some long_g23_i2_to_c1800 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1700)).symm.trans (by decide)
def long_g23_i2_to_c1900 : RelCfg := longCfg 2 2932031007402 42 134216363 27
theorem long_g23_i2_to_step1900 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1800) = some long_g23_i2_to_c1900 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1800)).symm.trans (by decide)
def long_g23_i2_to_c2000 : RelCfg := longCfg 2 2730 12 576454888241408682 59
theorem long_g23_i2_to_step2000 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1900) = some long_g23_i2_to_c2000 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c1900)).symm.trans (by decide)
def long_g23_i2_to_c2100 : RelCfg := longCfg 2 178956970 28 8795735108267 43
theorem long_g23_i2_to_step2100 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2000) = some long_g23_i2_to_c2100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2000)).symm.trans (by decide)
def long_g23_i2_to_c2200 : RelCfg := longCfg 2 733007751850 40 8589585066 33
theorem long_g23_i2_to_step2200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2100) = some long_g23_i2_to_c2200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2100)).symm.trans (by decide)
def long_g23_i2_to_c2300 : RelCfg := longCfg 2 699050 20 9005733239237291 53
theorem long_g23_i2_to_step2300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2200) = some long_g23_i2_to_c2300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2200)).symm.trans (by decide)
def long_g23_i2_to_c2400 : RelCfg := longCfg 2 48038396025285290 56 524202 19
theorem long_g23_i2_to_step2400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2300) = some long_g23_i2_to_c2400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2300)).symm.trans (by decide)
def long_g23_i2_to_c2500 : RelCfg := longCfg 2 174762 18 144021363083618987 57
theorem long_g23_i2_to_step2500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2400) = some long_g23_i2_to_c2500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2400)).symm.trans (by decide)
def long_g23_i2_to_c2600 : RelCfg := longCfg 2 768614336404564650 60 130986 17
theorem long_g23_i2_to_step2600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2500) = some long_g23_i2_to_c2600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2500)).symm.trans (by decide)
def long_g23_i2_to_c2700 : RelCfg := longCfg 2 2796202 22 35934972026727083 55
theorem long_g23_i2_to_step2700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2600) = some long_g23_i2_to_c2700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2600)).symm.trans (by decide)
def long_g23_i2_to_c2800 : RelCfg := longCfg 2 3002399751580330 52 133868202 27
theorem long_g23_i2_to_step2800 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2700) = some long_g23_i2_to_c2800 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2700)).symm.trans (by decide)
def long_g23_i2_to_c2900 : RelCfg := longCfg 2 2863311530 32 139271472851627 47
theorem long_g23_i2_to_step2900 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2800) = some long_g23_i2_to_c2900 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2800)).symm.trans (by decide)
def long_g23_i2_to_c3000 : RelCfg := longCfg 2 2863311530 32 557085891406506 49
theorem long_g23_i2_to_step3000 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2900) = some long_g23_i2_to_c3000 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c2900)).symm.trans (by decide)
def long_g23_i2_to_c3100 : RelCfg := longCfg 2 187649984473770 48 8232020651 33
theorem long_g23_i2_to_step3100 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3000) = some long_g23_i2_to_c3100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3000)).symm.trans (by decide)
def long_g23_i2_to_c3200 : RelCfg := longCfg 2 0 0 9268431283712157006080682 83
theorem long_g23_i2_to_step3200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3100) = some long_g23_i2_to_c3200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3100)).symm.trans (by decide)
def long_g23_i2_to_c3300 : RelCfg := longCfg 2 787061080478274202282 70 6827 13
theorem long_g23_i2_to_step3300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3200) = some long_g23_i2_to_c3300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3200)).symm.trans (by decide)
def long_g23_i2_to_c3400 : RelCfg := longCfg 2 699050 20 7686143364045646507 63
theorem long_g23_i2_to_step3400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3300) = some long_g23_i2_to_c3400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3300)).symm.trans (by decide)
def long_g23_i2_to_c3500 : RelCfg := longCfg 2 48038396025285290 56 447392426 29
theorem long_g23_i2_to_step3500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3400) = some long_g23_i2_to_c3500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3400)).symm.trans (by decide)
def long_g23_i2_to_c3600 : RelCfg := longCfg 1 805950546409752783137453 80 340 9
theorem long_g23_i2_to_step3600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3500) = some long_g23_i2_to_c3600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3500)).symm.trans (by decide)
def long_g23_i2_to_c3700 : RelCfg := longCfg 4 12592977287652387236564 74 131061 17
theorem long_g23_i2_to_step3700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3600) = some long_g23_i2_to_c3700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3600)).symm.trans (by decide)
def long_g23_i2_to_c3800 : RelCfg := longCfg 3 50371909150609548989781 76 32757 15
theorem long_g23_i2_to_step3800 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3700) = some long_g23_i2_to_c3800 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3700)).symm.trans (by decide)
def long_g23_i2_to_c3900 : RelCfg := longCfg 1 201487636602438198580565 78 8148 13
theorem long_g23_i2_to_step3900 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3800) = some long_g23_i2_to_c3900 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3800)).symm.trans (by decide)
def long_g23_i2_to_c4000 : RelCfg := longCfg 4 3223802185639011848377684 82 501 9
theorem long_g23_i2_to_step4000 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3900) = some long_g23_i2_to_c4000 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c3900)).symm.trans (by decide)
def long_g23_i2_to_c4100 : RelCfg := longCfg 3 50371909150609727903061 76 32085 15
theorem long_g23_i2_to_step4100 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4000) = some long_g23_i2_to_c4100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4000)).symm.trans (by decide)
def long_g23_i2_to_c4200 : RelCfg := longCfg 4 46912496118440 46 32252341081429 45
theorem long_g23_i2_to_step4200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4100) = some long_g23_i2_to_c4200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4100)).symm.trans (by decide)
def long_g23_i2_to_c4300 : RelCfg := longCfg 1 12297829382473733461 64 89478484 27
theorem long_g23_i2_to_step4300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4200) = some long_g23_i2_to_c4300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4200)).symm.trans (by decide)
def long_g23_i2_to_c4400 : RelCfg := longCfg 3 51580834970271090616915285 86 21 5
theorem long_g23_i2_to_step4400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4300) = some long_g23_i2_to_c4400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4300)).symm.trans (by decide)
def long_g23_i2_to_c4500 : RelCfg := longCfg 4 11728124030292 44 562949953421311 49
theorem long_g23_i2_to_step4500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4400) = some long_g23_i2_to_c4500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4400)).symm.trans (by decide)
def long_g23_i2_to_c4600 : RelCfg := longCfg 3 11453246293 34 576460752303420757 59
theorem long_g23_i2_to_step4600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4500) = some long_g23_i2_to_c4600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4500)).symm.trans (by decide)
def long_g23_i2_to_c4700 : RelCfg := longCfg 1 187650029213013 48 35184372088828 45
theorem long_g23_i2_to_step4700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4600) = some long_g23_i2_to_c4700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4600)).symm.trans (by decide)
def long_g23_i2_to_c4800 : RelCfg := longCfg 4 3002411204826452 52 2199023255551 41
theorem long_g23_i2_to_step4800 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4700) = some long_g23_i2_to_c4800 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4700)).symm.trans (by decide)
def long_g23_i2_to_c4900 : RelCfg := longCfg 3 11453945173 34 576460752303248725 59
theorem long_g23_i2_to_step4900 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4800) = some long_g23_i2_to_c4900 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4800)).symm.trans (by decide)
def long_g23_i2_to_c5000 : RelCfg := longCfg 4 10922 14 604462909806581579601237 79
theorem long_g23_i2_to_step5000 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4900) = some long_g23_i2_to_c5000 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c4900)).symm.trans (by decide)
def long_g23_i2_to_c5100 : RelCfg := longCfg 1 11464430933 34 576460752300627284 59
theorem long_g23_i2_to_step5100 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5000) = some long_g23_i2_to_c5100 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5000)).symm.trans (by decide)
def long_g23_i2_to_c5200 : RelCfg := longCfg 3 11911375967573 44 562949953418581 49
theorem long_g23_i2_to_step5200 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5100) = some long_g23_i2_to_c5200 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5100)).symm.trans (by decide)
def long_g23_i2_to_c5300 : RelCfg := longCfg 1 11093 14 604462909795586463323476 79
theorem long_g23_i2_to_step5300 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5200) = some long_g23_i2_to_c5300 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5200)).symm.trans (by decide)
def long_g23_i2_to_c5400 : RelCfg := longCfg 4 15011998757901652 54 549755813845 39
theorem long_g23_i2_to_step5400 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5300) = some long_g23_i2_to_c5400 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5300)).symm.trans (by decide)
def long_g23_i2_to_c5500 : RelCfg := longCfg 4 12 4 618970019594651741424276821 89
theorem long_g23_i2_to_step5500 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5400) = some long_g23_i2_to_c5500 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5400)).symm.trans (by decide)
def long_g23_i2_to_c5600 : RelCfg := longCfg 2 44739240 26 37778931860025130702167 75
theorem long_g23_i2_to_step5600 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5500) = some long_g23_i2_to_c5600 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5500)).symm.trans (by decide)
def long_g23_i2_to_c5700 : RelCfg := longCfg 0 12009599006321320 54 140737488344406 47
theorem long_g23_i2_to_step5700 : runR (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5600) = some long_g23_i2_to_c5700 :=
  (fastRun_eq (table long_g23_i2_w.canon) 100 (some long_g23_i2_to_c5600)).symm.trans (by decide)
theorem long_g23_i2_to_step5744 : runR (table long_g23_i2_w.canon) 44 (some long_g23_i2_to_c5700) = some long_g23_i2_common :=
  (fastRun_eq (table long_g23_i2_w.canon) 44 (some long_g23_i2_to_c5700)).symm.trans (by decide)
theorem long_g23_i2_to_run100_300 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c100) = some long_g23_i2_to_c300 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c100) long_g23_i2_to_c200 long_g23_i2_to_c300 long_g23_i2_to_step200 long_g23_i2_to_step300
theorem long_g23_i2_to_run0_300 : runR (table long_g23_i2_w.canon) 300 (some (root (perm long_g23_i2_w.f₂ 0))) = some long_g23_i2_to_c300 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some (root (perm long_g23_i2_w.f₂ 0))) long_g23_i2_to_c100 long_g23_i2_to_c300 long_g23_i2_to_step100 long_g23_i2_to_run100_300
theorem long_g23_i2_to_run300_500 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c300) = some long_g23_i2_to_c500 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c300) long_g23_i2_to_c400 long_g23_i2_to_c500 long_g23_i2_to_step400 long_g23_i2_to_step500
theorem long_g23_i2_to_run500_700 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c500) = some long_g23_i2_to_c700 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c500) long_g23_i2_to_c600 long_g23_i2_to_c700 long_g23_i2_to_step600 long_g23_i2_to_step700
theorem long_g23_i2_to_run300_700 : runR (table long_g23_i2_w.canon) 400 (some long_g23_i2_to_c300) = some long_g23_i2_to_c700 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some long_g23_i2_to_c300) long_g23_i2_to_c500 long_g23_i2_to_c700 long_g23_i2_to_run300_500 long_g23_i2_to_run500_700
theorem long_g23_i2_to_run0_700 : runR (table long_g23_i2_w.canon) 700 (some (root (perm long_g23_i2_w.f₂ 0))) = some long_g23_i2_to_c700 := by
  exact runR_compose (table long_g23_i2_w.canon) 300 400 (some (root (perm long_g23_i2_w.f₂ 0))) long_g23_i2_to_c300 long_g23_i2_to_c700 long_g23_i2_to_run0_300 long_g23_i2_to_run300_700
theorem long_g23_i2_to_run800_1000 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c800) = some long_g23_i2_to_c1000 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c800) long_g23_i2_to_c900 long_g23_i2_to_c1000 long_g23_i2_to_step900 long_g23_i2_to_step1000
theorem long_g23_i2_to_run700_1000 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_to_c700) = some long_g23_i2_to_c1000 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_to_c700) long_g23_i2_to_c800 long_g23_i2_to_c1000 long_g23_i2_to_step800 long_g23_i2_to_run800_1000
theorem long_g23_i2_to_run1000_1200 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c1000) = some long_g23_i2_to_c1200 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c1000) long_g23_i2_to_c1100 long_g23_i2_to_c1200 long_g23_i2_to_step1100 long_g23_i2_to_step1200
theorem long_g23_i2_to_run1200_1400 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c1200) = some long_g23_i2_to_c1400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c1200) long_g23_i2_to_c1300 long_g23_i2_to_c1400 long_g23_i2_to_step1300 long_g23_i2_to_step1400
theorem long_g23_i2_to_run1000_1400 : runR (table long_g23_i2_w.canon) 400 (some long_g23_i2_to_c1000) = some long_g23_i2_to_c1400 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some long_g23_i2_to_c1000) long_g23_i2_to_c1200 long_g23_i2_to_c1400 long_g23_i2_to_run1000_1200 long_g23_i2_to_run1200_1400
theorem long_g23_i2_to_run700_1400 : runR (table long_g23_i2_w.canon) 700 (some long_g23_i2_to_c700) = some long_g23_i2_to_c1400 := by
  exact runR_compose (table long_g23_i2_w.canon) 300 400 (some long_g23_i2_to_c700) long_g23_i2_to_c1000 long_g23_i2_to_c1400 long_g23_i2_to_run700_1000 long_g23_i2_to_run1000_1400
theorem long_g23_i2_to_run0_1400 : runR (table long_g23_i2_w.canon) 1400 (some (root (perm long_g23_i2_w.f₂ 0))) = some long_g23_i2_to_c1400 := by
  exact runR_compose (table long_g23_i2_w.canon) 700 700 (some (root (perm long_g23_i2_w.f₂ 0))) long_g23_i2_to_c700 long_g23_i2_to_c1400 long_g23_i2_to_run0_700 long_g23_i2_to_run700_1400
theorem long_g23_i2_to_run1500_1700 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c1500) = some long_g23_i2_to_c1700 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c1500) long_g23_i2_to_c1600 long_g23_i2_to_c1700 long_g23_i2_to_step1600 long_g23_i2_to_step1700
theorem long_g23_i2_to_run1400_1700 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_to_c1400) = some long_g23_i2_to_c1700 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_to_c1400) long_g23_i2_to_c1500 long_g23_i2_to_c1700 long_g23_i2_to_step1500 long_g23_i2_to_run1500_1700
theorem long_g23_i2_to_run1700_1900 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c1700) = some long_g23_i2_to_c1900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c1700) long_g23_i2_to_c1800 long_g23_i2_to_c1900 long_g23_i2_to_step1800 long_g23_i2_to_step1900
theorem long_g23_i2_to_run1900_2100 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c1900) = some long_g23_i2_to_c2100 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c1900) long_g23_i2_to_c2000 long_g23_i2_to_c2100 long_g23_i2_to_step2000 long_g23_i2_to_step2100
theorem long_g23_i2_to_run1700_2100 : runR (table long_g23_i2_w.canon) 400 (some long_g23_i2_to_c1700) = some long_g23_i2_to_c2100 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some long_g23_i2_to_c1700) long_g23_i2_to_c1900 long_g23_i2_to_c2100 long_g23_i2_to_run1700_1900 long_g23_i2_to_run1900_2100
theorem long_g23_i2_to_run1400_2100 : runR (table long_g23_i2_w.canon) 700 (some long_g23_i2_to_c1400) = some long_g23_i2_to_c2100 := by
  exact runR_compose (table long_g23_i2_w.canon) 300 400 (some long_g23_i2_to_c1400) long_g23_i2_to_c1700 long_g23_i2_to_c2100 long_g23_i2_to_run1400_1700 long_g23_i2_to_run1700_2100
theorem long_g23_i2_to_run2100_2300 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c2100) = some long_g23_i2_to_c2300 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c2100) long_g23_i2_to_c2200 long_g23_i2_to_c2300 long_g23_i2_to_step2200 long_g23_i2_to_step2300
theorem long_g23_i2_to_run2300_2500 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c2300) = some long_g23_i2_to_c2500 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c2300) long_g23_i2_to_c2400 long_g23_i2_to_c2500 long_g23_i2_to_step2400 long_g23_i2_to_step2500
theorem long_g23_i2_to_run2100_2500 : runR (table long_g23_i2_w.canon) 400 (some long_g23_i2_to_c2100) = some long_g23_i2_to_c2500 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some long_g23_i2_to_c2100) long_g23_i2_to_c2300 long_g23_i2_to_c2500 long_g23_i2_to_run2100_2300 long_g23_i2_to_run2300_2500
theorem long_g23_i2_to_run2500_2700 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c2500) = some long_g23_i2_to_c2700 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c2500) long_g23_i2_to_c2600 long_g23_i2_to_c2700 long_g23_i2_to_step2600 long_g23_i2_to_step2700
theorem long_g23_i2_to_run2700_2900 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c2700) = some long_g23_i2_to_c2900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c2700) long_g23_i2_to_c2800 long_g23_i2_to_c2900 long_g23_i2_to_step2800 long_g23_i2_to_step2900
theorem long_g23_i2_to_run2500_2900 : runR (table long_g23_i2_w.canon) 400 (some long_g23_i2_to_c2500) = some long_g23_i2_to_c2900 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some long_g23_i2_to_c2500) long_g23_i2_to_c2700 long_g23_i2_to_c2900 long_g23_i2_to_run2500_2700 long_g23_i2_to_run2700_2900
theorem long_g23_i2_to_run2100_2900 : runR (table long_g23_i2_w.canon) 800 (some long_g23_i2_to_c2100) = some long_g23_i2_to_c2900 := by
  exact runR_compose (table long_g23_i2_w.canon) 400 400 (some long_g23_i2_to_c2100) long_g23_i2_to_c2500 long_g23_i2_to_c2900 long_g23_i2_to_run2100_2500 long_g23_i2_to_run2500_2900
theorem long_g23_i2_to_run1400_2900 : runR (table long_g23_i2_w.canon) 1500 (some long_g23_i2_to_c1400) = some long_g23_i2_to_c2900 := by
  exact runR_compose (table long_g23_i2_w.canon) 700 800 (some long_g23_i2_to_c1400) long_g23_i2_to_c2100 long_g23_i2_to_c2900 long_g23_i2_to_run1400_2100 long_g23_i2_to_run2100_2900
theorem long_g23_i2_to_run0_2900 : runR (table long_g23_i2_w.canon) 2900 (some (root (perm long_g23_i2_w.f₂ 0))) = some long_g23_i2_to_c2900 := by
  exact runR_compose (table long_g23_i2_w.canon) 1400 1500 (some (root (perm long_g23_i2_w.f₂ 0))) long_g23_i2_to_c1400 long_g23_i2_to_c2900 long_g23_i2_to_run0_1400 long_g23_i2_to_run1400_2900
theorem long_g23_i2_to_run3000_3200 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c3000) = some long_g23_i2_to_c3200 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c3000) long_g23_i2_to_c3100 long_g23_i2_to_c3200 long_g23_i2_to_step3100 long_g23_i2_to_step3200
theorem long_g23_i2_to_run2900_3200 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_to_c2900) = some long_g23_i2_to_c3200 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_to_c2900) long_g23_i2_to_c3000 long_g23_i2_to_c3200 long_g23_i2_to_step3000 long_g23_i2_to_run3000_3200
theorem long_g23_i2_to_run3200_3400 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c3200) = some long_g23_i2_to_c3400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c3200) long_g23_i2_to_c3300 long_g23_i2_to_c3400 long_g23_i2_to_step3300 long_g23_i2_to_step3400
theorem long_g23_i2_to_run3400_3600 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c3400) = some long_g23_i2_to_c3600 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c3400) long_g23_i2_to_c3500 long_g23_i2_to_c3600 long_g23_i2_to_step3500 long_g23_i2_to_step3600
theorem long_g23_i2_to_run3200_3600 : runR (table long_g23_i2_w.canon) 400 (some long_g23_i2_to_c3200) = some long_g23_i2_to_c3600 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some long_g23_i2_to_c3200) long_g23_i2_to_c3400 long_g23_i2_to_c3600 long_g23_i2_to_run3200_3400 long_g23_i2_to_run3400_3600
theorem long_g23_i2_to_run2900_3600 : runR (table long_g23_i2_w.canon) 700 (some long_g23_i2_to_c2900) = some long_g23_i2_to_c3600 := by
  exact runR_compose (table long_g23_i2_w.canon) 300 400 (some long_g23_i2_to_c2900) long_g23_i2_to_c3200 long_g23_i2_to_c3600 long_g23_i2_to_run2900_3200 long_g23_i2_to_run3200_3600
theorem long_g23_i2_to_run3700_3900 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c3700) = some long_g23_i2_to_c3900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c3700) long_g23_i2_to_c3800 long_g23_i2_to_c3900 long_g23_i2_to_step3800 long_g23_i2_to_step3900
theorem long_g23_i2_to_run3600_3900 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_to_c3600) = some long_g23_i2_to_c3900 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_to_c3600) long_g23_i2_to_c3700 long_g23_i2_to_c3900 long_g23_i2_to_step3700 long_g23_i2_to_run3700_3900
theorem long_g23_i2_to_run3900_4100 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c3900) = some long_g23_i2_to_c4100 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c3900) long_g23_i2_to_c4000 long_g23_i2_to_c4100 long_g23_i2_to_step4000 long_g23_i2_to_step4100
theorem long_g23_i2_to_run4100_4300 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c4100) = some long_g23_i2_to_c4300 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c4100) long_g23_i2_to_c4200 long_g23_i2_to_c4300 long_g23_i2_to_step4200 long_g23_i2_to_step4300
theorem long_g23_i2_to_run3900_4300 : runR (table long_g23_i2_w.canon) 400 (some long_g23_i2_to_c3900) = some long_g23_i2_to_c4300 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some long_g23_i2_to_c3900) long_g23_i2_to_c4100 long_g23_i2_to_c4300 long_g23_i2_to_run3900_4100 long_g23_i2_to_run4100_4300
theorem long_g23_i2_to_run3600_4300 : runR (table long_g23_i2_w.canon) 700 (some long_g23_i2_to_c3600) = some long_g23_i2_to_c4300 := by
  exact runR_compose (table long_g23_i2_w.canon) 300 400 (some long_g23_i2_to_c3600) long_g23_i2_to_c3900 long_g23_i2_to_c4300 long_g23_i2_to_run3600_3900 long_g23_i2_to_run3900_4300
theorem long_g23_i2_to_run2900_4300 : runR (table long_g23_i2_w.canon) 1400 (some long_g23_i2_to_c2900) = some long_g23_i2_to_c4300 := by
  exact runR_compose (table long_g23_i2_w.canon) 700 700 (some long_g23_i2_to_c2900) long_g23_i2_to_c3600 long_g23_i2_to_c4300 long_g23_i2_to_run2900_3600 long_g23_i2_to_run3600_4300
theorem long_g23_i2_to_run4400_4600 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c4400) = some long_g23_i2_to_c4600 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c4400) long_g23_i2_to_c4500 long_g23_i2_to_c4600 long_g23_i2_to_step4500 long_g23_i2_to_step4600
theorem long_g23_i2_to_run4300_4600 : runR (table long_g23_i2_w.canon) 300 (some long_g23_i2_to_c4300) = some long_g23_i2_to_c4600 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 200 (some long_g23_i2_to_c4300) long_g23_i2_to_c4400 long_g23_i2_to_c4600 long_g23_i2_to_step4400 long_g23_i2_to_run4400_4600
theorem long_g23_i2_to_run4600_4800 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c4600) = some long_g23_i2_to_c4800 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c4600) long_g23_i2_to_c4700 long_g23_i2_to_c4800 long_g23_i2_to_step4700 long_g23_i2_to_step4800
theorem long_g23_i2_to_run4800_5000 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c4800) = some long_g23_i2_to_c5000 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c4800) long_g23_i2_to_c4900 long_g23_i2_to_c5000 long_g23_i2_to_step4900 long_g23_i2_to_step5000
theorem long_g23_i2_to_run4600_5000 : runR (table long_g23_i2_w.canon) 400 (some long_g23_i2_to_c4600) = some long_g23_i2_to_c5000 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some long_g23_i2_to_c4600) long_g23_i2_to_c4800 long_g23_i2_to_c5000 long_g23_i2_to_run4600_4800 long_g23_i2_to_run4800_5000
theorem long_g23_i2_to_run4300_5000 : runR (table long_g23_i2_w.canon) 700 (some long_g23_i2_to_c4300) = some long_g23_i2_to_c5000 := by
  exact runR_compose (table long_g23_i2_w.canon) 300 400 (some long_g23_i2_to_c4300) long_g23_i2_to_c4600 long_g23_i2_to_c5000 long_g23_i2_to_run4300_4600 long_g23_i2_to_run4600_5000
theorem long_g23_i2_to_run5000_5200 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c5000) = some long_g23_i2_to_c5200 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c5000) long_g23_i2_to_c5100 long_g23_i2_to_c5200 long_g23_i2_to_step5100 long_g23_i2_to_step5200
theorem long_g23_i2_to_run5200_5400 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c5200) = some long_g23_i2_to_c5400 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c5200) long_g23_i2_to_c5300 long_g23_i2_to_c5400 long_g23_i2_to_step5300 long_g23_i2_to_step5400
theorem long_g23_i2_to_run5000_5400 : runR (table long_g23_i2_w.canon) 400 (some long_g23_i2_to_c5000) = some long_g23_i2_to_c5400 := by
  exact runR_compose (table long_g23_i2_w.canon) 200 200 (some long_g23_i2_to_c5000) long_g23_i2_to_c5200 long_g23_i2_to_c5400 long_g23_i2_to_run5000_5200 long_g23_i2_to_run5200_5400
theorem long_g23_i2_to_run5400_5600 : runR (table long_g23_i2_w.canon) 200 (some long_g23_i2_to_c5400) = some long_g23_i2_to_c5600 := by
  exact runR_compose (table long_g23_i2_w.canon) 100 100 (some long_g23_i2_to_c5400) long_g23_i2_to_c5500 long_g23_i2_to_c5600 long_g23_i2_to_step5500 long_g23_i2_to_step5600
theorem long_g23_i2_to_run5600_5744 : runR (table long_g23_i2_w.canon) 144 (some long_g23_i2_to_c5600) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 100 44 (some long_g23_i2_to_c5600) long_g23_i2_to_c5700 long_g23_i2_common long_g23_i2_to_step5700 long_g23_i2_to_step5744
theorem long_g23_i2_to_run5400_5744 : runR (table long_g23_i2_w.canon) 344 (some long_g23_i2_to_c5400) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 200 144 (some long_g23_i2_to_c5400) long_g23_i2_to_c5600 long_g23_i2_common long_g23_i2_to_run5400_5600 long_g23_i2_to_run5600_5744
theorem long_g23_i2_to_run5000_5744 : runR (table long_g23_i2_w.canon) 744 (some long_g23_i2_to_c5000) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 400 344 (some long_g23_i2_to_c5000) long_g23_i2_to_c5400 long_g23_i2_common long_g23_i2_to_run5000_5400 long_g23_i2_to_run5400_5744
theorem long_g23_i2_to_run4300_5744 : runR (table long_g23_i2_w.canon) 1444 (some long_g23_i2_to_c4300) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 700 744 (some long_g23_i2_to_c4300) long_g23_i2_to_c5000 long_g23_i2_common long_g23_i2_to_run4300_5000 long_g23_i2_to_run5000_5744
theorem long_g23_i2_to_run2900_5744 : runR (table long_g23_i2_w.canon) 2844 (some long_g23_i2_to_c2900) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 1400 1444 (some long_g23_i2_to_c2900) long_g23_i2_to_c4300 long_g23_i2_common long_g23_i2_to_run2900_4300 long_g23_i2_to_run4300_5744
theorem long_g23_i2_to_run0_5744 : runR (table long_g23_i2_w.canon) 5744 (some (root (perm long_g23_i2_w.f₂ 0))) = some long_g23_i2_common := by
  exact runR_compose (table long_g23_i2_w.canon) 2900 2844 (some (root (perm long_g23_i2_w.f₂ 0))) long_g23_i2_to_c2900 long_g23_i2_common long_g23_i2_to_run0_2900 long_g23_i2_to_run2900_5744

end BB6.RosterMerge
