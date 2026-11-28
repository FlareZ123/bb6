import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p16_23 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,true,5⟩)
abbrev p16_23_00 := refine p16_23 (5,true) (some ⟨false,false,0⟩)
def t16_23_00 : PartialAudit := .closed (.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 16777216, 524288, 1048576, 32768, 17039360, 16777216, 16777216, 8192, 16384, 32768, 18674120, 16777216, 16777216, 128, 256, 8, 262144, 16777216, 16777216, 16777216],[262144, 64, 16777216, 262144, 2048, 1048576, 16777216, 262144, 128, 262144, 8388608, 128, 18674120, 4096, 18674120, 18674120, 131072, 18674120, 262144, 64, 16777216, 16777216, 2048, 16777216, 16777216],30146418⟩)
theorem c16_23_00 : canonicalCheck 89 p16_23_00 6 t16_23_00 = true := by decide +kernel
theorem nr16_23_00 : canonicalResiduals p16_23_00 6 t16_23_00 = [] := by decide +kernel
abbrev p16_23_01 := refine p16_23 (5,true) (some ⟨false,false,1⟩)
def t16_23_01 : PartialAudit := .closed (.cycle 9 34 true (-1))
theorem c16_23_01 : canonicalCheck 89 p16_23_01 6 t16_23_01 = true := by decide +kernel
theorem nr16_23_01 : canonicalResiduals p16_23_01 6 t16_23_01 = [] := by decide +kernel
abbrev p16_23_02 := refine p16_23 (5,true) (some ⟨false,false,2⟩)
def t16_23_02 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 12 10 false (0),
.cycle 25 44 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.last 17 (5,false),
.cycle 11 65 false (3),
.cycle 78 4 true (-2),
.cycle 15 2 true (-2),
.cycle 11 59 false (3),
.last 18 (5,false),
.cycle 19 1 false (-1),
.cycle 9 8 false (1),
.cycle 12 6 false (0),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.last 17 (5,false),
.cycle 15 3 false (-1),
.cycle 11 53 false (3),
.cycle 12 5 false (0),
.cycle 5 12 false (1),
.last 18 (5,false),
.cycle 14 3 false (0)]))
theorem c16_23_02 : canonicalCheck 89 p16_23_02 6 t16_23_02 = true := by decide +kernel
theorem nr16_23_02 : canonicalResiduals p16_23_02 6 t16_23_02 = [] := by decide +kernel
abbrev p16_23_03 := refine p16_23 (5,true) (some ⟨false,false,3⟩)
def t16_23_03 : PartialAudit := .closed (.split 27 (4,false) (byMove [
.cycle 30 26 false (0),
.cycle 33 26 false (0),
.cycle 29 1 false (-3),
.cycle 28 1 false (-4),
.cycle 27 1 false (-3),
.last 28 (5,false),
.cycle 6 22 false (2),
.cycle 25 4 true (-3),
.cycle 26 2 true (-3),
.cycle 8 20 false (2),
.cycle 28 26 false (3),
.cycle 29 1 false (-3),
.cycle 9 19 false (2),
.cycle 12 17 false (2),
.cycle 7 21 false (2),
.cycle 28 1 false (-4),
.cycle 27 1 false (-3),
.last 28 (5,false),
.cycle 25 3 false (-1),
.cycle 10 18 false (2),
.cycle 12 16 false (2),
.cycle 5 23 false (2),
.cycle 20 89 false (3),
.cycle 14 14 false (2)]))
theorem c16_23_03 : canonicalCheck 89 p16_23_03 6 t16_23_03 = true := by decide +kernel
theorem nr16_23_03 : canonicalResiduals p16_23_03 6 t16_23_03 = [] := by decide +kernel
abbrev p16_23_04 := refine p16_23 (5,true) (some ⟨false,false,4⟩)
def t16_23_04 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 1048576, 524288, 1048576, 32768, 17039360, 16777216, 128, 8192, 16384, 32768, 18674120, 16777216, 18674120, 128, 256, 8, 262144, 16777216, 16777216, 16777216],[262144, 64, 16777216, 262144, 2048, 16777216, 16777216, 262144, 128, 262144, 8388608, 128, 18674120, 4096, 18674120, 18674120, 131072, 18674120, 262144, 64, 16777216, 16777216, 2048, 16777216, 16777216],30144338⟩,
.cycle 9 42 true (-1),
.last 18 (4,false),
.last 31 (4,false),
.cycle 15 2 true (-1),
.last 18 (4,false),
.cycle 6 50 true (-1),
.last 20 (4,false),
.last 18 (4,false),
.cycle 8 42 true (-1),
.last 23 (4,false),
.last 18 (4,false),
.cycle 6 11 false (1),
.last 20 (4,false),
.last 18 (4,false),
.cycle 8 9 false (1),
.cycle 13 4 true (-1),
.last 18 (4,false),
.cycle 11 6 true (-1),
.cycle 10 34 true (-1),
.cycle 12 30 true (-1),
.last 20 (4,false),
.last 23 (4,false),
.cycle 25 1 true (3)]))
theorem c16_23_04 : canonicalCheck 89 p16_23_04 6 t16_23_04 = true := by decide +kernel
theorem nr16_23_04 : canonicalResiduals p16_23_04 6 t16_23_04 = [] := by decide +kernel
abbrev p16_23_05 := refine p16_23 (5,true) (some ⟨false,false,5⟩)
def t16_23_05 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 false (3),
.cycle 8 13 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 0 39 false (3),
.cycle 8 25 false (2),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.last 17 (4,false),
.cycle 26 1 true (2),
.cycle 11 26 false (1),
.cycle 12 6 false (0),
.cycle 11 30 false (1),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.last 34 (4,false),
.cycle 1 29 false (3),
.cycle 8 12 false (1),
.cycle 8 10 false (1),
.last 17 (4,false),
.cycle 49 1 true (-5)]))
theorem c16_23_05 : canonicalCheck 89 p16_23_05 6 t16_23_05 = true := by decide +kernel
theorem nr16_23_05 : canonicalResiduals p16_23_05 6 t16_23_05 = [] := by decide +kernel
abbrev p16_23_06 := refine p16_23 (5,true) (some ⟨false,true,0⟩)
def t16_23_06 : PartialAudit := .closed (.cycle 6 42 true (-1))
theorem c16_23_06 : canonicalCheck 89 p16_23_06 6 t16_23_06 = true := by decide +kernel
theorem nr16_23_06 : canonicalResiduals p16_23_06 6 t16_23_06 = [] := by decide +kernel
abbrev p16_23_07 := refine p16_23 (5,true) (some ⟨false,true,1⟩)
def t16_23_07 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.far false 1 ⟨0,[0, 0],[2, 4, 8, 1, 6, 64, 64],[1, 1, 3, 1, 32, 2, 64],96⟩,
.cycle 9 50 true (-1),
.cycle 22 1 false (-2),
.cycle 36 1 false (-4),
.last 20 (5,false),
.cycle 12 42 true (-1),
.cycle 6 58 true (-1),
.cycle 15 4 true (0),
.cycle 17 2 true (0),
.cycle 8 50 true (-1),
.cycle 13 18 true (-1),
.cycle 14 26 true (0),
.cycle 6 13 false (2),
.cycle 12 12 false (2),
.cycle 7 14 false (2),
.cycle 8 11 false (2),
.cycle 13 6 true (-1),
.last 24 (5,false),
.cycle 11 8 true (-1),
.cycle 10 42 true (-1),
.cycle 12 34 true (-1),
.cycle 5 18 false (2),
.cycle 13 18 true (-1),
.cycle 14 26 true (0)]))
theorem c16_23_07 : canonicalCheck 89 p16_23_07 6 t16_23_07 = true := by decide +kernel
theorem nr16_23_07 : canonicalResiduals p16_23_07 6 t16_23_07 = [] := by decide +kernel
abbrev p16_23_08 := refine p16_23 (5,true) (some ⟨false,true,2⟩)
def t16_23_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.far false 1 ⟨0,[0, 0],[2, 4, 8, 5, 14, 64, 64],[5, 1, 5, 5, 32, 4, 64],96⟩,
.cycle 9 42 true (-1),
.cycle 20 1 false (-2),
.cycle 32 1 false (-4),
.last 18 (5,false),
.cycle 7 50 true (-1),
.cycle 6 50 true (-1),
.cycle 15 4 true (0),
.cycle 15 2 true (0),
.cycle 8 42 true (-1),
.last 22 (5,false),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 5, 32, 64, 64],[5, 1, 4, 5, 32, 4, 64],112⟩,
.cycle 6 11 false (1),
.cycle 12 10 false (1),
.cycle 7 12 false (1),
.cycle 8 9 false (1),
.cycle 13 4 true (-1),
.last 20 (5,false),
.cycle 11 6 true (-1),
.cycle 10 34 true (-1),
.cycle 12 34 true (-1),
.cycle 5 16 false (1),
.last 22 (5,false),
.cycle 14 24 true (-1)]))
theorem c16_23_08 : canonicalCheck 89 p16_23_08 6 t16_23_08 = true := by decide +kernel
theorem nr16_23_08 : canonicalResiduals p16_23_08 6 t16_23_08 = [] := by decide +kernel
abbrev p16_23_09 := refine p16_23 (5,true) (some ⟨false,true,3⟩)
def t16_23_09 : PartialAudit := .closed (.cycle 8 34 true (-1))
theorem c16_23_09 : canonicalCheck 89 p16_23_09 6 t16_23_09 = true := by decide +kernel
theorem nr16_23_09 : canonicalResiduals p16_23_09 6 t16_23_09 = [] := by decide +kernel
abbrev p16_23_10 := refine p16_23 (5,true) (some ⟨false,true,4⟩)
def t16_23_10 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.last 38 (4,false),
.last 28 (4,false),
.last 20 (4,false),
.last 36 (4,false),
.cycle 17 2 true (3),
.last 20 (4,false),
.cycle 0 19 true (-1),
.last 32 (4,false),
.cycle 8 15 true (-1),
.last 30 (4,false),
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 15 11 true (1),
.last 22 (4,false),
.last 20 (4,false),
.cycle 15 9 true (1),
.last 21 (4,false),
.cycle 16 3 true (2),
.last 33 (4,false),
.last 26 (4,false),
.cycle 2 17 true (-1),
.last 32 (4,false),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c16_23_10 : canonicalCheck 89 p16_23_10 6 t16_23_10 = true := by decide +kernel
theorem nr16_23_10 : canonicalResiduals p16_23_10 6 t16_23_10 = [] := by decide +kernel
abbrev p16_23_11 := refine p16_23 (5,true) (some ⟨false,true,5⟩)
def t16_23_11 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 0 19 true (-1),
.cycle 15 14 true (1),
.far true 3 ⟨0,[0, 1, 2, 1, 2, 2],[256, 64, 512, 512, 262144, 4, 64, 64, 64, 512, 262144, 16384, 349504, 349504, 382784, 32768, 262144, 16384, 262144],[256, 1024, 1024, 64, 1024, 512, 256, 1024, 1024, 64, 64, 512, 16384, 349504, 65536, 4096, 349504, 382784, 262144],490512⟩,
.far true 4 ⟨0,[0, 1, 1, 2, 1, 3, 1, 3],[1048576, 262144, 32768, 512, 16777216, 8, 5505024, 5509120, 7602176, 32768, 16777216, 512, 5505024, 262144, 5505024, 2097152, 16777216, 512, 262144, 262144, 262144, 2097152, 16777216, 512, 16777216],[256, 4194304, 1024, 64, 64, 512, 16384, 5570560, 65536, 4096, 4096, 32768, 1048576, 4194304, 4194304, 262144, 262144, 2097152, 1048576, 4194304, 4194304, 262144, 262144, 2097152, 16777216],21059024⟩,
.last 19 (4,false),
.cycle 24 1 false (0),
.cycle 0 19 true (-1),
.cycle 15 14 true (1),
.far true 3 ⟨0,[0, 1, 2, 1, 2, 2],[256, 64, 512, 512, 262144, 512, 64, 64, 64, 512, 262144, 262144, 349504, 349504, 382784, 32768, 262144, 382784, 262144],[256, 1024, 1024, 64, 64, 512, 256, 1024, 1024, 64, 64, 512, 16384, 349504, 65536, 4096, 349504, 382784, 262144],490512⟩,
.far true 3 ⟨0,[0, 1, 2, 1, 2, 2],[256, 64, 512, 512, 262144, 512, 64, 64, 64, 512, 262144, 64, 349504, 349504, 382784, 32768, 262144, 382784, 262144],[256, 1024, 1024, 64, 64, 512, 256, 1024, 1024, 64, 64, 512, 16384, 349504, 65536, 4096, 349504, 382784, 262144],488464⟩,
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 14 17 true (0),
.cycle 17 5 true (3),
.cycle 14 19 true (0),
.far true 4 ⟨0,[0, 1, 1, 2, 1, 3, 1, 3],[1048576, 262144, 32768, 512, 16777216, 512, 5505024, 5505024, 7602176, 32768, 16777216, 32768, 5505024, 262144, 5505024, 2097152, 16777216, 2097152, 262144, 262144, 262144, 2097152, 16777216, 2097152, 16777216],[256, 4194304, 1024, 64, 4096, 32768, 16384, 5570560, 65536, 4096, 262144, 2097152, 1048576, 4194304, 4194304, 262144, 262144, 2097152, 1048576, 4194304, 4194304, 262144, 262144, 2097152, 16777216],21059024⟩,
.last 19 (4,false),
.cycle 29 1 false (5),
.last 27 (4,false),
.cycle 1 18 true (-1),
.cycle 15 13 true (1),
.cycle 16 10 true (2),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c16_23_11 : canonicalCheck 89 p16_23_11 6 t16_23_11 = true := by decide +kernel
theorem nr16_23_11 : canonicalResiduals p16_23_11 6 t16_23_11 = [] := by decide +kernel
abbrev p16_23_12 := refine p16_23 (5,true) (some ⟨true,false,0⟩)
def t16_23_12 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c16_23_12 : canonicalCheck 89 p16_23_12 6 t16_23_12 = true := by decide +kernel
theorem nr16_23_12 : canonicalResiduals p16_23_12 6 t16_23_12 = [] := by decide +kernel
abbrev p16_23_13 := refine p16_23 (5,true) (some ⟨true,false,1⟩)
def t16_23_13 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.cycle 10 14 false (1),
.cycle 10 18 false (1),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.last 19 (5,false),
.cycle 6 13 false (1),
.cycle 15 4 true (-2),
.cycle 17 2 true (-2),
.cycle 8 11 false (1),
.cycle 13 6 true (-2),
.cycle 12 9 false (0),
.cycle 9 10 false (1),
.cycle 12 8 false (0),
.cycle 7 12 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.last 19 (5,false),
.cycle 16 3 false (0),
.cycle 10 9 false (1),
.cycle 12 7 false (0),
.cycle 5 14 false (1),
.cycle 10 11 false (1),
.cycle 14 5 false (0)]))
theorem c16_23_13 : canonicalCheck 89 p16_23_13 6 t16_23_13 = true := by decide +kernel
theorem nr16_23_13 : canonicalResiduals p16_23_13 6 t16_23_13 = [] := by decide +kernel
abbrev p16_23_14 := refine p16_23 (5,true) (some ⟨true,false,2⟩)
def t16_23_14 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 12 10 false (0),
.cycle 12 14 false (0),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.last 17 (5,false),
.cycle 6 11 false (1),
.cycle 15 4 true (-2),
.cycle 15 2 true (-2),
.cycle 8 9 false (1),
.cycle 13 4 true (-2),
.cycle 7 11 false (1),
.cycle 9 8 false (1),
.cycle 12 6 false (0),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.last 17 (5,false),
.cycle 15 3 false (-1),
.cycle 10 7 false (1),
.cycle 12 5 false (0),
.cycle 5 12 false (1),
.cycle 12 7 false (0),
.cycle 14 3 false (0)]))
theorem c16_23_14 : canonicalCheck 89 p16_23_14 6 t16_23_14 = true := by decide +kernel
theorem nr16_23_14 : canonicalResiduals p16_23_14 6 t16_23_14 = [] := by decide +kernel
abbrev p16_23_15 := refine p16_23 (5,true) (some ⟨true,false,3⟩)
def t16_23_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c16_23_15 : canonicalCheck 89 p16_23_15 6 t16_23_15 = true := by decide +kernel
theorem nr16_23_15 : canonicalResiduals p16_23_15 6 t16_23_15 = [] := by decide +kernel
abbrev p16_23_16 := refine p16_23 (5,true) (some ⟨true,false,4⟩)
def t16_23_16 : PartialAudit := .closed (.cycle 13 2 true (-1))
theorem c16_23_16 : canonicalCheck 89 p16_23_16 6 t16_23_16 = true := by decide +kernel
theorem nr16_23_16 : canonicalResiduals p16_23_16 6 t16_23_16 = [] := by decide +kernel
abbrev p16_23_17 := refine p16_23 (5,true) (some ⟨true,false,5⟩)
def t16_23_17 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 14 8 false (0),
.cycle 14 12 false (0),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 6 11 false (1),
.last 20 (4,false),
.last 18 (4,false),
.cycle 8 9 false (1),
.cycle 13 4 true (-2),
.cycle 15 2 true (-2),
.cycle 9 8 false (1),
.cycle 12 6 false (0),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.last 19 (4,false),
.cycle 10 7 false (1),
.cycle 12 5 false (0),
.cycle 5 12 false (1),
.cycle 14 5 false (0),
.cycle 14 3 false (0)]))
theorem c16_23_17 : canonicalCheck 89 p16_23_17 6 t16_23_17 = true := by decide +kernel
theorem nr16_23_17 : canonicalResiduals p16_23_17 6 t16_23_17 = [] := by decide +kernel
abbrev p16_23_18 := refine p16_23 (5,true) (some ⟨true,true,0⟩)
def t16_23_18 : PartialAudit := .closed (.cycle 11 4 true (-1))
theorem c16_23_18 : canonicalCheck 89 p16_23_18 6 t16_23_18 = true := by decide +kernel
theorem nr16_23_18 : canonicalResiduals p16_23_18 6 t16_23_18 = [] := by decide +kernel
abbrev p16_23_19 := refine p16_23 (5,true) (some ⟨true,true,1⟩)
def t16_23_19 : PartialAudit := .closed (.cycle 10 26 true (-1))
theorem c16_23_19 : canonicalCheck 89 p16_23_19 6 t16_23_19 = true := by decide +kernel
theorem nr16_23_19 : canonicalResiduals p16_23_19 6 t16_23_19 = [] := by decide +kernel
abbrev p16_23_20 := refine p16_23 (5,true) (some ⟨true,true,2⟩)
def t16_23_20 : PartialAudit := .closed (.cycle 12 20 true (-1))
theorem c16_23_20 : canonicalCheck 89 p16_23_20 6 t16_23_20 = true := by decide +kernel
theorem nr16_23_20 : canonicalResiduals p16_23_20 6 t16_23_20 = [] := by decide +kernel
abbrev p16_23_21 := refine p16_23 (5,true) (some ⟨true,true,3⟩)
def t16_23_21 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.cycle 11 14 false (1),
.cycle 11 18 false (1),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.last 19 (5,false),
.cycle 6 13 false (1),
.cycle 16 4 true (-2),
.cycle 17 2 true (-2),
.cycle 8 11 false (1),
.cycle 13 6 true (-2),
.cycle 5 15 false (1),
.cycle 9 10 false (1),
.cycle 12 8 false (1),
.cycle 7 12 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.last 19 (5,false),
.cycle 16 3 false (0),
.cycle 10 9 false (1),
.cycle 12 7 false (1),
.cycle 5 14 false (1),
.cycle 11 11 false (1),
.cycle 14 5 false (1)]))
theorem c16_23_21 : canonicalCheck 89 p16_23_21 6 t16_23_21 = true := by decide +kernel
theorem nr16_23_21 : canonicalResiduals p16_23_21 6 t16_23_21 = [] := by decide +kernel
abbrev p16_23_22 := refine p16_23 (5,true) (some ⟨true,true,4⟩)
def t16_23_22 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 15 6 true (1),
.last 34 (4,false),
.last 22 (4,false),
.last 26 (4,false),
.cycle 17 2 true (3),
.last 20 (4,false),
.cycle 0 19 true (-1),
.last 32 (4,false),
.cycle 13 15 true (-1),
.last 30 (4,false),
.last 19 (4,false),
.cycle 18 1 true (4),
.last 25 (4,false),
.cycle 15 7 true (1),
.cycle 15 5 true (1),
.cycle 11 9 true (-1),
.last 21 (4,false),
.cycle 16 3 true (2),
.last 33 (4,false),
.last 32 (4,false),
.last 31 (4,false),
.cycle 11 10 true (-1),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c16_23_22 : canonicalCheck 89 p16_23_22 6 t16_23_22 = true := by decide +kernel
theorem nr16_23_22 : canonicalResiduals p16_23_22 6 t16_23_22 = [] := by decide +kernel
abbrev p16_23_23 := refine p16_23 (5,true) (some ⟨true,true,5⟩)
def t16_23_23 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 16 6 true (1),
.cycle 14 16 true (0),
.cycle 17 4 true (2),
.cycle 15 8 true (0),
.cycle 18 2 true (3),
.cycle 17 2 true (3),
.cycle 0 19 true (-1),
.cycle 15 14 true (1),
.cycle 14 15 true (0),
.cycle 14 12 true (0),
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 15 7 true (1),
.cycle 16 7 true (2),
.cycle 16 5 true (2),
.cycle 11 9 true (-1),
.cycle 17 3 true (3),
.cycle 16 3 true (2),
.cycle 14 15 true (0),
.cycle 14 14 true (0),
.cycle 14 13 true (0),
.cycle 11 10 true (-1),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c16_23_23 : canonicalCheck 89 p16_23_23 6 t16_23_23 = true := by decide +kernel
theorem nr16_23_23 : canonicalResiduals p16_23_23 6 t16_23_23 = [] := by decide +kernel
def k16_23 : Move → PartialAudit := byPartialMove [t16_23_00,t16_23_01,t16_23_02,t16_23_03,t16_23_04,t16_23_05,t16_23_06,t16_23_07,t16_23_08,t16_23_09,t16_23_10,t16_23_11,t16_23_12,t16_23_13,t16_23_14,t16_23_15,t16_23_16,t16_23_17,t16_23_18,t16_23_19,t16_23_20,t16_23_21,t16_23_22,t16_23_23]
def t16_23 : PartialAudit := .split 14 (5,true) k16_23
theorem q16_23 : zipQueryOK 89 p16_23 14 (5,true) = true := by decide
theorem ck16_23 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p16_23 (5,true) (some m)) (max 6 (m.next.val+1)) (k16_23 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_23_00
  · exact c16_23_06
  · exact c16_23_12
  · exact c16_23_18
  · exact c16_23_01
  · exact c16_23_07
  · exact c16_23_13
  · exact c16_23_19
  · exact c16_23_02
  · exact c16_23_08
  · exact c16_23_14
  · exact c16_23_20
  · exact c16_23_03
  · exact c16_23_09
  · exact c16_23_15
  · exact c16_23_21
  · exact c16_23_04
  · exact c16_23_10
  · exact c16_23_16
  · exact c16_23_22
  · exact c16_23_05
  · exact c16_23_11
  · exact c16_23_17
  · exact c16_23_23
theorem c16_23 : canonicalCheck 89 p16_23 6 t16_23 = true := by
  simp only [t16_23,canonicalCheck,q16_23,Bool.true_and]
  exact allMoves_of _ ck16_23
theorem nr16_23 : canonicalResiduals p16_23 6 t16_23 = [] := by
  unfold t16_23
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_23_00
  · exact nr16_23_06
  · exact nr16_23_12
  · exact nr16_23_18
  · exact nr16_23_01
  · exact nr16_23_07
  · exact nr16_23_13
  · exact nr16_23_19
  · exact nr16_23_02
  · exact nr16_23_08
  · exact nr16_23_14
  · exact nr16_23_20
  · exact nr16_23_03
  · exact nr16_23_09
  · exact nr16_23_15
  · exact nr16_23_21
  · exact nr16_23_04
  · exact nr16_23_10
  · exact nr16_23_16
  · exact nr16_23_22
  · exact nr16_23_05
  · exact nr16_23_11
  · exact nr16_23_17
  · exact nr16_23_23
end BB6.Agent19Raw40.Raw40C1LC1RA
