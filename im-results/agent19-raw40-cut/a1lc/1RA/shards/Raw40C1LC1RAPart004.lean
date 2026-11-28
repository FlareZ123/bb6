import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p4_23 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,true,5⟩)
abbrev p4_23_00 := refine p4_23 (5,false) (some ⟨false,false,0⟩)
def t4_23_00 : PartialAudit := .closed (.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 1048576, 524288, 1048576, 32768, 17039360, 16777216, 128, 8192, 16384, 32768, 18674120, 16777216, 18674120, 128, 256, 8, 262144, 16777216, 16777216, 16777216],[262144, 64, 16777216, 262144, 2048, 16777216, 16777216, 262144, 128, 262144, 8388608, 16777216, 18674120, 4096, 18674120, 18674120, 131072, 16777216, 262144, 64, 16777216, 16777216, 2048, 16777216, 16777216],30144338⟩)
theorem c4_23_00 : canonicalCheck 89 p4_23_00 6 t4_23_00 = true := by decide +kernel
theorem nr4_23_00 : canonicalResiduals p4_23_00 6 t4_23_00 = [] := by decide +kernel
abbrev p4_23_01 := refine p4_23 (5,false) (some ⟨false,false,1⟩)
def t4_23_01 : PartialAudit := .closed (.cycle 9 34 true (-1))
theorem c4_23_01 : canonicalCheck 89 p4_23_01 6 t4_23_01 = true := by decide +kernel
theorem nr4_23_01 : canonicalResiduals p4_23_01 6 t4_23_01 = [] := by decide +kernel
abbrev p4_23_02 := refine p4_23 (5,false) (some ⟨false,false,2⟩)
def t4_23_02 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 0 17 false (3),
.cycle 8 13 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.cycle 19 1 false (-3),
.cycle 0 45 false (3),
.cycle 8 27 false (2),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.last 20 (5,true),
.cycle 19 1 false (-1),
.cycle 11 32 false (1),
.cycle 12 6 false (0),
.cycle 11 36 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.cycle 19 1 false (-3),
.cycle 19 41 false (1),
.cycle 1 33 false (3),
.cycle 8 12 false (1),
.cycle 8 10 false (1),
.last 20 (5,true),
.cycle 14 3 false (0)]))
theorem c4_23_02 : canonicalCheck 89 p4_23_02 6 t4_23_02 = true := by decide +kernel
theorem nr4_23_02 : canonicalResiduals p4_23_02 6 t4_23_02 = [] := by decide +kernel
abbrev p4_23_03 := refine p4_23 (5,false) (some ⟨false,false,3⟩)
def t4_23_03 : PartialAudit := .closed (.split 27 (4,false) (byMove [
.cycle 18 14 false (2),
.cycle 8 24 false (2),
.cycle 29 1 false (-3),
.cycle 28 1 false (-4),
.cycle 27 1 false (-3),
.cycle 29 1 false (-5),
.cycle 28 26 false (3),
.cycle 29 26 false (3),
.cycle 28 26 false (3),
.cycle 28 1 false (-2),
.last 30 (5,true),
.cycle 29 1 false (-3),
.cycle 16 12 false (2),
.cycle 11 30 false (2),
.cycle 15 14 false (2),
.cycle 28 1 false (-4),
.cycle 27 1 false (-3),
.cycle 29 1 false (-5),
.cycle 20 97 false (3),
.cycle 20 93 false (3),
.cycle 20 101 false (3),
.cycle 8 21 false (2),
.last 30 (5,true),
.cycle 14 14 false (2)]))
theorem c4_23_03 : canonicalCheck 89 p4_23_03 6 t4_23_03 = true := by decide +kernel
theorem nr4_23_03 : canonicalResiduals p4_23_03 6 t4_23_03 = [] := by decide +kernel
abbrev p4_23_04 := refine p4_23 (5,false) (some ⟨false,false,4⟩)
def t4_23_04 : PartialAudit := .closed (.cycle 13 2 true (-1))
theorem c4_23_04 : canonicalCheck 89 p4_23_04 6 t4_23_04 = true := by decide +kernel
theorem nr4_23_04 : canonicalResiduals p4_23_04 6 t4_23_04 = [] := by decide +kernel
abbrev p4_23_05 := refine p4_23 (5,false) (some ⟨false,false,5⟩)
def t4_23_05 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 29 (4,false),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 9 34 true (-1),
.cycle 17 22 true (0),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.last 16 (4,false),
.cycle 16 1 false (0),
.last 27 (4,false),
.cycle 12 5 false (0),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 16777216, 524288, 1048576, 32768, 17039360, 16777216, 128, 8192, 16384, 32768, 18674120, 16777216, 18674120, 128, 256, 8, 262144, 16777216, 16777216, 16777216],[262144, 64, 16777216, 262144, 2048, 262144, 16777216, 262144, 128, 262144, 8388608, 16777216, 18674120, 4096, 18674120, 18674120, 131072, 18674120, 262144, 64, 16777216, 16777216, 2048, 262144, 16777216],30144370⟩,
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 9 34 true (-1),
.cycle 12 30 true (-1),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 14 2 true (-1)]))
theorem c4_23_05 : canonicalCheck 89 p4_23_05 6 t4_23_05 = true := by decide +kernel
theorem nr4_23_05 : canonicalResiduals p4_23_05 6 t4_23_05 = [] := by decide +kernel
abbrev p4_23_06 := refine p4_23 (5,false) (some ⟨false,true,0⟩)
def t4_23_06 : PartialAudit := .closed (.cycle 6 42 true (-1))
theorem c4_23_06 : canonicalCheck 89 p4_23_06 6 t4_23_06 = true := by decide +kernel
theorem nr4_23_06 : canonicalResiduals p4_23_06 6 t4_23_06 = [] := by decide +kernel
abbrev p4_23_07 := refine p4_23 (5,false) (some ⟨false,true,1⟩)
def t4_23_07 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.cycle 23 34 true (-1),
.cycle 12 26 true (-1),
.cycle 22 1 false (-2),
.cycle 298 1 false (-6),
.cycle 12 26 true (-1),
.last 19 (5,true),
.cycle 9 26 true (-1),
.cycle 12 22 true (-1),
.cycle 7 30 true (-1),
.cycle 8 13 false (2),
.last 21 (5,true),
.cycle 14 26 true (0),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 1, 1, 2, 64],[1, 1, 2, 1, 32, 64, 64],64⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 15, 15, 2, 64],[15, 1, 15, 15, 32, 64, 64],64⟩,
.cycle 26 34 true (0),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 1, 1, 2, 64],[1, 1, 2, 1, 32, 64, 64],64⟩,
.last 20 (5,true),
.last 19 (5,true),
.cycle 9 26 true (-1),
.cycle 12 22 true (-1),
.cycle 7 30 true (-1),
.cycle 4 15 false (2),
.last 21 (5,true),
.cycle 14 26 true (0)]))
theorem c4_23_07 : canonicalCheck 89 p4_23_07 6 t4_23_07 = true := by decide +kernel
theorem nr4_23_07 : canonicalResiduals p4_23_07 6 t4_23_07 = [] := by decide +kernel
abbrev p4_23_08 := refine p4_23 (5,false) (some ⟨false,true,2⟩)
def t4_23_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 11 62 false (3),
.cycle 12 54 true (-1),
.cycle 20 1 false (-2),
.cycle 11 36 false (3),
.cycle 8 27 true (-1),
.last 17 (5,true),
.cycle 0 25 true (-1),
.cycle 8 36 true (-1),
.cycle 8 23 true (-1),
.cycle 8 11 false (1),
.last 19 (5,true),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 5, 32, 4, 64],[5, 1, 4, 5, 32, 64, 64],64⟩,
.cycle 6 11 false (1),
.cycle 30 116 false (4),
.cycle 28 80 false (3),
.cycle 8 9 false (1),
.last 18 (5,true),
.last 17 (5,true),
.cycle 25 22 true (1),
.cycle 12 44 true (-1),
.cycle 27 26 true (-1),
.cycle 4 13 false (2),
.last 19 (5,true),
.cycle 14 24 true (-1)]))
theorem c4_23_08 : canonicalCheck 89 p4_23_08 6 t4_23_08 = true := by decide +kernel
theorem nr4_23_08 : canonicalResiduals p4_23_08 6 t4_23_08 = [] := by decide +kernel
abbrev p4_23_09 := refine p4_23 (5,false) (some ⟨false,true,3⟩)
def t4_23_09 : PartialAudit := .closed (.cycle 8 34 true (-1))
theorem c4_23_09 : canonicalCheck 89 p4_23_09 6 t4_23_09 = true := by decide +kernel
theorem nr4_23_09 : canonicalResiduals p4_23_09 6 t4_23_09 = [] := by decide +kernel
abbrev p4_23_10 := refine p4_23 (5,false) (some ⟨false,true,4⟩)
def t4_23_10 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.last 49 (4,false),
.last 41 (4,false),
.last 18 (4,false),
.last 45 (4,false),
.last 21 (4,false),
.last 19 (4,false),
.last 45 (4,false),
.last 26 (4,false),
.last 18 (4,false),
.last 41 (4,false),
.last 19 (4,false),
.last 19 (4,false),
.last 39 (4,false),
.last 20 (4,false),
.last 18 (4,false),
.last 35 (4,false),
.cycle 15 2 true (1),
.cycle 14 4 true (0),
.last 23 (4,false),
.last 37 (4,false),
.last 20 (4,false),
.last 20 (4,false),
.last 19 (4,false),
.last 19 (4,false)]))
theorem c4_23_10 : canonicalCheck 89 p4_23_10 6 t4_23_10 = true := by decide +kernel
theorem nr4_23_10 : canonicalResiduals p4_23_10 6 t4_23_10 = [] := by decide +kernel
abbrev p4_23_11 := refine p4_23 (5,false) (some ⟨false,true,5⟩)
def t4_23_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 43 1 true (5),
.cycle 26 26 true (-1),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 22 1 true (2),
.cycle 0 26 true (-1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 8 19 true (-1),
.last 18 (4,false),
.cycle 18 1 true (4),
.cycle 9 34 true (-1),
.cycle 29 1 true (3),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 14 2 true (0),
.last 18 (4,false),
.cycle 1 21 true (-1),
.cycle 33 1 true (5),
.cycle 30 9 true (1),
.last 18 (4,false),
.cycle 18 1 true (4)]))
theorem c4_23_11 : canonicalCheck 89 p4_23_11 6 t4_23_11 = true := by decide +kernel
theorem nr4_23_11 : canonicalResiduals p4_23_11 6 t4_23_11 = [] := by decide +kernel
abbrev p4_23_12 := refine p4_23 (5,false) (some ⟨true,false,0⟩)
def t4_23_12 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c4_23_12 : canonicalCheck 89 p4_23_12 6 t4_23_12 = true := by decide +kernel
theorem nr4_23_12 : canonicalResiduals p4_23_12 6 t4_23_12 = [] := by decide +kernel
abbrev p4_23_13 := refine p4_23 (5,false) (some ⟨true,false,1⟩)
def t4_23_13 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.cycle 10 24 false (1),
.cycle 8 15 false (1),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.cycle 12 9 false (0),
.cycle 9 10 true (-2),
.cycle 12 8 true (-2),
.cycle 7 12 true (-2),
.cycle 19 1 false (-1),
.last 21 (5,true),
.cycle 12 9 false (0),
.cycle 10 22 false (1),
.cycle 12 8 false (0),
.cycle 10 24 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.cycle 12 9 false (0),
.cycle 10 15 false (1),
.cycle 10 13 false (1),
.cycle 10 17 false (1),
.cycle 8 12 false (1),
.last 21 (5,true),
.cycle 14 5 false (0)]))
theorem c4_23_13 : canonicalCheck 89 p4_23_13 6 t4_23_13 = true := by decide +kernel
theorem nr4_23_13 : canonicalResiduals p4_23_13 6 t4_23_13 = [] := by decide +kernel
abbrev p4_23_14 := refine p4_23 (5,false) (some ⟨true,false,2⟩)
def t4_23_14 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 12 18 false (1),
.cycle 8 13 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.cycle 12 21 false (0),
.cycle 9 8 true (-2),
.cycle 12 6 true (-2),
.cycle 7 10 true (-2),
.cycle 17 1 false (-1),
.last 19 (5,true),
.cycle 7 11 false (1),
.cycle 12 16 false (1),
.cycle 12 6 false (0),
.cycle 12 18 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.cycle 7 11 false (1),
.cycle 12 11 false (1),
.cycle 12 9 false (0),
.cycle 12 13 false (1),
.cycle 8 10 false (1),
.last 19 (5,true),
.cycle 14 3 false (0)]))
theorem c4_23_14 : canonicalCheck 89 p4_23_14 6 t4_23_14 = true := by decide +kernel
theorem nr4_23_14 : canonicalResiduals p4_23_14 6 t4_23_14 = [] := by decide +kernel
abbrev p4_23_15 := refine p4_23 (5,false) (some ⟨true,false,3⟩)
def t4_23_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c4_23_15 : canonicalCheck 89 p4_23_15 6 t4_23_15 = true := by decide +kernel
theorem nr4_23_15 : canonicalResiduals p4_23_15 6 t4_23_15 = [] := by decide +kernel
abbrev p4_23_16 := refine p4_23 (5,false) (some ⟨true,false,4⟩)
def t4_23_16 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 16777216, 524288, 1048576, 32768, 17039360, 16777216, 128, 8192, 16384, 32768, 18674120, 16777216, 18674120, 128, 256, 8, 262144, 16777216, 16777216, 16777216],[262144, 64, 16777216, 262144, 2048, 1048576, 16777216, 262144, 128, 262144, 8388608, 128, 18674120, 4096, 18674120, 18674120, 131072, 18674120, 262144, 64, 16777216, 16777216, 2048, 16777216, 16777216],30144370⟩,
.cycle 9 42 true (-1),
.last 18 (4,false),
.last 31 (4,false),
.cycle 13 4 true (-1),
.last 19 (4,false),
.cycle 6 50 true (-1),
.last 20 (4,false),
.last 18 (4,false),
.cycle 8 42 true (-1),
.last 23 (4,false),
.last 21 (4,false),
.cycle 6 11 false (1),
.last 20 (4,false),
.last 18 (4,false),
.cycle 8 9 false (1),
.cycle 15 2 true (-1),
.last 19 (4,false),
.cycle 11 6 true (-1),
.cycle 10 34 true (-1),
.cycle 12 30 true (-1),
.last 20 (4,false),
.last 23 (4,false),
.cycle 19 3 true (3)]))
theorem c4_23_16 : canonicalCheck 89 p4_23_16 6 t4_23_16 = true := by decide +kernel
theorem nr4_23_16 : canonicalResiduals p4_23_16 6 t4_23_16 = [] := by decide +kernel
abbrev p4_23_17 := refine p4_23 (5,false) (some ⟨true,false,5⟩)
def t4_23_17 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 36 (4,false),
.cycle 19 8 true (-2),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 6 10 true (-1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 8 8 true (-1),
.last 20 (4,false),
.cycle 20 1 false (4),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.last 18 (4,false),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.last 20 (4,false),
.cycle 18 3 true (2)]))
theorem c4_23_17 : canonicalCheck 89 p4_23_17 6 t4_23_17 = true := by decide +kernel
theorem nr4_23_17 : canonicalResiduals p4_23_17 6 t4_23_17 = [] := by decide +kernel
abbrev p4_23_18 := refine p4_23 (5,false) (some ⟨true,true,0⟩)
def t4_23_18 : PartialAudit := .closed (.cycle 11 4 true (-1))
theorem c4_23_18 : canonicalCheck 89 p4_23_18 6 t4_23_18 = true := by decide +kernel
theorem nr4_23_18 : canonicalResiduals p4_23_18 6 t4_23_18 = [] := by decide +kernel
abbrev p4_23_19 := refine p4_23 (5,false) (some ⟨true,true,1⟩)
def t4_23_19 : PartialAudit := .closed (.cycle 10 26 true (-1))
theorem c4_23_19 : canonicalCheck 89 p4_23_19 6 t4_23_19 = true := by decide +kernel
theorem nr4_23_19 : canonicalResiduals p4_23_19 6 t4_23_19 = [] := by decide +kernel
abbrev p4_23_20 := refine p4_23 (5,false) (some ⟨true,true,2⟩)
def t4_23_20 : PartialAudit := .closed (.cycle 12 20 true (-1))
theorem c4_23_20 : canonicalCheck 89 p4_23_20 6 t4_23_20 = true := by decide +kernel
theorem nr4_23_20 : canonicalResiduals p4_23_20 6 t4_23_20 = [] := by decide +kernel
abbrev p4_23_21 := refine p4_23 (5,false) (some ⟨true,true,3⟩)
def t4_23_21 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.cycle 11 24 false (1),
.cycle 8 15 false (1),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.cycle 8 13 false (1),
.cycle 9 10 true (-2),
.cycle 12 8 true (-2),
.cycle 7 12 true (-2),
.cycle 19 1 false (-1),
.last 21 (5,true),
.cycle 5 15 false (1),
.cycle 11 22 false (1),
.cycle 4 19 false (2),
.cycle 11 24 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.cycle 5 15 false (1),
.cycle 11 15 false (1),
.cycle 11 13 false (1),
.cycle 11 17 false (1),
.cycle 8 12 false (1),
.last 21 (5,true),
.cycle 14 5 false (1)]))
theorem c4_23_21 : canonicalCheck 89 p4_23_21 6 t4_23_21 = true := by decide +kernel
theorem nr4_23_21 : canonicalResiduals p4_23_21 6 t4_23_21 = [] := by decide +kernel
abbrev p4_23_22 := refine p4_23 (5,false) (some ⟨true,true,4⟩)
def t4_23_22 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.last 25 (4,false),
.last 41 (4,false),
.last 20 (4,false),
.last 20 (4,false),
.last 21 (4,false),
.last 21 (4,false),
.last 45 (4,false),
.last 26 (4,false),
.last 18 (4,false),
.last 41 (4,false),
.last 19 (4,false),
.last 19 (4,false),
.cycle 11 6 true (-1),
.last 31 (4,false),
.last 27 (4,false),
.last 20 (4,false),
.cycle 15 2 true (1),
.cycle 17 5 false (1),
.last 23 (4,false),
.last 37 (4,false),
.last 20 (4,false),
.cycle 11 15 true (-1),
.last 19 (4,false),
.last 19 (4,false)]))
theorem c4_23_22 : canonicalCheck 89 p4_23_22 6 t4_23_22 = true := by decide +kernel
theorem nr4_23_22 : canonicalResiduals p4_23_22 6 t4_23_22 = [] := by decide +kernel
abbrev p4_23_23 := refine p4_23 (5,false) (some ⟨true,true,5⟩)
def t4_23_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 18 (4,false),
.cycle 24 22 true (1),
.cycle 28 1 true (2),
.cycle 5 11 false (1),
.cycle 23 1 true (3),
.cycle 40 1 true (-4),
.cycle 0 26 true (-1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 24 22 true (-1),
.last 18 (4,false),
.cycle 18 1 true (4),
.last 18 (4,false),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.cycle 15 2 true (0),
.cycle 16 3 false (0),
.cycle 11 26 true (-1),
.cycle 22 18 true (1),
.cycle 35 1 true (5),
.cycle 11 6 true (-1),
.last 18 (4,false),
.cycle 18 1 true (4)]))
theorem c4_23_23 : canonicalCheck 89 p4_23_23 6 t4_23_23 = true := by decide +kernel
theorem nr4_23_23 : canonicalResiduals p4_23_23 6 t4_23_23 = [] := by decide +kernel
def k4_23 : Move → PartialAudit := byPartialMove [t4_23_00,t4_23_01,t4_23_02,t4_23_03,t4_23_04,t4_23_05,t4_23_06,t4_23_07,t4_23_08,t4_23_09,t4_23_10,t4_23_11,t4_23_12,t4_23_13,t4_23_14,t4_23_15,t4_23_16,t4_23_17,t4_23_18,t4_23_19,t4_23_20,t4_23_21,t4_23_22,t4_23_23]
def t4_23 : PartialAudit := .split 14 (5,false) k4_23
theorem q4_23 : zipQueryOK 89 p4_23 14 (5,false) = true := by decide
theorem ck4_23 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p4_23 (5,false) (some m)) (max 6 (m.next.val+1)) (k4_23 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_23_00
  · exact c4_23_06
  · exact c4_23_12
  · exact c4_23_18
  · exact c4_23_01
  · exact c4_23_07
  · exact c4_23_13
  · exact c4_23_19
  · exact c4_23_02
  · exact c4_23_08
  · exact c4_23_14
  · exact c4_23_20
  · exact c4_23_03
  · exact c4_23_09
  · exact c4_23_15
  · exact c4_23_21
  · exact c4_23_04
  · exact c4_23_10
  · exact c4_23_16
  · exact c4_23_22
  · exact c4_23_05
  · exact c4_23_11
  · exact c4_23_17
  · exact c4_23_23
theorem c4_23 : canonicalCheck 89 p4_23 6 t4_23 = true := by
  simp only [t4_23,canonicalCheck,q4_23,Bool.true_and]
  exact allMoves_of _ ck4_23
theorem nr4_23 : canonicalResiduals p4_23 6 t4_23 = [] := by
  unfold t4_23
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_23_00
  · exact nr4_23_06
  · exact nr4_23_12
  · exact nr4_23_18
  · exact nr4_23_01
  · exact nr4_23_07
  · exact nr4_23_13
  · exact nr4_23_19
  · exact nr4_23_02
  · exact nr4_23_08
  · exact nr4_23_14
  · exact nr4_23_20
  · exact nr4_23_03
  · exact nr4_23_09
  · exact nr4_23_15
  · exact nr4_23_21
  · exact nr4_23_04
  · exact nr4_23_10
  · exact nr4_23_16
  · exact nr4_23_22
  · exact nr4_23_05
  · exact nr4_23_11
  · exact nr4_23_17
  · exact nr4_23_23
end BB6.Agent19Raw40.Raw40C1LC1RA
