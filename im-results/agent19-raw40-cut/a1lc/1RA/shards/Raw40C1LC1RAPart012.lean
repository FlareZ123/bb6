import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p10_23 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,true,5⟩)
abbrev p10_23_00 := refine p10_23 (5,true) (some ⟨false,false,0⟩)
def t10_23_00 : PartialAudit := .closed (.split 42 (5,false) (byMove [
.cycle 20 26 true (2),
.cycle 21 22 true (3),
.last 44 (4,false),
.cycle 20 24 true (2),
.cycle 41 2 true (7),
.cycle 22 22 true (3),
.cycle 0 43 true (-1),
.cycle 20 37 true (2),
.cycle 8 39 true (-1),
.cycle 20 35 true (2),
.last 43 (4,false),
.cycle 42 1 true (8),
.cycle 37 9 true (5),
.cycle 38 5 true (6),
.cycle 40 3 true (6),
.cycle 37 7 true (5),
.cycle 20 28 true (2),
.last 47 (4,false),
.cycle 22 21 true (3),
.cycle 23 20 true (3),
.cycle 2 41 true (-1),
.cycle 20 37 true (2),
.last 43 (4,false),
.cycle 42 1 true (8)]))
theorem c10_23_00 : canonicalCheck 89 p10_23_00 6 t10_23_00 = true := by decide +kernel
theorem nr10_23_00 : canonicalResiduals p10_23_00 6 t10_23_00 = [] := by decide +kernel
abbrev p10_23_01 := refine p10_23 (5,true) (some ⟨false,false,1⟩)
def t10_23_01 : PartialAudit := .closed (.split 34 (5,false) (byMove [
.cycle 16 22 true (2),
.cycle 17 18 true (3),
.last 36 (4,false),
.cycle 16 20 true (2),
.cycle 33 2 true (7),
.cycle 19 17 true (3),
.cycle 0 35 true (-1),
.cycle 17 29 true (3),
.cycle 8 31 true (-1),
.cycle 17 27 true (3),
.last 35 (4,false),
.cycle 34 1 true (8),
.cycle 29 9 true (5),
.cycle 30 5 true (6),
.cycle 32 3 true (6),
.cycle 29 7 true (5),
.cycle 17 20 true (3),
.cycle 16 23 true (2),
.cycle 18 17 true (3),
.cycle 19 16 true (3),
.cycle 2 33 true (-1),
.cycle 17 29 true (3),
.last 35 (4,false),
.cycle 34 1 true (8)]))
theorem c10_23_01 : canonicalCheck 89 p10_23_01 6 t10_23_01 = true := by decide +kernel
theorem nr10_23_01 : canonicalResiduals p10_23_01 6 t10_23_01 = [] := by decide +kernel
abbrev p10_23_02 := refine p10_23 (5,true) (some ⟨false,false,2⟩)
def t10_23_02 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.last 37 (5,false),
.last 42 (5,false),
.cycle 8 13 false (2),
.cycle 8 11 false (2),
.last 20 (5,false),
.last 17 (5,false),
.last 42 (5,false),
.last 34 (5,false),
.last 43 (5,false),
.last 38 (5,false),
.last 18 (5,false),
.cycle 8 15 false (3),
.last 22 (5,false),
.last 20 (5,false),
.last 24 (5,false),
.cycle 8 11 false (2),
.cycle 22 1 false (0),
.last 17 (5,false),
.last 20 (5,false),
.last 34 (5,false),
.cycle 17 12 true (3),
.last 26 (5,false),
.last 18 (5,false),
.last 20 (5,false)]))
theorem c10_23_02 : canonicalCheck 89 p10_23_02 6 t10_23_02 = true := by decide +kernel
theorem nr10_23_02 : canonicalResiduals p10_23_02 6 t10_23_02 = [] := by decide +kernel
abbrev p10_23_03 := refine p10_23 (5,true) (some ⟨false,false,3⟩)
def t10_23_03 : PartialAudit := .closed (.split 38 (5,false) (byMove [
.cycle 18 24 true (2),
.cycle 19 20 true (3),
.last 40 (4,false),
.cycle 18 22 true (2),
.cycle 37 2 true (7),
.cycle 11 31 true (0),
.cycle 0 39 true (-1),
.cycle 18 33 true (2),
.cycle 8 35 true (-1),
.cycle 18 31 true (2),
.last 39 (4,false),
.cycle 38 1 true (8),
.cycle 33 9 true (5),
.cycle 34 5 true (6),
.cycle 36 3 true (6),
.cycle 33 7 true (5),
.cycle 18 24 true (2),
.cycle 16 33 true (0),
.cycle 20 19 true (3),
.cycle 21 18 true (3),
.cycle 2 37 true (-1),
.cycle 18 33 true (2),
.last 39 (4,false),
.cycle 38 1 true (8)]))
theorem c10_23_03 : canonicalCheck 89 p10_23_03 6 t10_23_03 = true := by decide +kernel
theorem nr10_23_03 : canonicalResiduals p10_23_03 6 t10_23_03 = [] := by decide +kernel
abbrev p10_23_04 := refine p10_23 (5,true) (some ⟨false,false,4⟩)
def t10_23_04 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 22 28 true (2),
.cycle 19 20 true (3),
.last 18 (4,false),
.cycle 20 24 true (2),
.cycle 15 2 true (1),
.last 18 (4,false),
.cycle 0 43 true (-1),
.cycle 33 13 true (7),
.last 18 (4,false),
.cycle 37 11 true (6),
.last 19 (4,false),
.last 18 (4,false),
.cycle 26 9 true (1),
.cycle 22 5 true (2),
.cycle 20 3 true (2),
.cycle 24 7 true (1),
.cycle 13 4 true (1),
.last 18 (4,false),
.cycle 19 18 true (3),
.cycle 19 16 true (3),
.last 18 (4,false),
.cycle 18 13 true (1),
.last 19 (4,false),
.cycle 19 1 true (3)]))
theorem c10_23_04 : canonicalCheck 89 p10_23_04 6 t10_23_04 = true := by decide +kernel
theorem nr10_23_04 : canonicalResiduals p10_23_04 6 t10_23_04 = [] := by decide +kernel
abbrev p10_23_05 := refine p10_23 (5,true) (some ⟨false,false,5⟩)
def t10_23_05 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 24 36 true (1),
.far false 5 ⟨0,[0, 1, 2, 3, 0, 4, 2, 3, 2, 3],[128, 256, 8, 537165824, 1073741824, 32768, 524288, 1048576, 32768, 536870912, 1073741824, 524288, 33554432, 67108864, 8, 537165824, 1073741824, 32768, 524288, 1048576, 32768, 537165824, 1073741824, 524288, 524288, 1048576, 32768, 536870912, 1073741824, 524288, 1073741824],[262144, 64, 16, 262144, 2048, 537165824, 2048, 262144, 65536, 536870912, 8388608, 537690112, 262144, 16777216, 16, 262144, 536870912, 1048576, 536870912, 262144, 65536, 537690112, 8388608, 538738688, 2048, 262144, 65536, 536870912, 8388608, 32768, 1073741824],1346438160⟩,
.last 18 (4,false),
.cycle 271 1 false (-9),
.cycle 16 2 true (-1),
.cycle 18 1 false (-2),
.last 20 (4,false),
.cycle 42 13 true (8),
.cycle 8 13 false (2),
.cycle 8 11 false (2),
.last 17 (4,false),
.cycle 20 1 true (2),
.cycle 51 9 true (-3),
.last 36 (4,false),
.last 62 (4,false),
.cycle 47 1 false (-3),
.last 21 (4,false),
.cycle 18 1 false (-2),
.last 20 (4,false),
.cycle 23 20 true (3),
.cycle 2 15 false (3),
.cycle 4 13 false (2),
.last 17 (4,false),
.cycle 24 1 true (-2)]))
theorem c10_23_05 : canonicalCheck 89 p10_23_05 6 t10_23_05 = true := by decide +kernel
theorem nr10_23_05 : canonicalResiduals p10_23_05 6 t10_23_05 = [] := by decide +kernel
abbrev p10_23_06 := refine p10_23 (5,true) (some ⟨false,true,0⟩)
def t10_23_06 : PartialAudit := .closed (.split 38 (5,false) (byMove [
.cycle 15 24 true (2),
.cycle 19 20 true (3),
.last 40 (4,false),
.cycle 17 22 true (2),
.cycle 37 2 true (7),
.cycle 0 40 true (-1),
.cycle 0 39 true (-1),
.cycle 0 50 true (-1),
.cycle 8 35 true (-1),
.cycle 0 48 true (-1),
.last 39 (4,false),
.cycle 38 1 true (8),
.cycle 30 9 true (5),
.cycle 34 5 true (6),
.cycle 36 3 true (6),
.cycle 32 7 true (5),
.cycle 0 41 true (-1),
.cycle 14 25 true (2),
.cycle 20 19 true (3),
.cycle 21 18 true (3),
.cycle 2 37 true (-1),
.cycle 0 50 true (-1),
.last 39 (4,false),
.cycle 38 1 true (8)]))
theorem c10_23_06 : canonicalCheck 89 p10_23_06 6 t10_23_06 = true := by decide +kernel
theorem nr10_23_06 : canonicalResiduals p10_23_06 6 t10_23_06 = [] := by decide +kernel
abbrev p10_23_07 := refine p10_23 (5,true) (some ⟨false,true,1⟩)
def t10_23_07 : PartialAudit := .closed (.split 30 (5,false) (byMove [
.cycle 15 20 true (3),
.cycle 15 16 true (3),
.last 32 (4,false),
.cycle 15 18 true (3),
.cycle 29 2 true (7),
.cycle 31 11 true (7),
.cycle 0 31 true (-1),
.cycle 31 11 true (8),
.cycle 8 27 true (-1),
.cycle 31 11 true (6),
.last 31 (4,false),
.cycle 30 1 true (8),
.cycle 26 9 true (6),
.cycle 26 5 true (6),
.cycle 28 3 true (6),
.cycle 26 7 true (6),
.cycle 31 11 true (7),
.cycle 14 17 true (2),
.cycle 16 15 true (3),
.cycle 17 14 true (3),
.cycle 2 29 true (-1),
.cycle 35 11 true (6),
.last 31 (4,false),
.cycle 30 1 true (8)]))
theorem c10_23_07 : canonicalCheck 89 p10_23_07 6 t10_23_07 = true := by decide +kernel
theorem nr10_23_07 : canonicalResiduals p10_23_07 6 t10_23_07 = [] := by decide +kernel
abbrev p10_23_08 := refine p10_23 (5,true) (some ⟨false,true,2⟩)
def t10_23_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 0 17 true (-1),
.cycle 8 24 true (-1),
.cycle 8 13 true (-1),
.cycle 8 22 true (-1),
.last 20 (5,false),
.last 17 (5,false),
.cycle 0 17 true (-1),
.cycle 8 24 true (-1),
.cycle 8 29 true (-1),
.last 30 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false),
.last 31 (5,false),
.cycle 15 3 true (3),
.last 33 (5,false),
.cycle 8 11 true (-1),
.last 23 (5,false),
.last 17 (5,false),
.last 29 (5,false),
.cycle 1 16 true (-1),
.cycle 8 23 true (-1),
.last 24 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false)]))
theorem c10_23_08 : canonicalCheck 89 p10_23_08 6 t10_23_08 = true := by decide +kernel
theorem nr10_23_08 : canonicalResiduals p10_23_08 6 t10_23_08 = [] := by decide +kernel
abbrev p10_23_09 := refine p10_23 (5,true) (some ⟨false,true,3⟩)
def t10_23_09 : PartialAudit := .closed (.split 34 (5,false) (byMove [
.cycle 15 22 true (2),
.cycle 17 18 true (3),
.last 36 (4,false),
.cycle 15 20 true (2),
.cycle 33 2 true (7),
.cycle 24 21 true (3),
.cycle 0 35 true (-1),
.cycle 37 9 true (8),
.cycle 8 31 true (-1),
.cycle 35 9 true (6),
.last 35 (4,false),
.cycle 34 1 true (8),
.cycle 28 9 true (5),
.cycle 30 5 true (6),
.cycle 32 3 true (6),
.cycle 28 7 true (5),
.cycle 35 9 true (6),
.cycle 14 21 true (2),
.cycle 18 17 true (3),
.cycle 19 16 true (3),
.cycle 2 33 true (-1),
.cycle 39 9 true (6),
.last 35 (4,false),
.cycle 34 1 true (8)]))
theorem c10_23_09 : canonicalCheck 89 p10_23_09 6 t10_23_09 = true := by decide +kernel
theorem nr10_23_09 : canonicalResiduals p10_23_09 6 t10_23_09 = [] := by decide +kernel
abbrev p10_23_10 := refine p10_23 (5,true) (some ⟨false,true,4⟩)
def t10_23_10 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.last 34 (4,false),
.last 30 (4,false),
.last 18 (4,false),
.last 32 (4,false),
.cycle 15 2 true (3),
.last 18 (4,false),
.cycle 0 17 true (-1),
.last 28 (4,false),
.cycle 8 13 true (-1),
.last 26 (4,false),
.last 17 (4,false),
.cycle 16 1 true (4),
.cycle 15 9 true (2),
.cycle 15 5 true (3),
.cycle 15 3 true (3),
.cycle 15 7 true (2),
.last 19 (4,false),
.cycle 14 3 true (2),
.last 29 (4,false),
.last 28 (4,false),
.cycle 2 15 true (-1),
.last 28 (4,false),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c10_23_10 : canonicalCheck 89 p10_23_10 6 t10_23_10 = true := by decide +kernel
theorem nr10_23_10 : canonicalResiduals p10_23_10 6 t10_23_10 = [] := by decide +kernel
abbrev p10_23_11 := refine p10_23 (5,true) (some ⟨false,true,5⟩)
def t10_23_11 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 true (-1),
.cycle 1 28 true (-1),
.cycle 8 13 true (-1),
.cycle 8 46 true (-1),
.last 17 (4,false),
.cycle 24 1 false (0),
.cycle 0 17 true (-1),
.cycle 15 12 true (3),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 4, 64],[33, 1, 16, 33, 32, 32, 64],80⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 8, 64],[33, 1, 16, 33, 32, 32, 64],80⟩,
.last 17 (4,false),
.cycle 16 1 true (4),
.cycle 14 15 true (2),
.last 19 (4,false),
.cycle 14 17 true (2),
.cycle 8 11 true (-1),
.last 17 (4,false),
.cycle 36 1 false (6),
.cycle 14 13 true (2),
.cycle 1 16 true (-1),
.cycle 15 11 true (3),
.cycle 15 20 true (3),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c10_23_11 : canonicalCheck 89 p10_23_11 6 t10_23_11 = true := by decide +kernel
theorem nr10_23_11 : canonicalResiduals p10_23_11 6 t10_23_11 = [] := by decide +kernel
abbrev p10_23_12 := refine p10_23 (5,true) (some ⟨true,false,0⟩)
def t10_23_12 : PartialAudit := .closed (.split 32 (5,false) (byMove [
.cycle 6 42 true (-1),
.cycle 6 38 true (-1),
.last 34 (4,false),
.cycle 6 40 true (-1),
.cycle 31 2 true (3),
.cycle 6 40 true (-1),
.cycle 0 33 true (-1),
.cycle 17 20 true (0),
.cycle 8 29 true (-1),
.cycle 17 18 true (0),
.last 33 (4,false),
.cycle 32 1 true (4),
.cycle 24 9 true (1),
.cycle 28 5 true (2),
.cycle 30 3 true (2),
.cycle 26 7 true (1),
.cycle 22 11 true (1),
.cycle 27 7 true (1),
.cycle 6 37 true (-1),
.cycle 6 36 true (-1),
.cycle 2 31 true (-1),
.cycle 15 20 true (0),
.last 33 (4,false),
.cycle 32 1 true (4)]))
theorem c10_23_12 : canonicalCheck 89 p10_23_12 6 t10_23_12 = true := by decide +kernel
theorem nr10_23_12 : canonicalResiduals p10_23_12 6 t10_23_12 = [] := by decide +kernel
abbrev p10_23_13 := refine p10_23 (5,true) (some ⟨true,false,1⟩)
def t10_23_13 : PartialAudit := .closed (.split 24 (5,false) (byMove [
.cycle 10 30 true (0),
.cycle 10 26 true (0),
.last 26 (4,false),
.cycle 10 28 true (0),
.cycle 23 2 true (3),
.last 28 (4,false),
.cycle 0 25 true (-1),
.cycle 15 16 true (1),
.cycle 8 21 true (-1),
.cycle 15 14 true (1),
.last 25 (4,false),
.cycle 24 1 true (4),
.cycle 20 9 true (2),
.cycle 20 5 true (2),
.cycle 22 3 true (2),
.cycle 20 7 true (2),
.cycle 18 7 true (2),
.cycle 22 5 true (2),
.cycle 10 25 true (0),
.cycle 10 24 true (0),
.cycle 2 23 true (-1),
.cycle 15 16 true (1),
.last 25 (4,false),
.cycle 24 1 true (4)]))
theorem c10_23_13 : canonicalCheck 89 p10_23_13 6 t10_23_13 = true := by decide +kernel
theorem nr10_23_13 : canonicalResiduals p10_23_13 6 t10_23_13 = [] := by decide +kernel
abbrev p10_23_14 := refine p10_23 (5,true) (some ⟨true,false,2⟩)
def t10_23_14 : PartialAudit := .closed (.split 20 (5,false) (byMove [
.cycle 12 24 true (0),
.cycle 12 20 true (0),
.last 22 (4,false),
.cycle 12 22 true (0),
.cycle 19 2 true (3),
.cycle 12 24 true (0),
.cycle 0 21 true (-1),
.cycle 15 14 true (1),
.cycle 8 17 true (-1),
.cycle 15 12 true (1),
.last 21 (4,false),
.cycle 20 1 true (4),
.cycle 18 9 true (2),
.cycle 18 5 true (2),
.cycle 18 3 true (2),
.cycle 18 7 true (2),
.cycle 16 5 true (2),
.cycle 18 9 true (2),
.cycle 12 19 true (0),
.cycle 12 18 true (0),
.cycle 2 19 true (-1),
.cycle 15 14 true (1),
.last 21 (4,false),
.cycle 20 1 true (4)]))
theorem c10_23_14 : canonicalCheck 89 p10_23_14 6 t10_23_14 = true := by decide +kernel
theorem nr10_23_14 : canonicalResiduals p10_23_14 6 t10_23_14 = [] := by decide +kernel
abbrev p10_23_15 := refine p10_23 (5,true) (some ⟨true,false,3⟩)
def t10_23_15 : PartialAudit := .closed (.split 28 (5,false) (byMove [
.cycle 8 36 true (-1),
.cycle 8 32 true (-1),
.last 30 (4,false),
.cycle 8 34 true (-1),
.cycle 27 2 true (3),
.cycle 8 28 true (-1),
.cycle 0 29 true (-1),
.cycle 15 18 true (0),
.cycle 8 25 true (-1),
.cycle 15 16 true (0),
.last 29 (4,false),
.cycle 28 1 true (4),
.cycle 22 9 true (1),
.cycle 24 5 true (2),
.cycle 26 3 true (2),
.cycle 22 7 true (1),
.cycle 20 9 true (1),
.cycle 8 35 true (-1),
.cycle 8 31 true (-1),
.cycle 8 30 true (-1),
.cycle 2 27 true (-1),
.cycle 15 18 true (0),
.last 29 (4,false),
.cycle 28 1 true (4)]))
theorem c10_23_15 : canonicalCheck 89 p10_23_15 6 t10_23_15 = true := by decide +kernel
theorem nr10_23_15 : canonicalResiduals p10_23_15 6 t10_23_15 = [] := by decide +kernel
abbrev p10_23_16 := refine p10_23 (5,true) (some ⟨true,false,4⟩)
def t10_23_16 : PartialAudit := .closed (.cycle 13 2 true (1))
theorem c10_23_16 : canonicalCheck 89 p10_23_16 6 t10_23_16 = true := by decide +kernel
theorem nr10_23_16 : canonicalResiduals p10_23_16 6 t10_23_16 = [] := by decide +kernel
abbrev p10_23_17 := refine p10_23 (5,true) (some ⟨true,false,5⟩)
def t10_23_17 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 16 66 true (-2),
.cycle 7 40 true (-1),
.last 18 (4,false),
.cycle 35 1 false (-3),
.cycle 16 2 true (-1),
.cycle 18 1 false (-2),
.cycle 0 37 true (-1),
.cycle 17 18 true (1),
.cycle 8 21 true (-1),
.cycle 17 18 true (0),
.cycle 13 4 true (0),
.cycle 15 2 true (0),
.cycle 6 11 false (2),
.cycle 12 13 false (2),
.cycle 7 15 false (2),
.cycle 8 9 false (2),
.last 21 (4,false),
.cycle 18 1 false (-2),
.cycle 11 6 true (0),
.cycle 10 30 true (0),
.cycle 2 23 true (-1),
.cycle 5 19 false (2),
.cycle 19 5 false (1),
.cycle 18 3 false (0)]))
theorem c10_23_17 : canonicalCheck 89 p10_23_17 6 t10_23_17 = true := by decide +kernel
theorem nr10_23_17 : canonicalResiduals p10_23_17 6 t10_23_17 = [] := by decide +kernel
abbrev p10_23_18 := refine p10_23 (5,true) (some ⟨true,true,0⟩)
def t10_23_18 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 24 14 true (3),
.cycle 20 14 true (3),
.last 20 (4,false),
.cycle 22 14 true (3),
.cycle 17 2 true (3),
.cycle 19 14 true (3),
.cycle 0 19 true (-1),
.cycle 26 14 true (5),
.cycle 8 15 true (-1),
.cycle 24 14 true (3),
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 15 9 true (2),
.cycle 15 5 true (2),
.cycle 16 3 true (2),
.cycle 15 7 true (2),
.cycle 19 14 true (3),
.cycle 14 5 true (2),
.cycle 19 14 true (4),
.cycle 19 14 true (3),
.cycle 2 17 true (-1),
.cycle 26 14 true (3),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c10_23_18 : canonicalCheck 89 p10_23_18 6 t10_23_18 = true := by decide +kernel
theorem nr10_23_18 : canonicalResiduals p10_23_18 6 t10_23_18 = [] := by decide +kernel
abbrev p10_23_19 := refine p10_23 (5,true) (some ⟨true,true,1⟩)
def t10_23_19 : PartialAudit := .closed (.split 30 (5,false) (byMove [
.cycle 15 20 true (3),
.cycle 15 16 true (3),
.last 32 (4,false),
.cycle 15 18 true (3),
.cycle 29 2 true (7),
.cycle 1 31 true (-1),
.cycle 0 31 true (-1),
.cycle 17 25 true (3),
.cycle 8 27 true (-1),
.cycle 17 23 true (3),
.last 31 (4,false),
.cycle 30 1 true (8),
.cycle 26 9 true (6),
.cycle 26 5 true (6),
.cycle 28 3 true (6),
.cycle 26 7 true (6),
.cycle 17 16 true (3),
.cycle 14 17 true (2),
.cycle 16 15 true (3),
.cycle 17 14 true (3),
.cycle 2 29 true (-1),
.cycle 17 25 true (3),
.last 31 (4,false),
.cycle 30 1 true (8)]))
theorem c10_23_19 : canonicalCheck 89 p10_23_19 6 t10_23_19 = true := by decide +kernel
theorem nr10_23_19 : canonicalResiduals p10_23_19 6 t10_23_19 = [] := by decide +kernel
abbrev p10_23_20 := refine p10_23 (5,true) (some ⟨true,true,2⟩)
def t10_23_20 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.last 29 (5,false),
.last 28 (5,false),
.cycle 2 15 true (-1),
.cycle 2 26 true (-1),
.last 19 (5,false),
.last 17 (5,false),
.cycle 0 17 true (-1),
.cycle 2 26 true (-1),
.cycle 2 33 true (-1),
.last 32 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false),
.last 31 (5,false),
.cycle 15 3 true (3),
.last 33 (5,false),
.cycle 4 13 true (-1),
.cycle 13 5 true (1),
.last 17 (5,false),
.last 29 (5,false),
.cycle 1 16 true (-1),
.cycle 2 25 true (-1),
.last 24 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false)]))
theorem c10_23_20 : canonicalCheck 89 p10_23_20 6 t10_23_20 = true := by decide +kernel
theorem nr10_23_20 : canonicalResiduals p10_23_20 6 t10_23_20 = [] := by decide +kernel
abbrev p10_23_21 := refine p10_23 (5,true) (some ⟨true,true,3⟩)
def t10_23_21 : PartialAudit := .closed (.cycle 16 11 true (1))
theorem c10_23_21 : canonicalCheck 89 p10_23_21 6 t10_23_21 = true := by decide +kernel
theorem nr10_23_21 : canonicalResiduals p10_23_21 6 t10_23_21 = [] := by decide +kernel
abbrev p10_23_22 := refine p10_23 (5,true) (some ⟨true,true,4⟩)
def t10_23_22 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.last 38 (4,false),
.last 30 (4,false),
.last 18 (4,false),
.last 22 (4,false),
.cycle 15 2 true (3),
.last 18 (4,false),
.cycle 0 17 true (-1),
.last 28 (4,false),
.cycle 13 13 true (1),
.last 26 (4,false),
.last 17 (4,false),
.cycle 16 1 true (4),
.last 21 (4,false),
.cycle 15 5 true (3),
.cycle 15 3 true (3),
.cycle 11 7 true (0),
.last 19 (4,false),
.cycle 14 3 true (2),
.last 29 (4,false),
.last 28 (4,false),
.last 27 (4,false),
.cycle 11 8 true (0),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c10_23_22 : canonicalCheck 89 p10_23_22 6 t10_23_22 = true := by decide +kernel
theorem nr10_23_22 : canonicalResiduals p10_23_22 6 t10_23_22 = [] := by decide +kernel
abbrev p10_23_23 := refine p10_23 (5,true) (some ⟨true,true,5⟩)
def t10_23_23 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 14 22 true (2),
.cycle 14 14 true (2),
.last 18 (4,false),
.cycle 14 32 true (1),
.cycle 16 2 true (3),
.cycle 15 2 true (3),
.cycle 0 17 true (-1),
.cycle 15 12 true (3),
.cycle 14 13 true (1),
.cycle 14 10 true (1),
.last 17 (4,false),
.cycle 16 1 true (4),
.cycle 15 5 true (2),
.cycle 16 5 true (3),
.cycle 16 3 true (3),
.cycle 11 7 true (0),
.cycle 15 3 true (3),
.cycle 14 3 true (2),
.cycle 14 13 true (2),
.cycle 14 12 true (2),
.cycle 14 11 true (2),
.cycle 11 8 true (0),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c10_23_23 : canonicalCheck 89 p10_23_23 6 t10_23_23 = true := by decide +kernel
theorem nr10_23_23 : canonicalResiduals p10_23_23 6 t10_23_23 = [] := by decide +kernel
def k10_23 : Move → PartialAudit := byPartialMove [t10_23_00,t10_23_01,t10_23_02,t10_23_03,t10_23_04,t10_23_05,t10_23_06,t10_23_07,t10_23_08,t10_23_09,t10_23_10,t10_23_11,t10_23_12,t10_23_13,t10_23_14,t10_23_15,t10_23_16,t10_23_17,t10_23_18,t10_23_19,t10_23_20,t10_23_21,t10_23_22,t10_23_23]
def t10_23 : PartialAudit := .split 14 (5,true) k10_23
theorem q10_23 : zipQueryOK 89 p10_23 14 (5,true) = true := by decide
theorem ck10_23 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p10_23 (5,true) (some m)) (max 6 (m.next.val+1)) (k10_23 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_23_00
  · exact c10_23_06
  · exact c10_23_12
  · exact c10_23_18
  · exact c10_23_01
  · exact c10_23_07
  · exact c10_23_13
  · exact c10_23_19
  · exact c10_23_02
  · exact c10_23_08
  · exact c10_23_14
  · exact c10_23_20
  · exact c10_23_03
  · exact c10_23_09
  · exact c10_23_15
  · exact c10_23_21
  · exact c10_23_04
  · exact c10_23_10
  · exact c10_23_16
  · exact c10_23_22
  · exact c10_23_05
  · exact c10_23_11
  · exact c10_23_17
  · exact c10_23_23
theorem c10_23 : canonicalCheck 89 p10_23 6 t10_23 = true := by
  simp only [t10_23,canonicalCheck,q10_23,Bool.true_and]
  exact allMoves_of _ ck10_23
theorem nr10_23 : canonicalResiduals p10_23 6 t10_23 = [] := by
  unfold t10_23
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_23_00
  · exact nr10_23_06
  · exact nr10_23_12
  · exact nr10_23_18
  · exact nr10_23_01
  · exact nr10_23_07
  · exact nr10_23_13
  · exact nr10_23_19
  · exact nr10_23_02
  · exact nr10_23_08
  · exact nr10_23_14
  · exact nr10_23_20
  · exact nr10_23_03
  · exact nr10_23_09
  · exact nr10_23_15
  · exact nr10_23_21
  · exact nr10_23_04
  · exact nr10_23_10
  · exact nr10_23_16
  · exact nr10_23_22
  · exact nr10_23_05
  · exact nr10_23_11
  · exact nr10_23_17
  · exact nr10_23_23
end BB6.Agent19Raw40.Raw40C1LC1RA
