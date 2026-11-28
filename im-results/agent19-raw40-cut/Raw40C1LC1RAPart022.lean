import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p22_11 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,true,5⟩)
abbrev p22_11_00 := refine p22_11 (5,true) (some ⟨false,false,0⟩)
def t22_11_00 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.last 22 (5,false),
.last 34 (5,false),
.cycle 17 2 true (3),
.last 38 (5,false),
.last 20 (5,false),
.last 23 (5,false),
.cycle 0 19 true (-1),
.last 44 (5,false),
.last 47 (5,false),
.last 30 (5,false),
.cycle 18 1 true (4),
.last 19 (5,false),
.last 37 (5,false),
.last 23 (5,false),
.last 21 (5,false),
.cycle 11 9 true (0),
.last 35 (5,false),
.last 23 (5,false),
.last 33 (5,false),
.last 32 (5,false),
.last 31 (5,false),
.cycle 11 10 true (0),
.cycle 18 1 true (4),
.last 19 (5,false)]))
theorem c22_11_00 : canonicalCheck 89 p22_11_00 6 t22_11_00 = true := by decide +kernel
theorem nr22_11_00 : canonicalResiduals p22_11_00 6 t22_11_00 = [] := by decide +kernel
abbrev p22_11_01 := refine p22_11 (5,true) (some ⟨false,false,1⟩)
def t22_11_01 : PartialAudit := .closed (.split 38 (5,false) (byMove [
.cycle 20 19 true (3),
.cycle 21 18 true (3),
.cycle 22 17 true (3),
.cycle 11 30 true (0),
.last 39 (4,false),
.cycle 19 22 true (3),
.cycle 0 39 true (-1),
.cycle 21 29 true (3),
.cycle 7 43 true (-1),
.cycle 21 35 true (3),
.last 39 (4,false),
.cycle 38 1 true (8),
.cycle 18 21 true (2),
.last 41 (4,false),
.cycle 16 23 true (2),
.cycle 24 15 true (3),
.last 39 (4,false),
.cycle 33 9 true (5),
.cycle 20 19 true (3),
.cycle 1 38 true (-1),
.cycle 21 28 true (3),
.cycle 32 8 true (5),
.last 39 (4,false),
.cycle 38 1 true (8)]))
theorem c22_11_01 : canonicalCheck 89 p22_11_01 6 t22_11_01 = true := by decide +kernel
theorem nr22_11_01 : canonicalResiduals p22_11_01 6 t22_11_01 = [] := by decide +kernel
abbrev p22_11_02 := refine p22_11 (5,true) (some ⟨false,false,2⟩)
def t22_11_02 : PartialAudit := .closed (.cycle 2 13 false (3))
theorem c22_11_02 : canonicalCheck 89 p22_11_02 6 t22_11_02 = true := by decide +kernel
theorem nr22_11_02 : canonicalResiduals p22_11_02 6 t22_11_02 = [] := by decide +kernel
abbrev p22_11_03 := refine p22_11 (5,true) (some ⟨false,false,3⟩)
def t22_11_03 : PartialAudit := .closed (.cycle 4 11 false (2))
theorem c22_11_03 : canonicalCheck 89 p22_11_03 6 t22_11_03 = true := by decide +kernel
theorem nr22_11_03 : canonicalResiduals p22_11_03 6 t22_11_03 = [] := by decide +kernel
abbrev p22_11_04 := refine p22_11 (5,true) (some ⟨false,false,4⟩)
def t22_11_04 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 19 (5,false),
.last 38 (5,false),
.cycle 15 2 true (0),
.last 25 (5,false),
.last 17 (5,false),
.last 18 (5,false),
.last 34 (5,false),
.cycle 18 12 true (4),
.last 38 (5,false),
.cycle 3 13 false (3),
.last 18 (5,false),
.last 16 (5,false),
.last 29 (5,false),
.last 20 (5,false),
.last 18 (5,false),
.cycle 5 11 false (2),
.cycle 21 1 false (-1),
.last 18 (5,false),
.last 34 (5,false),
.last 32 (5,false),
.last 38 (5,false),
.cycle 4 19 false (2),
.last 18 (5,false),
.last 16 (5,false)]))
theorem c22_11_04 : canonicalCheck 89 p22_11_04 6 t22_11_04 = true := by decide +kernel
theorem nr22_11_04 : canonicalResiduals p22_11_04 6 t22_11_04 = [] := by decide +kernel
abbrev p22_11_05 := refine p22_11 (5,true) (some ⟨false,false,5⟩)
def t22_11_05 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 26 25 true (2),
.last 20 (4,false),
.last 17 (4,false),
.cycle 4 22 false (2),
.last 18 (4,false),
.cycle 18 1 false (-2),
.cycle 0 35 true (-1),
.last 18 (4,false),
.cycle 26 48 true (3),
.cycle 3 13 false (3),
.last 16 (4,false),
.cycle 18 1 true (2),
.cycle 130 116 false (7),
.last 27 (4,false),
.cycle 24 30 true (2),
.cycle 5 11 false (2),
.last 22 (4,false),
.cycle 18 1 false (-2),
.cycle 18 17 true (3),
.last 18 (4,false),
.cycle 22 28 true (3),
.cycle 4 19 false (2),
.last 16 (4,false),
.cycle 22 1 true (-2)]))
theorem c22_11_05 : canonicalCheck 89 p22_11_05 6 t22_11_05 = true := by decide +kernel
theorem nr22_11_05 : canonicalResiduals p22_11_05 6 t22_11_05 = [] := by decide +kernel
abbrev p22_11_06 := refine p22_11 (5,true) (some ⟨false,true,0⟩)
def t22_11_06 : PartialAudit := .closed (.split 38 (5,false) (byMove [
.cycle 20 19 true (3),
.cycle 21 18 true (3),
.cycle 2 37 true (-1),
.cycle 0 50 true (-1),
.last 39 (4,false),
.cycle 0 41 true (-1),
.cycle 0 39 true (-1),
.cycle 0 50 true (-1),
.cycle 0 63 true (-1),
.cycle 26 22 true (3),
.last 39 (4,false),
.cycle 38 1 true (8),
.cycle 18 21 true (2),
.last 41 (4,false),
.cycle 16 23 true (2),
.cycle 4 35 true (-1),
.last 39 (4,false),
.cycle 29 11 true (5),
.cycle 20 19 true (3),
.cycle 1 38 true (-1),
.cycle 0 49 true (-1),
.cycle 32 8 true (5),
.last 39 (4,false),
.cycle 38 1 true (8)]))
theorem c22_11_06 : canonicalCheck 89 p22_11_06 6 t22_11_06 = true := by decide +kernel
theorem nr22_11_06 : canonicalResiduals p22_11_06 6 t22_11_06 = [] := by decide +kernel
abbrev p22_11_07 := refine p22_11 (5,true) (some ⟨false,true,1⟩)
def t22_11_07 : PartialAudit := .closed (.split 30 (5,false) (byMove [
.cycle 16 15 true (3),
.cycle 1 30 true (-1),
.cycle 31 11 true (5),
.cycle 43 11 true (4),
.last 31 (4,false),
.cycle 32 11 true (6),
.cycle 0 31 true (-1),
.cycle 31 11 true (8),
.cycle 22 17 true (3),
.cycle 8 26 true (-1),
.last 31 (4,false),
.cycle 30 1 true (8),
.cycle 15 17 true (3),
.last 33 (4,false),
.cycle 15 19 true (3),
.cycle 31 11 true (5),
.last 31 (4,false),
.cycle 25 7 true (5),
.cycle 16 15 true (3),
.cycle 1 30 true (-1),
.cycle 31 11 true (7),
.cycle 26 8 true (6),
.last 31 (4,false),
.cycle 30 1 true (8)]))
theorem c22_11_07 : canonicalCheck 89 p22_11_07 6 t22_11_07 = true := by decide +kernel
theorem nr22_11_07 : canonicalResiduals p22_11_07 6 t22_11_07 = [] := by decide +kernel
abbrev p22_11_08 := refine p22_11 (5,true) (some ⟨false,true,2⟩)
def t22_11_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.last 34 (5,false),
.last 30 (5,false),
.cycle 15 2 true (3),
.last 32 (5,false),
.last 18 (5,false),
.last 70 (5,false),
.cycle 0 17 true (-1),
.cycle 12 26 true (0),
.cycle 8 13 true (-1),
.last 58 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false),
.last 25 (5,false),
.last 21 (5,false),
.last 19 (5,false),
.last 23 (5,false),
.last 41 (5,false),
.cycle 14 3 true (2),
.last 29 (5,false),
.last 28 (5,false),
.cycle 2 15 true (-1),
.last 60 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false)]))
theorem c22_11_08 : canonicalCheck 89 p22_11_08 6 t22_11_08 = true := by decide +kernel
theorem nr22_11_08 : canonicalResiduals p22_11_08 6 t22_11_08 = [] := by decide +kernel
abbrev p22_11_09 := refine p22_11 (5,true) (some ⟨false,true,3⟩)
def t22_11_09 : PartialAudit := .closed (.split 34 (5,false) (byMove [
.cycle 18 17 true (3),
.cycle 19 16 true (3),
.cycle 2 33 true (-1),
.cycle 24 46 true (3),
.last 35 (4,false),
.cycle 24 46 true (3),
.cycle 0 35 true (-1),
.cycle 24 31 true (3),
.cycle 24 42 true (3),
.cycle 24 20 true (3),
.last 35 (4,false),
.cycle 34 1 true (8),
.cycle 16 19 true (2),
.last 37 (4,false),
.cycle 15 21 true (2),
.cycle 4 31 true (-1),
.last 35 (4,false),
.cycle 27 9 true (5),
.cycle 18 17 true (3),
.cycle 1 34 true (-1),
.cycle 24 45 true (3),
.cycle 28 8 true (5),
.last 35 (4,false),
.cycle 34 1 true (8)]))
theorem c22_11_09 : canonicalCheck 89 p22_11_09 6 t22_11_09 = true := by decide +kernel
theorem nr22_11_09 : canonicalResiduals p22_11_09 6 t22_11_09 = [] := by decide +kernel
abbrev p22_11_10 := refine p22_11 (5,true) (some ⟨false,true,4⟩)
def t22_11_10 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 true (-1),
.last 28 (4,false),
.far true 4 ⟨0,[0, 1, 2, 3, 2, 2, 2, 1],[1048576, 64, 2097152, 512, 16777216, 4, 16777216, 16777216, 16777216, 2097152, 16777216, 16384, 18108736, 18108736, 20239168, 32768, 16777216, 16384, 1048576, 1048576, 1048576, 512, 16777216, 16384, 16777216],[256, 16777216, 16777216, 64, 2097152, 16777216, 1048576, 64, 64, 262144, 16777216, 512, 16384, 18108736, 18108736, 4096, 20239168, 20239168, 256, 16777216, 16777216, 64, 2097152, 16777216, 16777216],29588946⟩,
.last 32 (4,false),
.last 17 (4,false),
.last 21 (4,false),
.cycle 0 17 true (-1),
.last 28 (4,false),
.far true 4 ⟨0,[0, 1, 2, 3, 2, 2, 2, 1],[1048576, 64, 2097152, 512, 16777216, 512, 16777216, 16777216, 16777216, 2097152, 16777216, 16777216, 18108736, 18108736, 20239168, 32768, 16777216, 20239168, 1048576, 1048576, 1048576, 512, 16777216, 16777216, 16777216],[256, 16777216, 16777216, 64, 2097152, 16777216, 1048576, 64, 64, 262144, 16777216, 512, 16384, 18108736, 18108736, 4096, 20239168, 20239168, 256, 16777216, 16777216, 64, 2097152, 16777216, 16777216],29588946⟩,
.last 36 (4,false),
.last 17 (4,false),
.cycle 16 1 true (4),
.last 31 (4,false),
.last 19 (4,false),
.last 33 (4,false),
.far true 4 ⟨0,[0, 1, 2, 3, 2, 2, 2, 1],[1048576, 64, 2097152, 512, 16777216, 512, 16777216, 16777216, 16777216, 2097152, 16777216, 2097152, 18108736, 18108736, 20239168, 32768, 16777216, 32768, 1048576, 1048576, 1048576, 512, 16777216, 512, 16777216],[256, 16777216, 16777216, 64, 2097152, 16777216, 1048576, 64, 64, 262144, 16777216, 512, 16384, 18108736, 17043520, 4096, 18907648, 18907648, 256, 16777216, 16777216, 64, 2097152, 16777216, 16777216],21067218⟩,
.last 17 (4,false),
.last 25 (4,false),
.last 29 (4,false),
.cycle 1 16 true (-1),
.last 27 (4,false),
.cycle 15 8 true (3),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c22_11_10 : canonicalCheck 89 p22_11_10 6 t22_11_10 = true := by decide +kernel
theorem nr22_11_10 : canonicalResiduals p22_11_10 6 t22_11_10 = [] := by decide +kernel
abbrev p22_11_11 := refine p22_11 (5,true) (some ⟨false,true,5⟩)
def t22_11_11 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 true (-1),
.cycle 15 12 true (2),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 32, 4096, 32, 128, 256, 8, 32, 4096, 4096, 4096],[64, 64, 1024, 64, 32, 32, 32, 64, 1024, 32, 32, 32, 4096],7184⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 2, 64],[33, 1, 16, 33, 32, 32, 64],80⟩,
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
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 33, 64],[33, 1, 16, 33, 32, 32, 64],80⟩,
.last 17 (4,false),
.cycle 38 1 false (6),
.cycle 14 13 true (2),
.cycle 1 16 true (-1),
.cycle 15 11 true (3),
.cycle 16 8 true (3),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c22_11_11 : canonicalCheck 89 p22_11_11 6 t22_11_11 = true := by decide +kernel
theorem nr22_11_11 : canonicalResiduals p22_11_11 6 t22_11_11 = [] := by decide +kernel
abbrev p22_11_12 := refine p22_11 (5,true) (some ⟨true,false,0⟩)
def t22_11_12 : PartialAudit := .closed (.split 20 (5,false) (byMove [
.cycle 21 18 true (2),
.cycle 21 18 true (1),
.cycle 21 18 true (0),
.cycle 11 12 true (0),
.last 21 (4,false),
.cycle 23 18 true (0),
.cycle 0 21 true (-1),
.cycle 26 18 true (4),
.cycle 33 18 true (2),
.cycle 9 20 true (-1),
.last 21 (4,false),
.cycle 20 1 true (4),
.cycle 21 18 true (3),
.last 23 (4,false),
.cycle 23 18 true (3),
.cycle 21 18 true (0),
.last 21 (4,false),
.cycle 23 18 true (0),
.cycle 21 18 true (4),
.cycle 1 20 true (-1),
.cycle 25 18 true (3),
.cycle 15 8 true (1),
.last 21 (4,false),
.cycle 20 1 true (4)]))
theorem c22_11_12 : canonicalCheck 89 p22_11_12 6 t22_11_12 = true := by decide +kernel
theorem nr22_11_12 : canonicalResiduals p22_11_12 6 t22_11_12 = [] := by decide +kernel
abbrev p22_11_13 := refine p22_11 (5,true) (some ⟨true,false,1⟩)
def t22_11_13 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.last 35 (4,false),
.last 34 (4,false),
.last 33 (4,false),
.cycle 11 10 true (0),
.last 19 (4,false),
.last 44 (4,false),
.cycle 0 19 true (-1),
.last 32 (4,false),
.last 39 (4,false),
.cycle 12 16 true (0),
.last 19 (4,false),
.cycle 18 1 true (4),
.last 37 (4,false),
.last 21 (4,false),
.last 39 (4,false),
.last 31 (4,false),
.last 19 (4,false),
.cycle 10 11 true (0),
.last 35 (4,false),
.cycle 1 18 true (-1),
.last 31 (4,false),
.cycle 16 8 true (2),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c22_11_13 : canonicalCheck 89 p22_11_13 6 t22_11_13 = true := by decide +kernel
theorem nr22_11_13 : canonicalResiduals p22_11_13 6 t22_11_13 = [] := by decide +kernel
abbrev p22_11_14 := refine p22_11 (5,true) (some ⟨true,false,2⟩)
def t22_11_14 : PartialAudit := .closed (.split 22 (5,false) (byMove [
.cycle 23 22 true (2),
.cycle 23 22 true (1),
.cycle 23 22 true (0),
.cycle 11 14 true (0),
.last 23 (4,false),
.cycle 39 22 true (-2),
.cycle 0 23 true (-1),
.cycle 27 22 true (4),
.cycle 37 22 true (2),
.cycle 7 24 true (-1),
.last 23 (4,false),
.cycle 22 1 true (4),
.cycle 23 22 true (3),
.last 25 (4,false),
.cycle 23 22 true (3),
.cycle 23 22 true (0),
.last 23 (4,false),
.cycle 12 13 true (0),
.cycle 23 22 true (4),
.cycle 1 22 true (-1),
.cycle 26 22 true (3),
.cycle 16 8 true (1),
.last 23 (4,false),
.cycle 22 1 true (4)]))
theorem c22_11_14 : canonicalCheck 89 p22_11_14 6 t22_11_14 = true := by decide +kernel
theorem nr22_11_14 : canonicalResiduals p22_11_14 6 t22_11_14 = [] := by decide +kernel
abbrev p22_11_15 := refine p22_11 (5,true) (some ⟨true,false,3⟩)
def t22_11_15 : PartialAudit := .closed (.cycle 4 11 false (2))
theorem c22_11_15 : canonicalCheck 89 p22_11_15 6 t22_11_15 = true := by decide +kernel
theorem nr22_11_15 : canonicalResiduals p22_11_15 6 t22_11_15 = [] := by decide +kernel
abbrev p22_11_16 := refine p22_11 (5,true) (some ⟨true,false,4⟩)
def t22_11_16 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 19 (5,false),
.last 22 (5,false),
.cycle 15 2 true (0),
.last 25 (5,false),
.last 17 (5,false),
.last 20 (5,false),
.last 24 (5,false),
.last 20 (5,false),
.last 18 (5,false),
.last 22 (5,false),
.last 20 (5,false),
.cycle 14 2 true (1),
.cycle 6 15 false (2),
.cycle 10 6 true (0),
.cycle 12 4 true (0),
.cycle 5 11 false (2),
.cycle 21 1 false (-1),
.last 20 (5,false),
.last 24 (5,false),
.last 20 (5,false),
.last 18 (5,false),
.cycle 11 6 true (0),
.last 20 (5,false),
.cycle 13 4 true (1)]))
theorem c22_11_16 : canonicalCheck 89 p22_11_16 6 t22_11_16 = true := by decide +kernel
theorem nr22_11_16 : canonicalResiduals p22_11_16 6 t22_11_16 = [] := by decide +kernel
abbrev p22_11_17 := refine p22_11 (5,true) (some ⟨true,false,5⟩)
def t22_11_17 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.last 53 (4,false),
.cycle 23 22 true (1),
.last 17 (4,false),
.cycle 4 22 false (2),
.last 18 (4,false),
.cycle 18 1 false (-2),
.cycle 0 25 true (-1),
.cycle 27 18 true (5),
.last 37 (4,false),
.cycle 8 24 true (-1),
.last 21 (4,false),
.cycle 14 2 true (1),
.cycle 6 15 false (2),
.cycle 10 6 true (0),
.cycle 12 4 true (0),
.cycle 5 11 false (2),
.last 22 (4,false),
.cycle 18 1 false (-2),
.cycle 11 25 true (0),
.cycle 1 20 true (-1),
.last 31 (4,false),
.cycle 11 6 true (0),
.last 21 (4,false),
.cycle 18 3 false (0)]))
theorem c22_11_17 : canonicalCheck 89 p22_11_17 6 t22_11_17 = true := by decide +kernel
theorem nr22_11_17 : canonicalResiduals p22_11_17 6 t22_11_17 = [] := by decide +kernel
abbrev p22_11_18 := refine p22_11 (5,true) (some ⟨true,true,0⟩)
def t22_11_18 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 19 14 true (2),
.cycle 1 18 true (-1),
.cycle 25 14 true (2),
.cycle 11 18 true (0),
.last 19 (4,false),
.cycle 20 14 true (2),
.cycle 0 19 true (-1),
.cycle 26 14 true (5),
.cycle 27 14 true (2),
.cycle 8 14 true (-1),
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 21 14 true (4),
.last 21 (4,false),
.cycle 23 14 true (4),
.cycle 23 14 true (2),
.last 19 (4,false),
.cycle 20 14 true (2),
.cycle 19 14 true (4),
.cycle 1 18 true (-1),
.cycle 25 14 true (4),
.cycle 15 8 true (2),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c22_11_18 : canonicalCheck 89 p22_11_18 6 t22_11_18 = true := by decide +kernel
theorem nr22_11_18 : canonicalResiduals p22_11_18 6 t22_11_18 = [] := by decide +kernel
abbrev p22_11_19 := refine p22_11 (5,true) (some ⟨true,true,1⟩)
def t22_11_19 : PartialAudit := .closed (.split 30 (5,false) (byMove [
.cycle 16 15 true (3),
.cycle 17 14 true (3),
.cycle 2 29 true (-1),
.cycle 1 41 true (-1),
.last 31 (4,false),
.cycle 17 16 true (3),
.cycle 0 31 true (-1),
.cycle 1 41 true (-1),
.cycle 1 50 true (-1),
.cycle 22 18 true (3),
.last 31 (4,false),
.cycle 30 1 true (8),
.cycle 15 17 true (3),
.last 33 (4,false),
.cycle 15 19 true (3),
.cycle 4 27 true (-1),
.last 31 (4,false),
.cycle 25 7 true (5),
.cycle 16 15 true (3),
.cycle 1 30 true (-1),
.cycle 1 40 true (-1),
.cycle 26 8 true (6),
.last 31 (4,false),
.cycle 30 1 true (8)]))
theorem c22_11_19 : canonicalCheck 89 p22_11_19 6 t22_11_19 = true := by decide +kernel
theorem nr22_11_19 : canonicalResiduals p22_11_19 6 t22_11_19 = [] := by decide +kernel
abbrev p22_11_20 := refine p22_11 (5,true) (some ⟨true,true,2⟩)
def t22_11_20 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.last 20 (5,false),
.last 30 (5,false),
.cycle 15 2 true (3),
.last 26 (5,false),
.last 18 (5,false),
.cycle 2 16 true (-1),
.cycle 0 17 true (-1),
.cycle 18 10 true (4),
.last 33 (5,false),
.cycle 3 14 true (-1),
.cycle 16 1 true (4),
.last 17 (5,false),
.cycle 17 10 true (2),
.last 21 (5,false),
.last 19 (5,false),
.cycle 20 10 true (1),
.cycle 17 10 true (3),
.cycle 14 3 true (2),
.last 29 (5,false),
.last 28 (5,false),
.last 27 (5,false),
.cycle 11 8 true (0),
.cycle 16 1 true (4),
.last 17 (5,false)]))
theorem c22_11_20 : canonicalCheck 89 p22_11_20 6 t22_11_20 = true := by decide +kernel
theorem nr22_11_20 : canonicalResiduals p22_11_20 6 t22_11_20 = [] := by decide +kernel
abbrev p22_11_21 := refine p22_11 (5,true) (some ⟨true,true,3⟩)
def t22_11_21 : PartialAudit := .closed (.split 24 (5,false) (byMove [
.cycle 18 28 true (1),
.cycle 18 27 true (1),
.cycle 18 26 true (0),
.cycle 11 16 true (0),
.last 25 (4,false),
.cycle 11 18 true (0),
.cycle 0 25 true (-1),
.cycle 18 19 true (1),
.cycle 18 38 true (0),
.cycle 5 28 true (-1),
.last 25 (4,false),
.cycle 24 1 true (4),
.cycle 18 30 true (1),
.last 27 (4,false),
.cycle 18 32 true (1),
.cycle 18 24 true (0),
.last 25 (4,false),
.cycle 11 17 true (0),
.cycle 18 28 true (1),
.cycle 1 24 true (-1),
.cycle 18 18 true (1),
.cycle 18 8 true (1),
.last 25 (4,false),
.cycle 24 1 true (4)]))
theorem c22_11_21 : canonicalCheck 89 p22_11_21 6 t22_11_21 = true := by decide +kernel
theorem nr22_11_21 : canonicalResiduals p22_11_21 6 t22_11_21 = [] := by decide +kernel
abbrev p22_11_22 := refine p22_11 (5,true) (some ⟨true,true,4⟩)
def t22_11_22 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.last 29 (4,false),
.cycle 1 16 true (-1),
.last 27 (4,false),
.cycle 11 16 true (0),
.last 17 (4,false),
.last 19 (4,false),
.cycle 0 17 true (-1),
.last 28 (4,false),
.last 31 (4,false),
.cycle 8 12 true (-1),
.last 17 (4,false),
.cycle 16 1 true (4),
.last 31 (4,false),
.last 19 (4,false),
.last 33 (4,false),
.last 25 (4,false),
.last 17 (4,false),
.last 21 (4,false),
.last 29 (4,false),
.cycle 1 16 true (-1),
.last 27 (4,false),
.cycle 15 8 true (3),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c22_11_22 : canonicalCheck 89 p22_11_22 6 t22_11_22 = true := by decide +kernel
theorem nr22_11_22 : canonicalResiduals p22_11_22 6 t22_11_22 = [] := by decide +kernel
abbrev p22_11_23 := refine p22_11 (5,true) (some ⟨true,true,5⟩)
def t22_11_23 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 14 17 true (2),
.cycle 14 14 true (2),
.last 18 (4,false),
.cycle 11 18 true (0),
.last 19 (4,false),
.cycle 15 2 true (3),
.cycle 0 17 true (-1),
.cycle 15 12 true (3),
.cycle 30 13 true (4),
.cycle 3 14 true (-1),
.last 17 (4,false),
.cycle 16 1 true (4),
.cycle 14 29 true (2),
.last 24 (4,false),
.cycle 14 20 true (2),
.cycle 11 34 true (0),
.cycle 15 3 true (3),
.cycle 14 3 true (2),
.cycle 14 13 true (2),
.cycle 14 12 true (2),
.cycle 14 11 true (2),
.cycle 11 8 true (0),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c22_11_23 : canonicalCheck 89 p22_11_23 6 t22_11_23 = true := by decide +kernel
theorem nr22_11_23 : canonicalResiduals p22_11_23 6 t22_11_23 = [] := by decide +kernel
def k22_11 : Move → PartialAudit := byPartialMove [t22_11_00,t22_11_01,t22_11_02,t22_11_03,t22_11_04,t22_11_05,t22_11_06,t22_11_07,t22_11_08,t22_11_09,t22_11_10,t22_11_11,t22_11_12,t22_11_13,t22_11_14,t22_11_15,t22_11_16,t22_11_17,t22_11_18,t22_11_19,t22_11_20,t22_11_21,t22_11_22,t22_11_23]
def t22_11 : PartialAudit := .split 14 (5,true) k22_11
theorem q22_11 : zipQueryOK 89 p22_11 14 (5,true) = true := by decide
theorem ck22_11 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p22_11 (5,true) (some m)) (max 6 (m.next.val+1)) (k22_11 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_11_00
  · exact c22_11_06
  · exact c22_11_12
  · exact c22_11_18
  · exact c22_11_01
  · exact c22_11_07
  · exact c22_11_13
  · exact c22_11_19
  · exact c22_11_02
  · exact c22_11_08
  · exact c22_11_14
  · exact c22_11_20
  · exact c22_11_03
  · exact c22_11_09
  · exact c22_11_15
  · exact c22_11_21
  · exact c22_11_04
  · exact c22_11_10
  · exact c22_11_16
  · exact c22_11_22
  · exact c22_11_05
  · exact c22_11_11
  · exact c22_11_17
  · exact c22_11_23
theorem c22_11 : canonicalCheck 89 p22_11 6 t22_11 = true := by
  simp only [t22_11,canonicalCheck,q22_11,Bool.true_and]
  exact allMoves_of _ ck22_11
theorem nr22_11 : canonicalResiduals p22_11 6 t22_11 = [] := by
  unfold t22_11
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_11_00
  · exact nr22_11_06
  · exact nr22_11_12
  · exact nr22_11_18
  · exact nr22_11_01
  · exact nr22_11_07
  · exact nr22_11_13
  · exact nr22_11_19
  · exact nr22_11_02
  · exact nr22_11_08
  · exact nr22_11_14
  · exact nr22_11_20
  · exact nr22_11_03
  · exact nr22_11_09
  · exact nr22_11_15
  · exact nr22_11_21
  · exact nr22_11_04
  · exact nr22_11_10
  · exact nr22_11_16
  · exact nr22_11_22
  · exact nr22_11_05
  · exact nr22_11_11
  · exact nr22_11_17
  · exact nr22_11_23
abbrev p22_12 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,false,0⟩)
def t22_12 : PartialAudit := .closed (.cycle 6 11 false (1))
theorem c22_12 : canonicalCheck 89 p22_12 5 t22_12 = true := by decide +kernel
theorem nr22_12 : canonicalResiduals p22_12 5 t22_12 = [] := by decide +kernel
abbrev p22_13 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,false,1⟩)
def t22_13 : PartialAudit := .closed (.cycle 10 4 true (0))
theorem c22_13 : canonicalCheck 89 p22_13 5 t22_13 = true := by decide +kernel
theorem nr22_13 : canonicalResiduals p22_13 5 t22_13 = [] := by decide +kernel
abbrev p22_14 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,false,2⟩)
def t22_14 : PartialAudit := .closed (.cycle 12 2 true (0))
theorem c22_14 : canonicalCheck 89 p22_14 5 t22_14 = true := by decide +kernel
theorem nr22_14 : canonicalResiduals p22_14 5 t22_14 = [] := by decide +kernel
abbrev p22_15 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,false,3⟩)
def t22_15 : PartialAudit := .closed (.cycle 5 9 false (1))
theorem c22_15 : canonicalCheck 89 p22_15 5 t22_15 = true := by decide +kernel
theorem nr22_15 : canonicalResiduals p22_15 5 t22_15 = [] := by decide +kernel
end BB6.Agent19Raw40.Raw40C1LC1RA
