import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p22_23 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,true,5⟩)
abbrev p22_23_00 := refine p22_23 (5,true) (some ⟨false,false,0⟩)
def t22_23_00 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 15 4 true (0),
.cycle 21 22 true (3),
.last 20 (4,false),
.cycle 15 19 false (2),
.cycle 17 2 true (1),
.cycle 46 66 false (5),
.cycle 0 47 true (-1),
.cycle 35 15 true (6),
.last 20 (4,false),
.cycle 25 18 true (3),
.last 21 (4,false),
.last 38 (4,false),
.cycle 11 8 true (0),
.cycle 24 5 true (1),
.cycle 23 3 true (1),
.cycle 5 23 false (2),
.cycle 13 6 true (0),
.cycle 14 31 false (3),
.cycle 19 22 true (2),
.cycle 21 18 true (3),
.last 20 (4,false),
.cycle 11 19 true (0),
.last 21 (4,false),
.cycle 23 1 true (3)]))
theorem c22_23_00 : canonicalCheck 89 p22_23_00 6 t22_23_00 = true := by decide +kernel
theorem nr22_23_00 : canonicalResiduals p22_23_00 6 t22_23_00 = [] := by decide +kernel
abbrev p22_23_01 := refine p22_23 (5,true) (some ⟨false,false,1⟩)
def t22_23_01 : PartialAudit := .closed (.split 34 (5,false) (byMove [
.cycle 31 4 true (6),
.cycle 17 18 true (3),
.last 36 (4,false),
.cycle 17 23 true (3),
.cycle 33 2 true (7),
.cycle 17 19 true (3),
.cycle 0 35 true (-1),
.cycle 17 29 true (3),
.cycle 17 34 true (3),
.cycle 21 14 true (3),
.last 35 (4,false),
.cycle 34 1 true (8),
.cycle 17 22 true (3),
.cycle 30 5 true (6),
.cycle 32 3 true (6),
.cycle 11 25 true (0),
.cycle 17 20 true (3),
.cycle 14 21 true (1),
.cycle 18 17 true (3),
.cycle 19 16 true (3),
.cycle 20 15 true (3),
.cycle 11 26 true (0),
.last 35 (4,false),
.cycle 34 1 true (8)]))
theorem c22_23_01 : canonicalCheck 89 p22_23_01 6 t22_23_01 = true := by decide +kernel
theorem nr22_23_01 : canonicalResiduals p22_23_01 6 t22_23_01 = [] := by decide +kernel
abbrev p22_23_02 := refine p22_23 (5,true) (some ⟨false,false,2⟩)
def t22_23_02 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.last 20 (5,false),
.last 38 (5,false),
.cycle 15 2 true (1),
.last 33 (5,false),
.last 18 (5,false),
.cycle 25 1 false (-1),
.last 42 (5,false),
.last 34 (5,false),
.cycle 8 15 true (-1),
.last 38 (5,false),
.last 18 (5,false),
.cycle 2 27 false (3),
.cycle 11 6 true (0),
.last 28 (5,false),
.last 24 (5,false),
.cycle 5 19 false (2),
.cycle 13 4 true (1),
.cycle 25 1 false (-1),
.last 20 (5,false),
.last 34 (5,false),
.last 31 (5,false),
.cycle 11 15 true (0),
.last 18 (5,false),
.last 20 (5,false)]))
theorem c22_23_02 : canonicalCheck 89 p22_23_02 6 t22_23_02 = true := by decide +kernel
theorem nr22_23_02 : canonicalResiduals p22_23_02 6 t22_23_02 = [] := by decide +kernel
abbrev p22_23_03 := refine p22_23 (5,true) (some ⟨false,false,3⟩)
def t22_23_03 : PartialAudit := .closed (.split 29 (5,false) (byMove [
.cycle 26 4 true (-1),
.last 34 (4,false),
.last 31 (4,false),
.cycle 15 15 false (1),
.cycle 28 2 true (0),
.cycle 19 11 false (1),
.cycle 149 45 false (4),
.last 32 (4,false),
.cycle 118 170 false (6),
.cycle 54 56 false (2),
.last 30 (4,false),
.cycle 33 17 false (1),
.cycle 11 19 false (2),
.cycle 60 5 true (-2),
.cycle 58 3 true (-2),
.cycle 15 15 false (1),
.cycle 13 17 false (2),
.cycle 19 11 false (1),
.cycle 122 110 false (7),
.last 32 (4,false),
.cycle 36 74 false (7),
.cycle 11 21 false (2),
.last 30 (4,false),
.cycle 56 1 true (0)]))
theorem c22_23_03 : canonicalCheck 89 p22_23_03 6 t22_23_03 = true := by decide +kernel
theorem nr22_23_03 : canonicalResiduals p22_23_03 6 t22_23_03 = [] := by decide +kernel
abbrev p22_23_04 := refine p22_23 (5,true) (some ⟨false,false,4⟩)
def t22_23_04 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 15 4 true (0),
.cycle 19 20 true (3),
.last 18 (4,false),
.cycle 15 17 false (2),
.cycle 15 2 true (1),
.last 24 (4,false),
.cycle 0 43 true (-1),
.cycle 33 13 true (7),
.last 18 (4,false),
.cycle 23 16 true (3),
.last 19 (4,false),
.last 18 (4,false),
.cycle 11 6 true (0),
.cycle 22 5 true (2),
.cycle 20 3 true (2),
.cycle 5 19 false (2),
.cycle 13 4 true (1),
.last 24 (4,false),
.cycle 19 18 true (3),
.cycle 19 16 true (3),
.last 18 (4,false),
.cycle 11 15 true (0),
.last 19 (4,false),
.cycle 19 1 true (3)]))
theorem c22_23_04 : canonicalCheck 89 p22_23_04 6 t22_23_04 = true := by decide +kernel
theorem nr22_23_04 : canonicalResiduals p22_23_04 6 t22_23_04 = [] := by decide +kernel
abbrev p22_23_05 := refine p22_23 (5,true) (some ⟨false,false,5⟩)
def t22_23_05 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 0 19 false (3),
.cycle 8 15 false (2),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.last 19 (4,false),
.cycle 18 1 false (-2),
.cycle 0 19 false (3),
.cycle 8 15 false (2),
.cycle 20 1 false (0),
.cycle 19 1 false (-1),
.last 19 (4,false),
.cycle 24 1 true (2),
.cycle 11 16 false (2),
.last 21 (4,false),
.cycle 11 18 false (2),
.cycle 19 1 false (-3),
.last 19 (4,false),
.cycle 18 1 false (-2),
.cycle 41 42 false (5),
.cycle 1 18 false (3),
.cycle 8 14 false (2),
.cycle 11 18 false (2),
.last 19 (4,false),
.cycle 29 1 true (-3)]))
theorem c22_23_05 : canonicalCheck 89 p22_23_05 6 t22_23_05 = true := by decide +kernel
theorem nr22_23_05 : canonicalResiduals p22_23_05 6 t22_23_05 = [] := by decide +kernel
abbrev p22_23_06 := refine p22_23 (5,true) (some ⟨false,true,0⟩)
def t22_23_06 : PartialAudit := .closed (.split 38 (5,false) (byMove [
.cycle 35 4 true (6),
.cycle 19 20 true (3),
.last 40 (4,false),
.cycle 0 44 true (-1),
.cycle 37 2 true (7),
.cycle 0 40 true (-1),
.cycle 0 39 true (-1),
.cycle 0 50 true (-1),
.cycle 0 57 true (-1),
.cycle 23 16 true (3),
.last 39 (4,false),
.cycle 38 1 true (8),
.cycle 0 43 true (-1),
.cycle 34 5 true (6),
.cycle 36 3 true (6),
.cycle 11 29 true (0),
.cycle 0 41 true (-1),
.cycle 14 25 true (2),
.cycle 20 19 true (3),
.cycle 21 18 true (3),
.cycle 22 17 true (3),
.cycle 11 30 true (0),
.last 39 (4,false),
.cycle 38 1 true (8)]))
theorem c22_23_06 : canonicalCheck 89 p22_23_06 6 t22_23_06 = true := by decide +kernel
theorem nr22_23_06 : canonicalResiduals p22_23_06 6 t22_23_06 = [] := by decide +kernel
abbrev p22_23_07 := refine p22_23 (5,true) (some ⟨false,true,1⟩)
def t22_23_07 : PartialAudit := .closed (.split 30 (5,false) (byMove [
.cycle 27 4 true (6),
.cycle 15 16 true (3),
.last 32 (4,false),
.cycle 42 11 true (5),
.cycle 29 2 true (7),
.cycle 31 11 true (7),
.cycle 0 31 true (-1),
.cycle 31 11 true (8),
.cycle 22 19 true (3),
.cycle 3 28 true (-1),
.last 31 (4,false),
.cycle 30 1 true (8),
.cycle 31 11 true (6),
.cycle 26 5 true (6),
.cycle 28 3 true (6),
.cycle 34 11 true (5),
.cycle 31 11 true (7),
.cycle 14 17 true (2),
.cycle 16 15 true (3),
.cycle 17 14 true (3),
.cycle 18 13 true (3),
.cycle 11 22 true (0),
.last 31 (4,false),
.cycle 30 1 true (8)]))
theorem c22_23_07 : canonicalCheck 89 p22_23_07 6 t22_23_07 = true := by decide +kernel
theorem nr22_23_07 : canonicalResiduals p22_23_07 6 t22_23_07 = [] := by decide +kernel
abbrev p22_23_08 := refine p22_23 (5,true) (some ⟨false,true,2⟩)
def t22_23_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.last 34 (5,false),
.last 30 (5,false),
.cycle 15 2 true (3),
.last 32 (5,false),
.last 18 (5,false),
.last 68 (5,false),
.cycle 0 17 true (-1),
.last 56 (5,false),
.cycle 8 13 true (-1),
.last 54 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false),
.last 25 (5,false),
.last 21 (5,false),
.last 19 (5,false),
.last 23 (5,false),
.cycle 8 15 true (-1),
.cycle 14 3 true (2),
.last 29 (5,false),
.last 28 (5,false),
.cycle 2 15 true (-1),
.last 56 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false)]))
theorem c22_23_08 : canonicalCheck 89 p22_23_08 6 t22_23_08 = true := by decide +kernel
theorem nr22_23_08 : canonicalResiduals p22_23_08 6 t22_23_08 = [] := by decide +kernel
abbrev p22_23_09 := refine p22_23 (5,true) (some ⟨false,true,3⟩)
def t22_23_09 : PartialAudit := .closed (.split 34 (5,false) (byMove [
.cycle 31 4 true (6),
.cycle 17 18 true (3),
.last 36 (4,false),
.cycle 21 19 true (3),
.cycle 33 2 true (7),
.cycle 21 15 true (3),
.cycle 0 35 true (-1),
.cycle 21 25 true (3),
.cycle 21 30 true (3),
.cycle 21 14 true (3),
.last 35 (4,false),
.cycle 34 1 true (8),
.cycle 21 18 true (3),
.cycle 30 5 true (6),
.cycle 32 3 true (6),
.cycle 11 25 true (0),
.cycle 21 16 true (3),
.cycle 14 21 true (2),
.cycle 18 17 true (3),
.cycle 19 16 true (3),
.cycle 20 15 true (3),
.cycle 11 26 true (0),
.last 35 (4,false),
.cycle 34 1 true (8)]))
theorem c22_23_09 : canonicalCheck 89 p22_23_09 6 t22_23_09 = true := by decide +kernel
theorem nr22_23_09 : canonicalResiduals p22_23_09 6 t22_23_09 = [] := by decide +kernel
abbrev p22_23_10 := refine p22_23 (5,true) (some ⟨false,true,4⟩)
def t22_23_10 : PartialAudit := .closed (.split 16 (5,false) (byMove [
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
.last 30 (4,false),
.cycle 15 5 true (3),
.cycle 15 3 true (3),
.cycle 11 14 true (0),
.last 19 (4,false),
.cycle 14 3 true (2),
.last 29 (4,false),
.last 28 (4,false),
.cycle 2 15 true (-1),
.last 28 (4,false),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c22_23_10 : canonicalCheck 89 p22_23_10 6 t22_23_10 = true := by decide +kernel
theorem nr22_23_10 : canonicalResiduals p22_23_10 6 t22_23_10 = [] := by decide +kernel
abbrev p22_23_11 := refine p22_23 (5,true) (some ⟨false,true,5⟩)
def t22_23_11 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 true (-1),
.cycle 14 24 true (2),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 32, 4096, 32, 128, 256, 8, 2080, 4096, 4096, 4096],[64, 64, 1024, 64, 2048, 32, 2048, 64, 1024, 2080, 2048, 32, 4096],7696⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 2, 64],[33, 1, 16, 33, 32, 32, 64],80⟩,
.last 17 (4,false),
.cycle 26 1 false (0),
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
.cycle 49 1 false (7),
.cycle 14 13 true (2),
.cycle 1 16 true (-1),
.cycle 15 11 true (3),
.cycle 11 16 true (0),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c22_23_11 : canonicalCheck 89 p22_23_11 6 t22_23_11 = true := by decide +kernel
theorem nr22_23_11 : canonicalResiduals p22_23_11 6 t22_23_11 = [] := by decide +kernel
abbrev p22_23_12 := refine p22_23 (5,true) (some ⟨true,false,0⟩)
def t22_23_12 : PartialAudit := .closed (.cycle 11 4 true (0))
theorem c22_23_12 : canonicalCheck 89 p22_23_12 6 t22_23_12 = true := by decide +kernel
theorem nr22_23_12 : canonicalResiduals p22_23_12 6 t22_23_12 = [] := by decide +kernel
abbrev p22_23_13 := refine p22_23 (5,true) (some ⟨true,false,1⟩)
def t22_23_13 : PartialAudit := .closed (.split 24 (5,false) (byMove [
.cycle 21 4 true (2),
.cycle 10 26 true (0),
.last 26 (4,false),
.cycle 16 10 true (1),
.cycle 23 2 true (3),
.cycle 19 6 true (2),
.cycle 0 25 true (-1),
.cycle 15 16 true (1),
.cycle 10 29 true (0),
.cycle 10 22 true (0),
.last 25 (4,false),
.cycle 24 1 true (4),
.cycle 16 9 true (1),
.cycle 20 5 true (2),
.cycle 22 3 true (2),
.cycle 11 15 true (0),
.cycle 18 7 true (2),
.cycle 14 11 true (1),
.cycle 10 25 true (0),
.cycle 10 24 true (0),
.cycle 10 23 true (0),
.cycle 11 16 true (0),
.last 25 (4,false),
.cycle 24 1 true (4)]))
theorem c22_23_13 : canonicalCheck 89 p22_23_13 6 t22_23_13 = true := by decide +kernel
theorem nr22_23_13 : canonicalResiduals p22_23_13 6 t22_23_13 = [] := by decide +kernel
abbrev p22_23_14 := refine p22_23 (5,true) (some ⟨true,false,2⟩)
def t22_23_14 : PartialAudit := .closed (.split 20 (5,false) (byMove [
.cycle 18 4 true (2),
.cycle 12 20 true (0),
.last 22 (4,false),
.cycle 15 8 true (1),
.cycle 19 2 true (3),
.cycle 17 4 true (2),
.cycle 0 21 true (-1),
.cycle 15 14 true (1),
.cycle 12 21 true (0),
.cycle 12 16 true (0),
.last 21 (4,false),
.cycle 20 1 true (4),
.cycle 15 7 true (1),
.cycle 18 5 true (2),
.cycle 18 3 true (2),
.cycle 11 11 true (0),
.cycle 16 5 true (2),
.cycle 14 7 true (1),
.cycle 12 19 true (0),
.cycle 12 18 true (0),
.cycle 12 17 true (0),
.cycle 11 12 true (0),
.last 21 (4,false),
.cycle 20 1 true (4)]))
theorem c22_23_14 : canonicalCheck 89 p22_23_14 6 t22_23_14 = true := by decide +kernel
theorem nr22_23_14 : canonicalResiduals p22_23_14 6 t22_23_14 = [] := by decide +kernel
abbrev p22_23_15 := refine p22_23 (5,true) (some ⟨true,false,3⟩)
def t22_23_15 : PartialAudit := .closed (.cycle 5 15 false (2))
theorem c22_23_15 : canonicalCheck 89 p22_23_15 6 t22_23_15 = true := by decide +kernel
theorem nr22_23_15 : canonicalResiduals p22_23_15 6 t22_23_15 = [] := by decide +kernel
abbrev p22_23_16 := refine p22_23 (5,true) (some ⟨true,false,4⟩)
def t22_23_16 : PartialAudit := .closed (.cycle 13 2 true (1))
theorem c22_23_16 : canonicalCheck 89 p22_23_16 6 t22_23_16 = true := by decide +kernel
theorem nr22_23_16 : canonicalResiduals p22_23_16 6 t22_23_16 = [] := by decide +kernel
abbrev p22_23_17 := refine p22_23 (5,true) (some ⟨true,false,5⟩)
def t22_23_17 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 14 10 false (2),
.cycle 14 14 false (2),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.last 19 (4,false),
.cycle 18 1 false (-2),
.cycle 6 13 false (2),
.cycle 15 8 true (-2),
.cycle 15 6 true (-2),
.cycle 8 11 false (2),
.cycle 16 4 true (-2),
.cycle 17 2 true (-2),
.cycle 9 10 false (2),
.cycle 12 8 false (2),
.cycle 7 12 false (2),
.cycle 19 1 false (-3),
.last 19 (4,false),
.cycle 18 1 false (-2),
.cycle 15 7 false (1),
.cycle 10 9 false (2),
.cycle 12 7 false (2),
.cycle 5 14 false (2),
.cycle 15 5 false (1),
.cycle 16 3 false (0)]))
theorem c22_23_17 : canonicalCheck 89 p22_23_17 6 t22_23_17 = true := by decide +kernel
theorem nr22_23_17 : canonicalResiduals p22_23_17 6 t22_23_17 = [] := by decide +kernel
abbrev p22_23_18 := refine p22_23 (5,true) (some ⟨true,true,0⟩)
def t22_23_18 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 15 4 true (2),
.cycle 20 14 true (3),
.last 20 (4,false),
.cycle 20 14 true (1),
.cycle 17 2 true (3),
.cycle 19 14 true (3),
.cycle 0 19 true (-1),
.cycle 26 14 true (5),
.cycle 11 17 true (0),
.cycle 19 14 true (1),
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 19 14 true (2),
.cycle 15 5 true (2),
.cycle 16 3 true (2),
.cycle 11 9 true (0),
.cycle 19 14 true (3),
.cycle 14 5 true (2),
.cycle 19 14 true (4),
.cycle 19 14 true (3),
.cycle 19 14 true (2),
.cycle 11 10 true (0),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c22_23_18 : canonicalCheck 89 p22_23_18 6 t22_23_18 = true := by decide +kernel
theorem nr22_23_18 : canonicalResiduals p22_23_18 6 t22_23_18 = [] := by decide +kernel
abbrev p22_23_19 := refine p22_23 (5,true) (some ⟨true,true,1⟩)
def t22_23_19 : PartialAudit := .closed (.split 30 (5,false) (byMove [
.cycle 27 4 true (6),
.cycle 15 16 true (3),
.last 32 (4,false),
.cycle 17 19 true (3),
.cycle 29 2 true (7),
.cycle 17 15 true (3),
.cycle 0 31 true (-1),
.cycle 17 25 true (3),
.cycle 17 28 true (3),
.cycle 19 12 true (3),
.last 31 (4,false),
.cycle 30 1 true (8),
.cycle 17 18 true (3),
.cycle 26 5 true (6),
.cycle 28 3 true (6),
.cycle 11 21 true (0),
.cycle 17 16 true (3),
.cycle 14 17 true (2),
.cycle 16 15 true (3),
.cycle 17 14 true (3),
.cycle 18 13 true (3),
.cycle 11 22 true (0),
.last 31 (4,false),
.cycle 30 1 true (8)]))
theorem c22_23_19 : canonicalCheck 89 p22_23_19 6 t22_23_19 = true := by decide +kernel
theorem nr22_23_19 : canonicalResiduals p22_23_19 6 t22_23_19 = [] := by decide +kernel
abbrev p22_23_20 := refine p22_23 (5,true) (some ⟨true,true,2⟩)
def t22_23_20 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.last 20 (5,false),
.last 30 (5,false),
.cycle 15 2 true (3),
.last 32 (5,false),
.last 18 (5,false),
.last 28 (5,false),
.cycle 0 17 true (-1),
.last 38 (5,false),
.last 39 (5,false),
.last 26 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false),
.last 31 (5,false),
.last 21 (5,false),
.last 19 (5,false),
.cycle 11 7 true (0),
.last 29 (5,false),
.cycle 14 3 true (2),
.last 29 (5,false),
.last 28 (5,false),
.last 27 (5,false),
.cycle 11 8 true (0),
.cycle 16 1 true (4),
.last 17 (5,false)]))
theorem c22_23_20 : canonicalCheck 89 p22_23_20 6 t22_23_20 = true := by decide +kernel
theorem nr22_23_20 : canonicalResiduals p22_23_20 6 t22_23_20 = [] := by decide +kernel
abbrev p22_23_21 := refine p22_23 (5,true) (some ⟨true,true,3⟩)
def t22_23_21 : PartialAudit := .closed (.cycle 11 11 true (0))
theorem c22_23_21 : canonicalCheck 89 p22_23_21 6 t22_23_21 = true := by decide +kernel
theorem nr22_23_21 : canonicalResiduals p22_23_21 6 t22_23_21 = [] := by decide +kernel
abbrev p22_23_22 := refine p22_23 (5,true) (some ⟨true,true,4⟩)
def t22_23_22 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 15 4 true (2),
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
theorem c22_23_22 : canonicalCheck 89 p22_23_22 6 t22_23_22 = true := by decide +kernel
theorem nr22_23_22 : canonicalResiduals p22_23_22 6 t22_23_22 = [] := by decide +kernel
abbrev p22_23_23 := refine p22_23 (5,true) (some ⟨true,true,5⟩)
def t22_23_23 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 16 4 true (2),
.cycle 14 14 true (2),
.last 18 (4,false),
.cycle 15 6 true (1),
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
theorem c22_23_23 : canonicalCheck 89 p22_23_23 6 t22_23_23 = true := by decide +kernel
theorem nr22_23_23 : canonicalResiduals p22_23_23 6 t22_23_23 = [] := by decide +kernel
def k22_23 : Move → PartialAudit := byPartialMove [t22_23_00,t22_23_01,t22_23_02,t22_23_03,t22_23_04,t22_23_05,t22_23_06,t22_23_07,t22_23_08,t22_23_09,t22_23_10,t22_23_11,t22_23_12,t22_23_13,t22_23_14,t22_23_15,t22_23_16,t22_23_17,t22_23_18,t22_23_19,t22_23_20,t22_23_21,t22_23_22,t22_23_23]
def t22_23 : PartialAudit := .split 14 (5,true) k22_23
theorem q22_23 : zipQueryOK 89 p22_23 14 (5,true) = true := by decide
theorem ck22_23 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p22_23 (5,true) (some m)) (max 6 (m.next.val+1)) (k22_23 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_23_00
  · exact c22_23_06
  · exact c22_23_12
  · exact c22_23_18
  · exact c22_23_01
  · exact c22_23_07
  · exact c22_23_13
  · exact c22_23_19
  · exact c22_23_02
  · exact c22_23_08
  · exact c22_23_14
  · exact c22_23_20
  · exact c22_23_03
  · exact c22_23_09
  · exact c22_23_15
  · exact c22_23_21
  · exact c22_23_04
  · exact c22_23_10
  · exact c22_23_16
  · exact c22_23_22
  · exact c22_23_05
  · exact c22_23_11
  · exact c22_23_17
  · exact c22_23_23
theorem c22_23 : canonicalCheck 89 p22_23 6 t22_23 = true := by
  simp only [t22_23,canonicalCheck,q22_23,Bool.true_and]
  exact allMoves_of _ ck22_23
theorem nr22_23 : canonicalResiduals p22_23 6 t22_23 = [] := by
  unfold t22_23
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_23_00
  · exact nr22_23_06
  · exact nr22_23_12
  · exact nr22_23_18
  · exact nr22_23_01
  · exact nr22_23_07
  · exact nr22_23_13
  · exact nr22_23_19
  · exact nr22_23_02
  · exact nr22_23_08
  · exact nr22_23_14
  · exact nr22_23_20
  · exact nr22_23_03
  · exact nr22_23_09
  · exact nr22_23_15
  · exact nr22_23_21
  · exact nr22_23_04
  · exact nr22_23_10
  · exact nr22_23_16
  · exact nr22_23_22
  · exact nr22_23_05
  · exact nr22_23_11
  · exact nr22_23_17
  · exact nr22_23_23
end BB6.Agent19Raw40.Raw40C1LC1RA
