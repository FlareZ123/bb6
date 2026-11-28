import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p10_05 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,false,5⟩)
abbrev p10_05_00 := refine p10_05 (5,false) (some ⟨false,false,0⟩)
def t10_05_00 : PartialAudit := .closed (.cycle 0 33 false (3))
theorem c10_05_00 : canonicalCheck 89 p10_05_00 6 t10_05_00 = true := by decide +kernel
theorem nr10_05_00 : canonicalResiduals p10_05_00 6 t10_05_00 = [] := by decide +kernel
abbrev p10_05_01 := refine p10_05 (5,false) (some ⟨false,false,1⟩)
def t10_05_01 : PartialAudit := .closed (.split 42 (4,false) (byMove [
.cycle 22 21 true (0),
.cycle 23 20 true (0),
.cycle 24 19 true (0),
.cycle 11 34 true (-1),
.last 45 (5,true),
.cycle 20 23 true (0),
.cycle 0 43 true (-1),
.cycle 35 16 true (2),
.cycle 29 27 true (0),
.cycle 12 42 true (-1),
.cycle 42 1 true (6),
.cycle 35 17 true (2),
.cycle 21 23 true (0),
.cycle 40 3 true (4),
.cycle 21 25 true (0),
.cycle 26 17 true (0),
.last 45 (5,true),
.cycle 21 25 true (0),
.cycle 12 59 true (-1),
.cycle 1 42 true (-1),
.cycle 35 15 true (2),
.cycle 18 30 true (0),
.cycle 42 1 true (6),
.cycle 12 61 true (-1)]))
theorem c10_05_01 : canonicalCheck 89 p10_05_01 6 t10_05_01 = true := by decide +kernel
theorem nr10_05_01 : canonicalResiduals p10_05_01 6 t10_05_01 = [] := by decide +kernel
abbrev p10_05_02 := refine p10_05 (5,false) (some ⟨false,false,2⟩)
def t10_05_02 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 29 30 true (-1),
.cycle 8 13 false (1),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.cycle 16 1 false (0),
.cycle 19 1 false (-1),
.cycle 0 25 true (-1),
.cycle 21 16 true (1),
.cycle 28 1 false (4),
.cycle 17 1 false (1),
.cycle 21 1 false (1),
.cycle 19 1 false (1),
.cycle 27 26 true (1),
.cycle 33 3 true (1),
.cycle 31 30 true (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (0),
.cycle 19 1 false (-1),
.cycle 49 22 true (3),
.cycle 1 22 true (-1),
.cycle 30 26 true (1),
.cycle 8 10 true (-1),
.last 19 (5,true),
.last 20 (5,true)]))
theorem c10_05_02 : canonicalCheck 89 p10_05_02 6 t10_05_02 = true := by decide +kernel
theorem nr10_05_02 : canonicalResiduals p10_05_02 6 t10_05_02 = [] := by decide +kernel
abbrev p10_05_03 := refine p10_05 (5,false) (some ⟨false,false,3⟩)
def t10_05_03 : PartialAudit := .closed (.split 34 (4,false) (byMove [
.cycle 50 1 false (-4),
.cycle 11 52 false (3),
.cycle 11 28 false (3),
.cycle 11 26 false (3),
.last 37 (5,true),
.cycle 22 13 false (2),
.cycle 46 80 false (6),
.cycle 24 18 true (-3),
.cycle 83 82 false (5),
.cycle 11 28 false (3),
.cycle 34 1 true (2),
.cycle 11 28 false (3),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 472, 64, 472, 128, 256, 8, 472, 472, 472, 4096],[64, 64, 16, 64, 472, 4096, 472, 64, 16, 472, 4096, 4096, 4096],4096⟩,
.cycle 32 3 true (0),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 472, 64, 472, 128, 256, 8, 472, 472, 472, 4096],[64, 64, 16, 64, 472, 4096, 472, 64, 16, 472, 4096, 4096, 4096],4096⟩,
.cycle 11 26 false (3),
.last 37 (5,true),
.cycle 22 13 false (2),
.cycle 130 1 false (-6),
.cycle 39 62 false (3),
.cycle 38 66 false (3),
.cycle 11 56 false (3),
.cycle 34 1 true (2),
.proven BB6.Agent19Raw40.A1LC1RACompact.M36.table BB6.Agent19Raw40.A1LC1RACompact.M36.never]))
theorem c10_05_03 : canonicalCheck 89 p10_05_03 6 t10_05_03 = true := by decide +kernel
theorem nr10_05_03 : canonicalResiduals p10_05_03 6 t10_05_03 = [] := by decide +kernel
abbrev p10_05_04 := refine p10_05 (5,false) (some ⟨false,false,4⟩)
def t10_05_04 : PartialAudit := .closed (.split 17 (4,false) (byMove [
.cycle 0 18 false (3),
.cycle 8 14 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 16 2 false (-2),
.cycle 0 18 false (3),
.cycle 8 14 false (1),
.cycle 19 1 false (-1),
.cycle 18 1 false (-2),
.cycle 29 1 true (1),
.cycle 16 2 true (-3),
.cycle 11 15 false (1),
.last 35 (5,true),
.cycle 11 17 false (1),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 16 2 false (-2),
.last 35 (5,true),
.cycle 1 17 false (3),
.cycle 8 13 false (1),
.cycle 8 11 false (1),
.last 23 (5,true),
.cycle 14 4 false (0)]))
theorem c10_05_04 : canonicalCheck 89 p10_05_04 6 t10_05_04 = true := by decide +kernel
theorem nr10_05_04 : canonicalResiduals p10_05_04 6 t10_05_04 = [] := by decide +kernel
abbrev p10_05_05 := refine p10_05 (5,false) (some ⟨false,false,5⟩)
def t10_05_05 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 0 16 false (3),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 0 22 true (-1),
.cycle 30 26 true (1),
.cycle 17 1 false (1),
.cycle 16 1 false (0),
.last 16 (4,false),
.cycle 16 1 false (0),
.last 34 (4,false),
.last 18 (4,false),
.cycle 32 1 false (-2),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.last 42 (4,false),
.cycle 26 26 true (-1),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 14 2 true (-1)]))
theorem c10_05_05 : canonicalCheck 89 p10_05_05 6 t10_05_05 = true := by decide +kernel
theorem nr10_05_05 : canonicalResiduals p10_05_05 6 t10_05_05 = [] := by decide +kernel
abbrev p10_05_06 := refine p10_05 (5,false) (some ⟨false,true,0⟩)
def t10_05_06 : PartialAudit := .closed (.cycle 0 21 true (-1))
theorem c10_05_06 : canonicalCheck 89 p10_05_06 6 t10_05_06 = true := by decide +kernel
theorem nr10_05_06 : canonicalResiduals p10_05_06 6 t10_05_06 = [] := by decide +kernel
abbrev p10_05_07 := refine p10_05 (5,false) (some ⟨false,true,1⟩)
def t10_05_07 : PartialAudit := .closed (.split 32 (4,false) (byMove [
.cycle 27 17 true (3),
.cycle 1 32 true (-1),
.cycle 20 13 true (2),
.cycle 16 22 true (2),
.cycle 17 17 true (2),
.cycle 18 15 true (2),
.cycle 0 33 true (-1),
.cycle 19 14 true (2),
.cycle 27 19 true (3),
.cycle 8 28 true (-1),
.cycle 32 1 true (6),
.cycle 18 15 true (2),
.cycle 27 19 true (3),
.cycle 30 3 true (4),
.cycle 27 21 true (3),
.cycle 22 11 true (2),
.cycle 13 21 true (0),
.cycle 27 19 true (3),
.cycle 27 17 true (3),
.cycle 1 32 true (-1),
.cycle 20 13 true (2),
.cycle 16 22 true (2),
.cycle 32 1 true (6),
.cycle 18 15 true (2)]))
theorem c10_05_07 : canonicalCheck 89 p10_05_07 6 t10_05_07 = true := by decide +kernel
theorem nr10_05_07 : canonicalResiduals p10_05_07 6 t10_05_07 = [] := by decide +kernel
abbrev p10_05_08 := refine p10_05 (5,false) (some ⟨false,true,2⟩)
def t10_05_08 : PartialAudit := .closed (.cycle 8 19 true (-1))
theorem c10_05_08 : canonicalCheck 89 p10_05_08 6 t10_05_08 = true := by decide +kernel
theorem nr10_05_08 : canonicalResiduals p10_05_08 6 t10_05_08 = [] := by decide +kernel
abbrev p10_05_09 := refine p10_05 (5,false) (some ⟨false,true,3⟩)
def t10_05_09 : PartialAudit := .closed (.cycle 8 9 false (1))
theorem c10_05_09 : canonicalCheck 89 p10_05_09 6 t10_05_09 = true := by decide +kernel
theorem nr10_05_09 : canonicalResiduals p10_05_09 6 t10_05_09 = [] := by decide +kernel
abbrev p10_05_10 := refine p10_05 (5,false) (some ⟨false,true,4⟩)
def t10_05_10 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 21 21 true (1),
.cycle 26 26 true (0),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.cycle 19 1 false (-1),
.cycle 14 2 true (0),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 4, 16, 128, 256, 8, 20, 4, 16, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4096, 4096, 4096],4096⟩,
.cycle 8 19 true (-1),
.cycle 21 1 true (3),
.last 16 (5,true),
.cycle 9 34 true (-1),
.cycle 25 3 true (2),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.cycle 19 1 false (-1),
.cycle 13 4 true (0),
.cycle 11 26 true (0),
.cycle 1 21 true (-1),
.cycle 19 13 true (2),
.cycle 30 9 true (1),
.last 17 (5,true),
.last 16 (5,true)]))
theorem c10_05_10 : canonicalCheck 89 p10_05_10 6 t10_05_10 = true := by decide +kernel
theorem nr10_05_10 : canonicalResiduals p10_05_10 6 t10_05_10 = [] := by decide +kernel
abbrev p10_05_11 := refine p10_05 (5,false) (some ⟨false,true,5⟩)
def t10_05_11 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.last 20 (4,false),
.cycle 42 1 true (6),
.cycle 8 13 false (2),
.cycle 8 11 false (2),
.last 17 (4,false),
.cycle 20 1 true (2),
.cycle 42 1 true (6),
.cycle 34 1 true (6),
.last 18 (4,false),
.cycle 38 1 true (6),
.cycle 18 1 true (2),
.cycle 18 1 true (4),
.cycle 22 1 true (2),
.cycle 20 1 true (2),
.cycle 24 1 true (2),
.cycle 8 11 false (2),
.last 17 (4,false),
.cycle 15 2 true (1),
.cycle 20 1 true (2),
.cycle 34 1 true (6),
.last 18 (4,false),
.cycle 26 1 true (2),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c10_05_11 : canonicalCheck 89 p10_05_11 6 t10_05_11 = true := by decide +kernel
theorem nr10_05_11 : canonicalResiduals p10_05_11 6 t10_05_11 = [] := by decide +kernel
abbrev p10_05_12 := refine p10_05 (5,false) (some ⟨true,false,0⟩)
def t10_05_12 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c10_05_12 : canonicalCheck 89 p10_05_12 6 t10_05_12 = true := by decide +kernel
theorem nr10_05_12 : canonicalResiduals p10_05_12 6 t10_05_12 = [] := by decide +kernel
abbrev p10_05_13 := refine p10_05 (5,false) (some ⟨true,false,1⟩)
def t10_05_13 : PartialAudit := .closed (.split 22 (4,false) (byMove [
.cycle 35 36 false (2),
.cycle 1 22 false (3),
.cycle 8 18 false (1),
.cycle 8 16 false (1),
.cycle 18 6 false (0),
.cycle 14 9 false (0),
.cycle 0 37 true (-2),
.cycle 32 22 true (0),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 476, 4, 16, 128, 256, 8, 476, 4, 476, 4096],[64, 64, 16, 64, 476, 4096, 476, 64, 16, 476, 4096, 4096, 4096],4096⟩,
.cycle 8 18 false (1),
.cycle 33 1 true (3),
.cycle 45 4 true (0),
.cycle 26 60 false (3),
.cycle 86 3 true (-4),
.cycle 28 64 false (3),
.cycle 8 16 false (1),
.cycle 18 6 false (0),
.cycle 14 9 false (0),
.cycle 35 34 true (-1),
.cycle 24 86 false (4),
.cycle 54 23 false (1),
.cycle 10 21 false (1),
.last 25 (5,true),
.last 32 (5,true)]))
theorem c10_05_13 : canonicalCheck 89 p10_05_13 6 t10_05_13 = true := by decide +kernel
theorem nr10_05_13 : canonicalResiduals p10_05_13 6 t10_05_13 = [] := by decide +kernel
abbrev p10_05_14 := refine p10_05 (5,false) (some ⟨true,false,2⟩)
def t10_05_14 : PartialAudit := .closed (.cycle 11 38 false (3))
theorem c10_05_14 : canonicalCheck 89 p10_05_14 6 t10_05_14 = true := by decide +kernel
theorem nr10_05_14 : canonicalResiduals p10_05_14 6 t10_05_14 = [] := by decide +kernel
abbrev p10_05_15 := refine p10_05 (5,false) (some ⟨true,false,3⟩)
def t10_05_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c10_05_15 : canonicalCheck 89 p10_05_15 6 t10_05_15 = true := by decide +kernel
theorem nr10_05_15 : canonicalResiduals p10_05_15 6 t10_05_15 = [] := by decide +kernel
abbrev p10_05_16 := refine p10_05 (5,false) (some ⟨true,false,4⟩)
def t10_05_16 : PartialAudit := .closed (.split 17 (4,false) (byMove [
.last 32 (5,true),
.last 32 (5,true),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 16 2 false (-2),
.last 32 (5,true),
.last 28 (5,true),
.cycle 29 1 false (5),
.last 30 (5,true),
.cycle 15 3 false (-1),
.last 18 (5,true),
.cycle 9 9 false (1),
.cycle 12 7 false (1),
.cycle 7 11 false (1),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 16 2 false (-2),
.cycle 15 5 false (-1),
.last 28 (5,true),
.last 51 (5,true),
.cycle 5 13 false (1),
.last 19 (5,true),
.last 18 (5,true)]))
theorem c10_05_16 : canonicalCheck 89 p10_05_16 6 t10_05_16 = true := by decide +kernel
theorem nr10_05_16 : canonicalResiduals p10_05_16 6 t10_05_16 = [] := by decide +kernel
abbrev p10_05_17 := refine p10_05 (5,false) (some ⟨true,false,5⟩)
def t10_05_17 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 19 (4,false),
.cycle 28 26 true (0),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 31 30 true (1),
.cycle 41 1 false (1),
.last 17 (4,false),
.cycle 27 26 true (1),
.cycle 17 1 false (-1),
.cycle 17 1 false (1),
.cycle 9 7 false (1),
.cycle 12 5 false (1),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 19 1 false (-1),
.cycle 24 22 true (1),
.last 17 (4,false),
.cycle 5 11 false (1),
.last 18 (4,false),
.cycle 20 3 true (2)]))
theorem c10_05_17 : canonicalCheck 89 p10_05_17 6 t10_05_17 = true := by decide +kernel
theorem nr10_05_17 : canonicalResiduals p10_05_17 6 t10_05_17 = [] := by decide +kernel
abbrev p10_05_18 := refine p10_05 (5,false) (some ⟨true,true,0⟩)
def t10_05_18 : PartialAudit := .closed (.cycle 21 18 true (2))
theorem c10_05_18 : canonicalCheck 89 p10_05_18 6 t10_05_18 = true := by decide +kernel
theorem nr10_05_18 : canonicalResiduals p10_05_18 6 t10_05_18 = [] := by decide +kernel
abbrev p10_05_19 := refine p10_05 (5,false) (some ⟨true,true,1⟩)
def t10_05_19 : PartialAudit := .closed (.split 34 (4,false) (byMove [
.cycle 19 17 true (1),
.cycle 19 16 true (1),
.cycle 20 15 true (1),
.cycle 11 26 true (0),
.last 37 (5,true),
.cycle 18 17 true (1),
.cycle 0 35 true (-1),
.cycle 29 14 true (3),
.cycle 25 21 true (1),
.cycle 12 32 true (0),
.cycle 34 1 true (6),
.cycle 1 35 true (-1),
.cycle 19 19 true (1),
.cycle 32 3 true (4),
.cycle 19 21 true (1),
.cycle 22 13 true (1),
.last 37 (5,true),
.cycle 19 19 true (1),
.cycle 19 17 true (1),
.cycle 1 34 true (-1),
.cycle 29 13 true (3),
.cycle 16 24 true (1),
.cycle 34 1 true (6),
.cycle 18 17 true (1)]))
theorem c10_05_19 : canonicalCheck 89 p10_05_19 6 t10_05_19 = true := by decide +kernel
theorem nr10_05_19 : canonicalResiduals p10_05_19 6 t10_05_19 = [] := by decide +kernel
abbrev p10_05_20 := refine p10_05 (5,false) (some ⟨true,true,2⟩)
def t10_05_20 : PartialAudit := .closed (.cycle 23 22 true (0))
theorem c10_05_20 : canonicalCheck 89 p10_05_20 6 t10_05_20 = true := by decide +kernel
theorem nr10_05_20 : canonicalResiduals p10_05_20 6 t10_05_20 = [] := by decide +kernel
abbrev p10_05_21 := refine p10_05 (5,false) (some ⟨true,true,3⟩)
def t10_05_21 : PartialAudit := .closed (.cycle 4 11 false (2))
theorem c10_05_21 : canonicalCheck 89 p10_05_21 6 t10_05_21 = true := by decide +kernel
theorem nr10_05_21 : canonicalResiduals p10_05_21 6 t10_05_21 = [] := by decide +kernel
abbrev p10_05_22 := refine p10_05 (5,false) (some ⟨true,true,4⟩)
def t10_05_22 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 11 52 false (3),
.cycle 24 22 true (2),
.cycle 8 13 false (1),
.cycle 5 11 false (1),
.last 17 (5,true),
.last 16 (5,true),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.cycle 8 16 true (-1),
.cycle 24 22 true (0),
.cycle 21 1 true (3),
.last 16 (5,true),
.cycle 6 15 false (1),
.cycle 10 6 true (0),
.cycle 12 4 true (0),
.cycle 5 11 false (1),
.last 17 (5,true),
.last 16 (5,true),
.cycle 11 26 true (0),
.cycle 22 18 true (2),
.cycle 29 13 true (3),
.cycle 11 6 true (0),
.last 17 (5,true),
.last 16 (5,true)]))
theorem c10_05_22 : canonicalCheck 89 p10_05_22 6 t10_05_22 = true := by decide +kernel
theorem nr10_05_22 : canonicalResiduals p10_05_22 6 t10_05_22 = [] := by decide +kernel
abbrev p10_05_23 := refine p10_05 (5,false) (some ⟨true,true,5⟩)
def t10_05_23 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.cycle 27 1 true (1),
.cycle 38 1 true (6),
.last 18 (4,false),
.cycle 68 1 true (-2),
.cycle 31 1 true (-3),
.cycle 31 1 true (-3),
.cycle 42 1 true (6),
.cycle 34 1 true (6),
.last 18 (4,false),
.cycle 38 1 true (6),
.cycle 18 1 true (2),
.cycle 18 1 true (4),
.cycle 11 6 true (0),
.cycle 28 1 true (2),
.cycle 24 1 true (2),
.cycle 5 19 false (2),
.last 25 (4,false),
.cycle 18 3 false (0),
.cycle 20 1 true (2),
.cycle 34 1 true (6),
.last 18 (4,false),
.cycle 11 15 true (0),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c10_05_23 : canonicalCheck 89 p10_05_23 6 t10_05_23 = true := by decide +kernel
theorem nr10_05_23 : canonicalResiduals p10_05_23 6 t10_05_23 = [] := by decide +kernel
def k10_05 : Move → PartialAudit := byPartialMove [t10_05_00,t10_05_01,t10_05_02,t10_05_03,t10_05_04,t10_05_05,t10_05_06,t10_05_07,t10_05_08,t10_05_09,t10_05_10,t10_05_11,t10_05_12,t10_05_13,t10_05_14,t10_05_15,t10_05_16,t10_05_17,t10_05_18,t10_05_19,t10_05_20,t10_05_21,t10_05_22,t10_05_23]
def t10_05 : PartialAudit := .split 14 (5,false) k10_05
theorem q10_05 : zipQueryOK 89 p10_05 14 (5,false) = true := by decide
theorem ck10_05 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p10_05 (5,false) (some m)) (max 6 (m.next.val+1)) (k10_05 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_05_00
  · exact c10_05_06
  · exact c10_05_12
  · exact c10_05_18
  · exact c10_05_01
  · exact c10_05_07
  · exact c10_05_13
  · exact c10_05_19
  · exact c10_05_02
  · exact c10_05_08
  · exact c10_05_14
  · exact c10_05_20
  · exact c10_05_03
  · exact c10_05_09
  · exact c10_05_15
  · exact c10_05_21
  · exact c10_05_04
  · exact c10_05_10
  · exact c10_05_16
  · exact c10_05_22
  · exact c10_05_05
  · exact c10_05_11
  · exact c10_05_17
  · exact c10_05_23
theorem c10_05 : canonicalCheck 89 p10_05 6 t10_05 = true := by
  simp only [t10_05,canonicalCheck,q10_05,Bool.true_and]
  exact allMoves_of _ ck10_05
theorem nr10_05 : canonicalResiduals p10_05 6 t10_05 = [] := by
  unfold t10_05
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_05_00
  · exact nr10_05_06
  · exact nr10_05_12
  · exact nr10_05_18
  · exact nr10_05_01
  · exact nr10_05_07
  · exact nr10_05_13
  · exact nr10_05_19
  · exact nr10_05_02
  · exact nr10_05_08
  · exact nr10_05_14
  · exact nr10_05_20
  · exact nr10_05_03
  · exact nr10_05_09
  · exact nr10_05_15
  · exact nr10_05_21
  · exact nr10_05_04
  · exact nr10_05_10
  · exact nr10_05_16
  · exact nr10_05_22
  · exact nr10_05_05
  · exact nr10_05_11
  · exact nr10_05_17
  · exact nr10_05_23
abbrev p10_06 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,true,0⟩)
def t10_06 : PartialAudit := .closed (.cycle 0 22 true (-1))
theorem c10_06 : canonicalCheck 89 p10_06 5 t10_06 = true := by decide +kernel
theorem nr10_06 : canonicalResiduals p10_06 5 t10_06 = [] := by decide +kernel
abbrev p10_07 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,true,1⟩)
def t10_07 : PartialAudit := .closed (.cycle 24 14 true (4))
theorem c10_07 : canonicalCheck 89 p10_07 5 t10_07 = true := by decide +kernel
theorem nr10_07 : canonicalResiduals p10_07 5 t10_07 = [] := by decide +kernel
abbrev p10_08 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,true,2⟩)
abbrev p10_08_00 := refine p10_08 (4,false) (some ⟨false,false,0⟩)
def t10_08_00 : PartialAudit := .closed (.cycle 0 35 true (-2))
theorem c10_08_00 : canonicalCheck 89 p10_08_00 5 t10_08_00 = true := by decide +kernel
theorem nr10_08_00 : canonicalResiduals p10_08_00 5 t10_08_00 = [] := by decide +kernel
abbrev p10_08_01 := refine p10_08 (4,false) (some ⟨false,false,1⟩)
def t10_08_01 : PartialAudit := .closed (.cycle 31 12 true (3))
theorem c10_08_01 : canonicalCheck 89 p10_08_01 5 t10_08_01 = true := by decide +kernel
theorem nr10_08_01 : canonicalResiduals p10_08_01 5 t10_08_01 = [] := by decide +kernel
abbrev p10_08_02 := refine p10_08 (4,false) (some ⟨false,false,2⟩)
def t10_08_02 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 21, 64, 64],[21, 1, 16, 21, 4, 64, 64],96⟩)
theorem c10_08_02 : canonicalCheck 89 p10_08_02 5 t10_08_02 = true := by decide +kernel
theorem nr10_08_02 : canonicalResiduals p10_08_02 5 t10_08_02 = [] := by decide +kernel
abbrev p10_08_03 := refine p10_08 (4,false) (some ⟨false,false,3⟩)
def t10_08_03 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 10, 64, 64],[21, 1, 16, 21, 4, 64, 64],96⟩)
theorem c10_08_03 : canonicalCheck 89 p10_08_03 5 t10_08_03 = true := by decide +kernel
theorem nr10_08_03 : canonicalResiduals p10_08_03 5 t10_08_03 = [] := by decide +kernel
abbrev p10_08_04 := refine p10_08 (4,false) (some ⟨false,false,4⟩)
def t10_08_04 : PartialAudit := .closed (.cycle 44 1 false (0))
theorem c10_08_04 : canonicalCheck 89 p10_08_04 5 t10_08_04 = true := by decide +kernel
theorem nr10_08_04 : canonicalResiduals p10_08_04 5 t10_08_04 = [] := by decide +kernel
abbrev p10_08_05 := refine p10_08 (4,false) (some ⟨false,false,5⟩)
def t10_08_05 : PartialAudit := .closed (.split 35 (5,false) (byMove [
.cycle 0 36 true (-2),
.cycle 31 13 true (3),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 28, 20, 128, 256, 8, 20, 4096, 28, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4, 4096, 4096],5120⟩,
.cycle 17 19 false (6),
.cycle 44 1 false (0),
.last 42 (5,true),
.cycle 0 36 true (-2),
.cycle 31 13 true (3),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 8, 4, 128, 256, 8, 20, 4096, 4, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4, 4096, 4096],5120⟩,
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 20, 8, 128, 256, 8, 20, 4096, 8, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4, 4096, 4096],5120⟩,
.cycle 34 2 true (5),
.cycle 35 1 true (5),
.cycle 29 16 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 8, 16, 128, 256, 8, 20, 4096, 4, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4, 4096, 4096],5120⟩,
.cycle 29 18 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 8, 20, 128, 256, 8, 20, 4096, 20, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4, 4096, 4096],5120⟩,
.cycle 44 2 false (0),
.last 42 (5,true),
.cycle 29 14 true (1),
.cycle 1 35 true (-2),
.cycle 31 12 true (3),
.cycle 29 23 true (1),
.last 37 (5,true),
.cycle 35 1 true (5)]))
theorem c10_08_05 : canonicalCheck 89 p10_08_05 6 t10_08_05 = true := by decide +kernel
theorem nr10_08_05 : canonicalResiduals p10_08_05 6 t10_08_05 = [] := by decide +kernel
abbrev p10_08_06 := refine p10_08 (4,false) (some ⟨false,true,0⟩)
def t10_08_06 : PartialAudit := .closed (.cycle 0 35 true (-2))
theorem c10_08_06 : canonicalCheck 89 p10_08_06 5 t10_08_06 = true := by decide +kernel
theorem nr10_08_06 : canonicalResiduals p10_08_06 5 t10_08_06 = [] := by decide +kernel
abbrev p10_08_07 := refine p10_08 (4,false) (some ⟨false,true,1⟩)
def t10_08_07 : PartialAudit := .closed (.cycle 31 12 true (3))
theorem c10_08_07 : canonicalCheck 89 p10_08_07 5 t10_08_07 = true := by decide +kernel
theorem nr10_08_07 : canonicalResiduals p10_08_07 5 t10_08_07 = [] := by decide +kernel
abbrev p10_08_08 := refine p10_08 (4,false) (some ⟨false,true,2⟩)
def t10_08_08 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 4, 64, 64],[21, 1, 16, 21, 4, 64, 64],96⟩)
theorem c10_08_08 : canonicalCheck 89 p10_08_08 5 t10_08_08 = true := by decide +kernel
theorem nr10_08_08 : canonicalResiduals p10_08_08 5 t10_08_08 = [] := by decide +kernel
abbrev p10_08_09 := refine p10_08 (4,false) (some ⟨false,true,3⟩)
def t10_08_09 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 8, 64, 64],[21, 1, 16, 21, 4, 64, 64],96⟩)
theorem c10_08_09 : canonicalCheck 89 p10_08_09 5 t10_08_09 = true := by decide +kernel
theorem nr10_08_09 : canonicalResiduals p10_08_09 5 t10_08_09 = [] := by decide +kernel
abbrev p10_08_10 := refine p10_08 (4,false) (some ⟨false,true,4⟩)
def t10_08_10 : PartialAudit := .closed (.cycle 34 1 true (6))
theorem c10_08_10 : canonicalCheck 89 p10_08_10 5 t10_08_10 = true := by decide +kernel
theorem nr10_08_10 : canonicalResiduals p10_08_10 5 t10_08_10 = [] := by decide +kernel
abbrev p10_08_11 := refine p10_08 (4,false) (some ⟨false,true,5⟩)
def t10_08_11 : PartialAudit := .closed (.split 35 (5,false) (byMove [
.cycle 0 36 true (-2),
.cycle 31 13 true (3),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 32, 53, 64],[21, 1, 16, 21, 4, 64, 64],64⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 32, 42, 64],[21, 1, 16, 21, 4, 64, 64],64⟩,
.cycle 34 2 true (6),
.last 44 (5,true),
.cycle 0 36 true (-2),
.cycle 31 13 true (3),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 32, 4, 64],[21, 1, 16, 21, 4, 64, 64],64⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 32, 8, 64],[21, 1, 16, 21, 4, 64, 64],64⟩,
.cycle 34 2 true (6),
.cycle 35 1 true (7),
.cycle 29 16 true (1),
.cycle 33 4 true (5),
.cycle 29 18 true (1),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 32, 21, 64],[21, 1, 16, 21, 4, 64, 64],64⟩,
.last 37 (5,true),
.last 44 (5,true),
.cycle 29 14 true (1),
.cycle 1 35 true (-2),
.cycle 31 12 true (3),
.cycle 29 23 true (1),
.cycle 34 2 true (6),
.cycle 35 1 true (7)]))
theorem c10_08_11 : canonicalCheck 89 p10_08_11 6 t10_08_11 = true := by decide +kernel
theorem nr10_08_11 : canonicalResiduals p10_08_11 6 t10_08_11 = [] := by decide +kernel
abbrev p10_08_12 := refine p10_08 (4,false) (some ⟨true,false,0⟩)
def t10_08_12 : PartialAudit := .closed (.cycle 29 15 true (1))
theorem c10_08_12 : canonicalCheck 89 p10_08_12 5 t10_08_12 = true := by decide +kernel
theorem nr10_08_12 : canonicalResiduals p10_08_12 5 t10_08_12 = [] := by decide +kernel
abbrev p10_08_13 := refine p10_08 (4,false) (some ⟨true,false,1⟩)
def t10_08_13 : PartialAudit := .closed (.cycle 33 3 true (5))
theorem c10_08_13 : canonicalCheck 89 p10_08_13 5 t10_08_13 = true := by decide +kernel
theorem nr10_08_13 : canonicalResiduals p10_08_13 5 t10_08_13 = [] := by decide +kernel
abbrev p10_08_14 := refine p10_08 (4,false) (some ⟨true,false,2⟩)
def t10_08_14 : PartialAudit := .closed (.cycle 29 17 true (1))
theorem c10_08_14 : canonicalCheck 89 p10_08_14 5 t10_08_14 = true := by decide +kernel
theorem nr10_08_14 : canonicalResiduals p10_08_14 5 t10_08_14 = [] := by decide +kernel
abbrev p10_08_15 := refine p10_08 (4,false) (some ⟨true,false,3⟩)
def t10_08_15 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 21, 64, 64],[21, 1, 16, 21, 4, 64, 64],96⟩)
theorem c10_08_15 : canonicalCheck 89 p10_08_15 5 t10_08_15 = true := by decide +kernel
theorem nr10_08_15 : canonicalResiduals p10_08_15 5 t10_08_15 = [] := by decide +kernel
abbrev p10_08_16 := refine p10_08 (4,false) (some ⟨true,false,4⟩)
def t10_08_16 : PartialAudit := .closed (.cycle 52 1 false (8))
theorem c10_08_16 : canonicalCheck 89 p10_08_16 5 t10_08_16 = true := by decide +kernel
theorem nr10_08_16 : canonicalResiduals p10_08_16 5 t10_08_16 = [] := by decide +kernel
abbrev p10_08_17 := refine p10_08 (4,false) (some ⟨true,false,5⟩)
def t10_08_17 : PartialAudit := .closed (.split 35 (5,false) (byMove [
.cycle 29 26 true (1),
.cycle 29 19 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 20, 20, 128, 256, 8, 20, 4096, 20, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4, 4096, 4096],5120⟩,
.cycle 17 19 false (6),
.cycle 47 27 true (1),
.last 42 (5,true),
.cycle 29 19 true (1),
.cycle 29 15 true (1),
.cycle 33 3 true (5),
.cycle 29 17 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 4, 16, 128, 256, 8, 20, 4096, 16, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4, 4096, 4096],5120⟩,
.last 36 (5,true),
.cycle 29 21 true (1),
.cycle 29 19 true (1),
.cycle 29 23 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 20, 20, 128, 256, 8, 20, 4096, 20, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4, 4096, 4096],5120⟩,
.cycle 52 1 false (8),
.last 42 (5,true),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 20, 4, 64, 128, 256, 8, 20, 4096, 64, 4096],[64, 64, 16, 64, 4, 4096, 4, 64, 16, 20, 4, 4096, 4096],5120⟩,
.cycle 29 15 true (1),
.cycle 33 3 true (5),
.cycle 29 25 true (1),
.cycle 8 33 true (-2),
.last 36 (5,true)]))
theorem c10_08_17 : canonicalCheck 89 p10_08_17 6 t10_08_17 = true := by decide +kernel
theorem nr10_08_17 : canonicalResiduals p10_08_17 6 t10_08_17 = [] := by decide +kernel
abbrev p10_08_18 := refine p10_08 (4,false) (some ⟨true,true,0⟩)
def t10_08_18 : PartialAudit := .closed (.cycle 29 13 true (1))
theorem c10_08_18 : canonicalCheck 89 p10_08_18 5 t10_08_18 = true := by decide +kernel
theorem nr10_08_18 : canonicalResiduals p10_08_18 5 t10_08_18 = [] := by decide +kernel
abbrev p10_08_19 := refine p10_08 (4,false) (some ⟨true,true,1⟩)
def t10_08_19 : PartialAudit := .closed (.cycle 1 34 true (-2))
theorem c10_08_19 : canonicalCheck 89 p10_08_19 5 t10_08_19 = true := by decide +kernel
theorem nr10_08_19 : canonicalResiduals p10_08_19 5 t10_08_19 = [] := by decide +kernel
abbrev p10_08_20 := refine p10_08 (4,false) (some ⟨true,true,2⟩)
def t10_08_20 : PartialAudit := .closed (.cycle 31 11 true (3))
theorem c10_08_20 : canonicalCheck 89 p10_08_20 5 t10_08_20 = true := by decide +kernel
theorem nr10_08_20 : canonicalResiduals p10_08_20 5 t10_08_20 = [] := by decide +kernel
abbrev p10_08_21 := refine p10_08 (4,false) (some ⟨true,true,3⟩)
def t10_08_21 : PartialAudit := .closed (.cycle 29 22 true (1))
theorem c10_08_21 : canonicalCheck 89 p10_08_21 5 t10_08_21 = true := by decide +kernel
theorem nr10_08_21 : canonicalResiduals p10_08_21 5 t10_08_21 = [] := by decide +kernel
abbrev p10_08_22 := refine p10_08 (4,false) (some ⟨true,true,4⟩)
def t10_08_22 : PartialAudit := .closed (.cycle 34 1 true (6))
theorem c10_08_22 : canonicalCheck 89 p10_08_22 5 t10_08_22 = true := by decide +kernel
theorem nr10_08_22 : canonicalResiduals p10_08_22 5 t10_08_22 = [] := by decide +kernel
abbrev p10_08_23 := refine p10_08 (4,false) (some ⟨true,true,5⟩)
def t10_08_23 : PartialAudit := .closed (.split 35 (5,false) (byMove [
.cycle 29 19 true (1),
.cycle 29 15 true (1),
.cycle 33 3 true (5),
.cycle 29 17 true (1),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 32, 8, 64],[21, 1, 16, 21, 4, 64, 64],64⟩,
.last 36 (5,true),
.cycle 27 66 true (-1),
.cycle 31 13 true (3),
.cycle 8 32 true (-2),
.cycle 31 11 true (3),
.cycle 34 2 true (6),
.cycle 35 1 true (7),
.cycle 29 24 true (1),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 32, 21, 64],[21, 1, 16, 21, 4, 64, 64],64⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 21, 32, 21, 64],[21, 1, 16, 21, 4, 64, 64],64⟩,
.cycle 29 22 true (1),
.cycle 32 4 true (4),
.last 36 (5,true),
.cycle 29 14 true (1),
.cycle 29 13 true (1),
.cycle 2 34 true (-2),
.cycle 31 13 true (3),
.cycle 34 2 true (6),
.cycle 35 1 true (7)]))
theorem c10_08_23 : canonicalCheck 89 p10_08_23 6 t10_08_23 = true := by decide +kernel
theorem nr10_08_23 : canonicalResiduals p10_08_23 6 t10_08_23 = [] := by decide +kernel
def k10_08 : Move → PartialAudit := byPartialMove [t10_08_00,t10_08_01,t10_08_02,t10_08_03,t10_08_04,t10_08_05,t10_08_06,t10_08_07,t10_08_08,t10_08_09,t10_08_10,t10_08_11,t10_08_12,t10_08_13,t10_08_14,t10_08_15,t10_08_16,t10_08_17,t10_08_18,t10_08_19,t10_08_20,t10_08_21,t10_08_22,t10_08_23]
def t10_08 : PartialAudit := .split 34 (4,false) k10_08
theorem q10_08 : zipQueryOK 89 p10_08 34 (4,false) = true := by decide
theorem ck10_08 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p10_08 (4,false) (some m)) (max 5 (m.next.val+1)) (k10_08 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_08_00
  · exact c10_08_06
  · exact c10_08_12
  · exact c10_08_18
  · exact c10_08_01
  · exact c10_08_07
  · exact c10_08_13
  · exact c10_08_19
  · exact c10_08_02
  · exact c10_08_08
  · exact c10_08_14
  · exact c10_08_20
  · exact c10_08_03
  · exact c10_08_09
  · exact c10_08_15
  · exact c10_08_21
  · exact c10_08_04
  · exact c10_08_10
  · exact c10_08_16
  · exact c10_08_22
  · exact c10_08_05
  · exact c10_08_11
  · exact c10_08_17
  · exact c10_08_23
theorem c10_08 : canonicalCheck 89 p10_08 5 t10_08 = true := by
  simp only [t10_08,canonicalCheck,q10_08,Bool.true_and]
  exact allMoves_of _ ck10_08
theorem nr10_08 : canonicalResiduals p10_08 5 t10_08 = [] := by
  unfold t10_08
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_08_00
  · exact nr10_08_06
  · exact nr10_08_12
  · exact nr10_08_18
  · exact nr10_08_01
  · exact nr10_08_07
  · exact nr10_08_13
  · exact nr10_08_19
  · exact nr10_08_02
  · exact nr10_08_08
  · exact nr10_08_14
  · exact nr10_08_20
  · exact nr10_08_03
  · exact nr10_08_09
  · exact nr10_08_15
  · exact nr10_08_21
  · exact nr10_08_04
  · exact nr10_08_10
  · exact nr10_08_16
  · exact nr10_08_22
  · exact nr10_08_05
  · exact nr10_08_11
  · exact nr10_08_17
  · exact nr10_08_23
abbrev p10_09 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,true,3⟩)
def t10_09 : PartialAudit := .closed (.cycle 8 15 true (-1))
theorem c10_09 : canonicalCheck 89 p10_09 5 t10_09 = true := by decide +kernel
theorem nr10_09 : canonicalResiduals p10_09 5 t10_09 = [] := by decide +kernel
end BB6.Agent19Raw40.Raw40C1LC1RA
