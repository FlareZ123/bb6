import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p22_05 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,false,5⟩)
abbrev p22_05_00 := refine p22_05 (5,true) (some ⟨false,false,0⟩)
def t22_05_00 : PartialAudit := .closed (.cycle 0 33 false (3))
theorem c22_05_00 : canonicalCheck 89 p22_05_00 6 t22_05_00 = true := by decide +kernel
theorem nr22_05_00 : canonicalResiduals p22_05_00 6 t22_05_00 = [] := by decide +kernel
abbrev p22_05_01 := refine p22_05 (5,true) (some ⟨false,false,1⟩)
def t22_05_01 : PartialAudit := .closed (.split 42 (4,false) (byMove [
.cycle 18 26 true (0),
.cycle 21 22 true (0),
.cycle 41 2 true (5),
.cycle 35 10 true (2),
.cycle 19 24 true (0),
.cycle 20 23 true (0),
.cycle 0 43 true (-1),
.cycle 35 16 true (2),
.cycle 12 43 true (-1),
.cycle 25 18 true (0),
.cycle 42 1 true (6),
.last 43 (5,false),
.cycle 35 9 true (2),
.cycle 18 27 true (0),
.cycle 18 25 true (0),
.cycle 11 33 true (-1),
.cycle 36 7 true (2),
.cycle 21 25 true (0),
.cycle 22 21 true (0),
.cycle 23 20 true (0),
.cycle 24 19 true (0),
.cycle 11 34 true (-1),
.cycle 42 1 true (6),
.last 43 (5,false)]))
theorem c22_05_01 : canonicalCheck 89 p22_05_01 6 t22_05_01 = true := by decide +kernel
theorem nr22_05_01 : canonicalResiduals p22_05_01 6 t22_05_01 = [] := by decide +kernel
abbrev p22_05_02 := refine p22_05 (5,true) (some ⟨false,false,2⟩)
def t22_05_02 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 40 1 false (-2),
.cycle 23 26 true (0),
.cycle 15 2 true (-1),
.cycle 11 58 false (3),
.last 18 (5,false),
.cycle 19 1 false (-1),
.cycle 0 25 true (-1),
.cycle 21 16 true (1),
.cycle 8 23 true (-1),
.cycle 8 11 false (1),
.last 19 (5,false),
.last 17 (5,false),
.cycle 6 11 false (1),
.cycle 23 1 false (-1),
.cycle 21 1 false (-1),
.cycle 8 9 false (1),
.last 18 (5,false),
.cycle 19 1 false (-1),
.cycle 25 22 true (1),
.cycle 21 20 true (0),
.cycle 27 26 true (-1),
.cycle 4 13 false (2),
.cycle 26 1 true (2),
.last 17 (5,false)]))
theorem c22_05_02 : canonicalCheck 89 p22_05_02 6 t22_05_02 = true := by decide +kernel
theorem nr22_05_02 : canonicalResiduals p22_05_02 6 t22_05_02 = [] := by decide +kernel
abbrev p22_05_03 := refine p22_05 (5,true) (some ⟨false,false,3⟩)
def t22_05_03 : PartialAudit := .closed (.split 34 (4,false) (byMove [
.cycle 44 1 false (-4),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 1280, 8, 4096, 128, 256, 8, 1280, 128, 4096, 4096],[64, 64, 1024, 64, 4096, 136, 1280, 64, 1024, 1280, 1280, 136, 4096],6176⟩,
.cycle 33 2 true (1),
.cycle 11 48 false (3),
.cycle 42 1 false (-4),
.cycle 22 13 false (2),
.cycle 60 1 false (-4),
.cycle 56 1 false (-4),
.cycle 118 1 false (-8),
.cycle 11 50 false (3),
.cycle 34 1 true (2),
.last 35 (5,false),
.cycle 44 1 false (-4),
.cycle 20 17 false (3),
.cycle 20 15 false (3),
.cycle 11 48 false (3),
.cycle 42 1 false (-4),
.cycle 22 13 false (2),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 1480, 64, 4096, 128, 256, 8, 1480, 64, 4096, 4096],[64, 64, 1024, 64, 4096, 1480, 1480, 64, 1024, 1480, 1480, 1480, 4096],6176⟩,
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 1280, 128, 4096, 128, 256, 8, 1280, 128, 4096, 4096],[64, 64, 1024, 64, 4096, 136, 1280, 64, 1024, 1280, 1280, 136, 4096],6176⟩,
.cycle 48 1 false (-4),
.cycle 46 1 false (-4),
.cycle 34 1 true (2),
.last 35 (5,false)]))
theorem c22_05_03 : canonicalCheck 89 p22_05_03 6 t22_05_03 = true := by decide +kernel
theorem nr22_05_03 : canonicalResiduals p22_05_03 6 t22_05_03 = [] := by decide +kernel
abbrev p22_05_04 := refine p22_05 (5,true) (some ⟨false,false,4⟩)
def t22_05_04 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 false (3),
.cycle 8 13 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 0 31 false (3),
.cycle 8 13 false (1),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.last 17 (4,false),
.last 21 (4,false),
.cycle 11 32 false (3),
.last 19 (4,false),
.cycle 11 36 false (3),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.last 31 (4,false),
.cycle 1 16 false (3),
.cycle 8 12 false (1),
.cycle 8 10 false (1),
.last 17 (4,false),
.last 25 (4,false)]))
theorem c22_05_04 : canonicalCheck 89 p22_05_04 6 t22_05_04 = true := by decide +kernel
theorem nr22_05_04 : canonicalResiduals p22_05_04 6 t22_05_04 = [] := by decide +kernel
abbrev p22_05_05 := refine p22_05 (5,true) (some ⟨false,false,5⟩)
def t22_05_05 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 false (3),
.cycle 8 13 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 0 31 false (3),
.cycle 8 13 false (1),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.last 17 (4,false),
.cycle 24 1 true (2),
.cycle 11 32 false (3),
.last 19 (4,false),
.cycle 11 36 false (3),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 27 20 false (1),
.cycle 1 16 false (3),
.cycle 8 12 false (1),
.cycle 8 10 false (1),
.last 17 (4,false),
.cycle 38 1 true (-4)]))
theorem c22_05_05 : canonicalCheck 89 p22_05_05 6 t22_05_05 = true := by decide +kernel
theorem nr22_05_05 : canonicalResiduals p22_05_05 6 t22_05_05 = [] := by decide +kernel
abbrev p22_05_06 := refine p22_05 (5,true) (some ⟨false,true,0⟩)
def t22_05_06 : PartialAudit := .closed (.cycle 0 21 true (-1))
theorem c22_05_06 : canonicalCheck 89 p22_05_06 6 t22_05_06 = true := by decide +kernel
theorem nr22_05_06 : canonicalResiduals p22_05_06 6 t22_05_06 = [] := by decide +kernel
abbrev p22_05_07 := refine p22_05 (5,true) (some ⟨false,true,1⟩)
def t22_05_07 : PartialAudit := .closed (.split 32 (4,false) (byMove [
.cycle 16 18 true (2),
.cycle 27 18 true (3),
.cycle 31 2 true (5),
.cycle 16 24 true (2),
.cycle 17 16 true (2),
.cycle 18 15 true (2),
.cycle 0 33 true (-1),
.cycle 19 14 true (2),
.cycle 27 21 true (3),
.cycle 3 30 true (-1),
.cycle 32 1 true (6),
.last 33 (5,false),
.cycle 26 7 true (3),
.cycle 16 19 true (2),
.cycle 16 17 true (2),
.cycle 23 13 true (2),
.cycle 28 5 true (3),
.cycle 27 19 true (3),
.cycle 27 17 true (3),
.cycle 27 16 true (3),
.cycle 27 15 true (3),
.cycle 11 24 true (0),
.cycle 32 1 true (6),
.last 33 (5,false)]))
theorem c22_05_07 : canonicalCheck 89 p22_05_07 6 t22_05_07 = true := by decide +kernel
theorem nr22_05_07 : canonicalResiduals p22_05_07 6 t22_05_07 = [] := by decide +kernel
abbrev p22_05_08 := refine p22_05 (5,true) (some ⟨false,true,2⟩)
def t22_05_08 : PartialAudit := .closed (.cycle 8 19 true (-1))
theorem c22_05_08 : canonicalCheck 89 p22_05_08 6 t22_05_08 = true := by decide +kernel
theorem nr22_05_08 : canonicalResiduals p22_05_08 6 t22_05_08 = [] := by decide +kernel
abbrev p22_05_09 := refine p22_05 (5,true) (some ⟨false,true,3⟩)
def t22_05_09 : PartialAudit := .closed (.cycle 8 9 false (1))
theorem c22_05_09 : canonicalCheck 89 p22_05_09 6 t22_05_09 = true := by decide +kernel
theorem nr22_05_09 : canonicalResiduals p22_05_09 6 t22_05_09 = [] := by decide +kernel
abbrev p22_05_10 := refine p22_05 (5,true) (some ⟨false,true,4⟩)
def t22_05_10 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 18 26 true (1),
.cycle 26 26 true (0),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 18 (5,false),
.last 16 (5,false),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.cycle 8 41 true (-2),
.cycle 8 19 true (-1),
.last 17 (5,false),
.last 18 (5,false),
.cycle 9 34 true (-1),
.cycle 22 9 true (2),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 18 (5,false),
.last 16 (5,false),
.cycle 11 26 true (0),
.cycle 1 21 true (-1),
.cycle 27 15 true (3),
.cycle 30 9 true (1),
.cycle 21 1 true (3),
.last 18 (5,false)]))
theorem c22_05_10 : canonicalCheck 89 p22_05_10 6 t22_05_10 = true := by decide +kernel
theorem nr22_05_10 : canonicalResiduals p22_05_10 6 t22_05_10 = [] := by decide +kernel
abbrev p22_05_11 := refine p22_05 (5,true) (some ⟨false,true,5⟩)
def t22_05_11 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.last 42 (4,false),
.cycle 26 26 true (0),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 18 1 false (0),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.last 44 (4,false),
.cycle 8 19 true (-1),
.last 18 (4,false),
.cycle 18 1 true (4),
.cycle 9 34 true (-1),
.last 28 (4,false),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 22 1 false (4),
.cycle 11 26 true (0),
.cycle 1 21 true (-1),
.last 32 (4,false),
.cycle 30 9 true (1),
.last 22 (4,false),
.cycle 18 1 true (4)]))
theorem c22_05_11 : canonicalCheck 89 p22_05_11 6 t22_05_11 = true := by decide +kernel
theorem nr22_05_11 : canonicalResiduals p22_05_11 6 t22_05_11 = [] := by decide +kernel
abbrev p22_05_12 := refine p22_05 (5,true) (some ⟨true,false,0⟩)
def t22_05_12 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c22_05_12 : canonicalCheck 89 p22_05_12 6 t22_05_12 = true := by decide +kernel
theorem nr22_05_12 : canonicalResiduals p22_05_12 6 t22_05_12 = [] := by decide +kernel
abbrev p22_05_13 := refine p22_05 (5,true) (some ⟨true,false,1⟩)
def t22_05_13 : PartialAudit := .closed (.split 22 (4,false) (byMove [
.cycle 16 7 false (0),
.cycle 11 48 false (3),
.cycle 21 2 true (-1),
.cycle 5 18 false (1),
.cycle 18 5 false (0),
.cycle 14 9 false (0),
.cycle 24 104 false (6),
.cycle 51 29 false (2),
.cycle 75 93 false (5),
.cycle 3 20 false (3),
.last 25 (5,false),
.last 23 (5,false),
.cycle 16 7 false (0),
.cycle 10 13 false (1),
.cycle 12 11 false (1),
.cycle 5 18 false (1),
.cycle 18 5 false (0),
.cycle 14 9 false (0),
.cycle 24 56 false (3),
.cycle 11 44 false (3),
.cycle 33 32 false (2),
.cycle 11 22 false (1),
.cycle 76 1 true (-2),
.last 23 (5,false)]))
theorem c22_05_13 : canonicalCheck 89 p22_05_13 6 t22_05_13 = true := by decide +kernel
theorem nr22_05_13 : canonicalResiduals p22_05_13 6 t22_05_13 = [] := by decide +kernel
abbrev p22_05_14 := refine p22_05 (5,true) (some ⟨true,false,2⟩)
def t22_05_14 : PartialAudit := .closed (.cycle 11 38 false (3))
theorem c22_05_14 : canonicalCheck 89 p22_05_14 6 t22_05_14 = true := by decide +kernel
theorem nr22_05_14 : canonicalResiduals p22_05_14 6 t22_05_14 = [] := by decide +kernel
abbrev p22_05_15 := refine p22_05 (5,true) (some ⟨true,false,3⟩)
def t22_05_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c22_05_15 : canonicalCheck 89 p22_05_15 6 t22_05_15 = true := by decide +kernel
theorem nr22_05_15 : canonicalResiduals p22_05_15 6 t22_05_15 = [] := by decide +kernel
abbrev p22_05_16 := refine p22_05 (5,true) (some ⟨true,false,4⟩)
def t22_05_16 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.far false 5 ⟨0,[0, 1, 2, 3, 2, 2, 4, 1, 2, 2],[128, 256, 8, 0, 1073741824, 1048576, 524288, 1048576, 32768, 1073741952, 1073741824, 1048704, 8192, 16384, 32768, 1214117312, 1073741824, 1214117312, 128, 256, 134217728, 262272, 1073741824, 1073741824, 8192, 16384, 32768, 262272, 1073741824, 1048576, 1073741824],[262144, 64, 1024, 262144, 134217728, 1073741824, 1073741824, 262144, 4194304, 262272, 1073741824, 262144, 1214117312, 4096, 65536, 1214117312, 1214117312, 1214117312, 128, 64, 1024, 1073741824, 128, 1073741824, 262144, 4096, 65536, 262144, 1073741824, 1073741824, 1073741824],1472984914⟩,
.cycle 8 13 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262272, 16777216, 1, 524288, 1048576, 32768, 16777344, 16777216, 4096, 8192, 16384, 32768, 17051840, 16777216, 4096, 128, 256, 8, 262272, 16777216, 1, 16777216],[262144, 64, 1024, 262144, 128, 16777216, 16777216, 262144, 4194304, 262272, 16777216, 262144, 16789568, 4096, 65536, 16789568, 16785408, 16781312, 128, 64, 1024, 16777216, 128, 16777216, 16777216],21757778⟩,
.last 19 (4,false),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262272, 16777216, 4, 524288, 1048576, 32768, 16777344, 16777216, 16384, 8192, 16384, 32768, 22934984, 16777216, 16384, 128, 256, 8, 262272, 16777216, 4, 16777216],[262144, 64, 1024, 262144, 8, 16777216, 16777216, 262144, 4194304, 262272, 16777216, 262144, 22934984, 4096, 65536, 22934984, 22934984, 22934984, 128, 64, 1024, 16777216, 128, 16777216, 16777216],21757778⟩,
.cycle 17 1 false (-1),
.last 17 (4,false),
.last 19 (4,false),
.far false 5 ⟨0,[0, 1, 2, 3, 2, 2, 4, 1, 2, 2],[128, 256, 8, 0, 1073741824, 262144, 524288, 1048576, 32768, 1073741952, 1073741824, 262272, 8192, 16384, 32768, 1214117312, 1073741824, 1214117312, 128, 256, 134217728, 262272, 1073741824, 1073741824, 8192, 16384, 32768, 262272, 1073741824, 262144, 1073741824],[262144, 64, 1024, 262144, 128, 1073741824, 1073741824, 262144, 4194304, 262272, 1073741824, 262144, 1214117312, 4096, 65536, 1214117312, 1214117312, 1214117312, 128, 64, 1024, 1073741824, 128, 1073741824, 262144, 4096, 65536, 262144, 1073741824, 1073741824, 1073741824],1472984914⟩,
.last 19 (4,false),
.far false 5 ⟨0,[0, 1, 2, 3, 2, 2, 4, 1, 2, 2],[128, 256, 8, 0, 1073741824, 262144, 524288, 1048576, 32768, 1073741952, 1073741824, 1073741824, 8192, 16384, 32768, 1214117312, 1073741824, 1214117312, 128, 256, 134217728, 262272, 1073741824, 128, 8192, 16384, 32768, 262272, 1073741824, 262144, 1073741824],[262144, 64, 1024, 262144, 128, 1073741824, 1073741824, 262144, 4194304, 262272, 1073741824, 262144, 1214117312, 4096, 65536, 1214117312, 1214117312, 1214117312, 128, 64, 1024, 1073741824, 128, 1073741824, 262144, 4096, 65536, 262144, 1048576, 1073741824, 1073741824],1464598354⟩,
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.last 29 (4,false),
.last 19 (4,false),
.last 31 (4,false),
.cycle 8 10 false (1),
.last 17 (4,false),
.last 21 (4,false)]))
theorem c22_05_16 : canonicalCheck 89 p22_05_16 6 t22_05_16 = true := by decide +kernel
theorem nr22_05_16 : canonicalResiduals p22_05_16 6 t22_05_16 = [] := by decide +kernel
abbrev p22_05_17 := refine p22_05 (5,true) (some ⟨true,false,5⟩)
def t22_05_17 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 14 8 false (0),
.cycle 14 12 false (0),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 6 11 false (1),
.proven BB6.Agent19Raw40.A1LC1RACompact.M144.table BB6.Agent19Raw40.A1LC1RACompact.M144.never,
.last 22 (4,false),
.cycle 8 9 false (1),
.last 19 (4,false),
.cycle 15 2 true (-2),
.cycle 9 8 false (1),
.cycle 12 6 false (1),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 15 5 false (-1),
.cycle 10 7 false (1),
.cycle 12 5 false (1),
.cycle 5 12 false (1),
.cycle 15 3 false (-1),
.cycle 14 3 false (0)]))
theorem c22_05_17 : canonicalCheck 89 p22_05_17 6 t22_05_17 = true := by decide +kernel
theorem nr22_05_17 : canonicalResiduals p22_05_17 6 t22_05_17 = [] := by decide +kernel
abbrev p22_05_18 := refine p22_05 (5,true) (some ⟨true,true,0⟩)
def t22_05_18 : PartialAudit := .closed (.cycle 21 18 true (2))
theorem c22_05_18 : canonicalCheck 89 p22_05_18 6 t22_05_18 = true := by decide +kernel
theorem nr22_05_18 : canonicalResiduals p22_05_18 6 t22_05_18 = [] := by decide +kernel
abbrev p22_05_19 := refine p22_05 (5,true) (some ⟨true,true,1⟩)
def t22_05_19 : PartialAudit := .closed (.split 34 (4,false) (byMove [
.cycle 16 20 true (1),
.cycle 19 18 true (1),
.cycle 33 2 true (5),
.cycle 29 8 true (3),
.cycle 17 18 true (1),
.cycle 18 17 true (1),
.cycle 0 35 true (-1),
.cycle 29 14 true (3),
.cycle 12 33 true (0),
.cycle 21 14 true (1),
.cycle 34 1 true (6),
.last 35 (5,false),
.cycle 29 7 true (3),
.cycle 16 21 true (1),
.cycle 16 19 true (1),
.cycle 11 25 true (0),
.cycle 30 5 true (3),
.cycle 19 19 true (1),
.cycle 19 17 true (1),
.cycle 19 16 true (1),
.cycle 20 15 true (1),
.cycle 11 26 true (0),
.cycle 34 1 true (6),
.last 35 (5,false)]))
theorem c22_05_19 : canonicalCheck 89 p22_05_19 6 t22_05_19 = true := by decide +kernel
theorem nr22_05_19 : canonicalResiduals p22_05_19 6 t22_05_19 = [] := by decide +kernel
abbrev p22_05_20 := refine p22_05 (5,true) (some ⟨true,true,2⟩)
def t22_05_20 : PartialAudit := .closed (.cycle 23 22 true (0))
theorem c22_05_20 : canonicalCheck 89 p22_05_20 6 t22_05_20 = true := by decide +kernel
theorem nr22_05_20 : canonicalResiduals p22_05_20 6 t22_05_20 = [] := by decide +kernel
abbrev p22_05_21 := refine p22_05 (5,true) (some ⟨true,true,3⟩)
def t22_05_21 : PartialAudit := .closed (.cycle 4 11 false (2))
theorem c22_05_21 : canonicalCheck 89 p22_05_21 6 t22_05_21 = true := by decide +kernel
theorem nr22_05_21 : canonicalResiduals p22_05_21 6 t22_05_21 = [] := by decide +kernel
abbrev p22_05_22 := refine p22_05 (5,true) (some ⟨true,true,4⟩)
def t22_05_22 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 11 52 false (3),
.cycle 24 22 true (2),
.cycle 15 2 true (0),
.cycle 5 11 false (1),
.last 20 (5,false),
.cycle 14 2 true (0),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.cycle 8 16 true (-1),
.cycle 24 22 true (0),
.last 17 (5,false),
.last 20 (5,false),
.cycle 6 15 false (1),
.cycle 10 6 true (0),
.cycle 12 4 true (0),
.cycle 5 11 false (1),
.last 20 (5,false),
.cycle 13 4 true (0),
.cycle 11 26 true (0),
.cycle 22 18 true (2),
.cycle 19 15 true (1),
.cycle 11 6 true (0),
.cycle 21 1 true (3),
.last 20 (5,false)]))
theorem c22_05_22 : canonicalCheck 89 p22_05_22 6 t22_05_22 = true := by decide +kernel
theorem nr22_05_22 : canonicalResiduals p22_05_22 6 t22_05_22 = [] := by decide +kernel
abbrev p22_05_23 := refine p22_05 (5,true) (some ⟨true,true,5⟩)
def t22_05_23 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 11 52 false (3),
.cycle 24 22 true (2),
.last 17 (4,false),
.cycle 5 11 false (1),
.last 21 (4,false),
.cycle 14 2 true (0),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.cycle 8 16 true (-1),
.cycle 24 22 true (0),
.last 18 (4,false),
.cycle 18 1 true (4),
.cycle 6 15 false (1),
.cycle 10 6 true (0),
.cycle 12 4 true (0),
.cycle 5 11 false (1),
.last 21 (4,false),
.cycle 18 3 true (2),
.cycle 11 26 true (0),
.cycle 22 18 true (2),
.last 34 (4,false),
.cycle 11 6 true (0),
.last 22 (4,false),
.cycle 18 1 true (4)]))
theorem c22_05_23 : canonicalCheck 89 p22_05_23 6 t22_05_23 = true := by decide +kernel
theorem nr22_05_23 : canonicalResiduals p22_05_23 6 t22_05_23 = [] := by decide +kernel
def k22_05 : Move → PartialAudit := byPartialMove [t22_05_00,t22_05_01,t22_05_02,t22_05_03,t22_05_04,t22_05_05,t22_05_06,t22_05_07,t22_05_08,t22_05_09,t22_05_10,t22_05_11,t22_05_12,t22_05_13,t22_05_14,t22_05_15,t22_05_16,t22_05_17,t22_05_18,t22_05_19,t22_05_20,t22_05_21,t22_05_22,t22_05_23]
def t22_05 : PartialAudit := .split 14 (5,true) k22_05
theorem q22_05 : zipQueryOK 89 p22_05 14 (5,true) = true := by decide
theorem ck22_05 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p22_05 (5,true) (some m)) (max 6 (m.next.val+1)) (k22_05 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_05_00
  · exact c22_05_06
  · exact c22_05_12
  · exact c22_05_18
  · exact c22_05_01
  · exact c22_05_07
  · exact c22_05_13
  · exact c22_05_19
  · exact c22_05_02
  · exact c22_05_08
  · exact c22_05_14
  · exact c22_05_20
  · exact c22_05_03
  · exact c22_05_09
  · exact c22_05_15
  · exact c22_05_21
  · exact c22_05_04
  · exact c22_05_10
  · exact c22_05_16
  · exact c22_05_22
  · exact c22_05_05
  · exact c22_05_11
  · exact c22_05_17
  · exact c22_05_23
theorem c22_05 : canonicalCheck 89 p22_05 6 t22_05 = true := by
  simp only [t22_05,canonicalCheck,q22_05,Bool.true_and]
  exact allMoves_of _ ck22_05
theorem nr22_05 : canonicalResiduals p22_05 6 t22_05 = [] := by
  unfold t22_05
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_05_00
  · exact nr22_05_06
  · exact nr22_05_12
  · exact nr22_05_18
  · exact nr22_05_01
  · exact nr22_05_07
  · exact nr22_05_13
  · exact nr22_05_19
  · exact nr22_05_02
  · exact nr22_05_08
  · exact nr22_05_14
  · exact nr22_05_20
  · exact nr22_05_03
  · exact nr22_05_09
  · exact nr22_05_15
  · exact nr22_05_21
  · exact nr22_05_04
  · exact nr22_05_10
  · exact nr22_05_16
  · exact nr22_05_22
  · exact nr22_05_05
  · exact nr22_05_11
  · exact nr22_05_17
  · exact nr22_05_23
abbrev p22_06 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,true,0⟩)
def t22_06 : PartialAudit := .closed (.cycle 0 22 true (-1))
theorem c22_06 : canonicalCheck 89 p22_06 5 t22_06 = true := by decide +kernel
theorem nr22_06 : canonicalResiduals p22_06 5 t22_06 = [] := by decide +kernel
abbrev p22_07 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,true,1⟩)
def t22_07 : PartialAudit := .closed (.cycle 24 14 true (4))
theorem c22_07 : canonicalCheck 89 p22_07 5 t22_07 = true := by decide +kernel
theorem nr22_07 : canonicalResiduals p22_07 5 t22_07 = [] := by decide +kernel
abbrev p22_08 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,true,2⟩)
def t22_08 : PartialAudit := .closed (.cycle 8 12 true (-1))
theorem c22_08 : canonicalCheck 89 p22_08 5 t22_08 = true := by decide +kernel
theorem nr22_08 : canonicalResiduals p22_08 5 t22_08 = [] := by decide +kernel
abbrev p22_09 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,true,3⟩)
def t22_09 : PartialAudit := .closed (.cycle 20 18 true (0))
theorem c22_09 : canonicalCheck 89 p22_09 5 t22_09 = true := by decide +kernel
theorem nr22_09 : canonicalResiduals p22_09 5 t22_09 = [] := by decide +kernel
abbrev p22_10 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,true,4⟩)
abbrev p22_10_00 := refine p22_10 (4,false) (some ⟨false,false,0⟩)
def t22_10_00 : PartialAudit := .closed (.cycle 0 17 true (-1))
theorem c22_10_00 : canonicalCheck 89 p22_10_00 5 t22_10_00 = true := by decide +kernel
theorem nr22_10_00 : canonicalResiduals p22_10_00 5 t22_10_00 = [] := by decide +kernel
abbrev p22_10_01 := refine p22_10 (4,false) (some ⟨false,false,1⟩)
def t22_10_01 : PartialAudit := .closed (.cycle 14 12 true (2))
theorem c22_10_01 : canonicalCheck 89 p22_10_01 5 t22_10_01 = true := by decide +kernel
theorem nr22_10_01 : canonicalResiduals p22_10_01 5 t22_10_01 = [] := by decide +kernel
abbrev p22_10_02 := refine p22_10 (4,false) (some ⟨false,false,2⟩)
def t22_10_02 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 17, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c22_10_02 : canonicalCheck 89 p22_10_02 5 t22_10_02 = true := by decide +kernel
theorem nr22_10_02 : canonicalResiduals p22_10_02 5 t22_10_02 = [] := by decide +kernel
abbrev p22_10_03 := refine p22_10 (4,false) (some ⟨false,false,3⟩)
def t22_10_03 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 2, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c22_10_03 : canonicalCheck 89 p22_10_03 5 t22_10_03 = true := by decide +kernel
theorem nr22_10_03 : canonicalResiduals p22_10_03 5 t22_10_03 = [] := by decide +kernel
abbrev p22_10_04 := refine p22_10 (4,false) (some ⟨false,false,4⟩)
def t22_10_04 : PartialAudit := .closed (.cycle 24 1 false (0))
theorem c22_10_04 : canonicalCheck 89 p22_10_04 5 t22_10_04 = true := by decide +kernel
theorem nr22_10_04 : canonicalResiduals p22_10_04 5 t22_10_04 = [] := by decide +kernel
abbrev p22_10_05 := refine p22_10 (4,false) (some ⟨false,false,5⟩)
def t22_10_05 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 0 18 true (-1),
.cycle 13 26 true (1),
.far false 3 ⟨0,[0, 1, 2, 1, 0, 1],[128, 256, 8, 16, 0, 16, 128, 256, 32768, 65552, 262144, 262144, 128, 256, 8, 16, 262144, 16, 262144],[64, 64, 1024, 64, 16, 262144, 65536, 64, 1024, 65552, 65536, 262144, 64, 64, 1024, 64, 16, 262144, 262144],331264⟩,
.cycle 3 15 false (4),
.cycle 24 2 false (0),
.last 20 (5,true),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 8, 4, 128, 256, 8, 16, 4096, 4, 4096],[64, 64, 1024, 64, 16, 4096, 16, 64, 1024, 16, 16, 4096, 4096],5120⟩,
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 16, 8, 128, 256, 8, 16, 4096, 8, 4096],[64, 64, 1024, 64, 16, 4096, 16, 64, 1024, 16, 16, 4096, 4096],5120⟩,
.cycle 16 2 true (3),
.cycle 17 1 true (3),
.cycle 13 16 true (1),
.last 21 (5,true),
.cycle 13 18 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 0, 16, 128, 256, 8, 16, 4096, 16, 4096],[64, 64, 1024, 64, 16, 4096, 16, 64, 1024, 16, 16, 4096, 4096],5120⟩,
.last 25 (5,true),
.last 20 (5,true),
.cycle 13 14 true (1),
.cycle 1 17 true (-1),
.cycle 14 12 true (2),
.cycle 11 18 true (0),
.last 19 (5,true),
.cycle 17 1 true (3)]))
theorem c22_10_05 : canonicalCheck 89 p22_10_05 6 t22_10_05 = true := by decide +kernel
theorem nr22_10_05 : canonicalResiduals p22_10_05 6 t22_10_05 = [] := by decide +kernel
abbrev p22_10_06 := refine p22_10 (4,false) (some ⟨false,true,0⟩)
def t22_10_06 : PartialAudit := .closed (.cycle 0 17 true (-1))
theorem c22_10_06 : canonicalCheck 89 p22_10_06 5 t22_10_06 = true := by decide +kernel
theorem nr22_10_06 : canonicalResiduals p22_10_06 5 t22_10_06 = [] := by decide +kernel
abbrev p22_10_07 := refine p22_10 (4,false) (some ⟨false,true,1⟩)
def t22_10_07 : PartialAudit := .closed (.cycle 14 12 true (2))
theorem c22_10_07 : canonicalCheck 89 p22_10_07 5 t22_10_07 = true := by decide +kernel
theorem nr22_10_07 : canonicalResiduals p22_10_07 5 t22_10_07 = [] := by decide +kernel
abbrev p22_10_08 := refine p22_10 (4,false) (some ⟨false,true,2⟩)
def t22_10_08 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 4, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c22_10_08 : canonicalCheck 89 p22_10_08 5 t22_10_08 = true := by decide +kernel
theorem nr22_10_08 : canonicalResiduals p22_10_08 5 t22_10_08 = [] := by decide +kernel
abbrev p22_10_09 := refine p22_10 (4,false) (some ⟨false,true,3⟩)
def t22_10_09 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 8, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c22_10_09 : canonicalCheck 89 p22_10_09 5 t22_10_09 = true := by decide +kernel
theorem nr22_10_09 : canonicalResiduals p22_10_09 5 t22_10_09 = [] := by decide +kernel
abbrev p22_10_10 := refine p22_10 (4,false) (some ⟨false,true,4⟩)
def t22_10_10 : PartialAudit := .closed (.cycle 16 1 true (4))
theorem c22_10_10 : canonicalCheck 89 p22_10_10 5 t22_10_10 = true := by decide +kernel
theorem nr22_10_10 : canonicalResiduals p22_10_10 5 t22_10_10 = [] := by decide +kernel
abbrev p22_10_11 := refine p22_10 (4,false) (some ⟨false,true,5⟩)
def t22_10_11 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 49, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 34, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.cycle 16 2 true (4),
.last 22 (5,true),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 4, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 8, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.cycle 16 2 true (4),
.cycle 17 1 true (5),
.cycle 13 16 true (1),
.cycle 16 4 true (4),
.cycle 13 18 true (1),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 17, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.last 19 (5,true),
.last 22 (5,true),
.cycle 13 14 true (1),
.cycle 1 17 true (-1),
.cycle 14 12 true (2),
.cycle 15 9 true (3),
.cycle 16 2 true (4),
.cycle 17 1 true (5)]))
theorem c22_10_11 : canonicalCheck 89 p22_10_11 6 t22_10_11 = true := by decide +kernel
theorem nr22_10_11 : canonicalResiduals p22_10_11 6 t22_10_11 = [] := by decide +kernel
abbrev p22_10_12 := refine p22_10 (4,false) (some ⟨true,false,0⟩)
def t22_10_12 : PartialAudit := .closed (.cycle 13 15 true (1))
theorem c22_10_12 : canonicalCheck 89 p22_10_12 5 t22_10_12 = true := by decide +kernel
theorem nr22_10_12 : canonicalResiduals p22_10_12 5 t22_10_12 = [] := by decide +kernel
abbrev p22_10_13 := refine p22_10 (4,false) (some ⟨true,false,1⟩)
def t22_10_13 : PartialAudit := .closed (.cycle 15 8 true (3))
theorem c22_10_13 : canonicalCheck 89 p22_10_13 5 t22_10_13 = true := by decide +kernel
theorem nr22_10_13 : canonicalResiduals p22_10_13 5 t22_10_13 = [] := by decide +kernel
abbrev p22_10_14 := refine p22_10 (4,false) (some ⟨true,false,2⟩)
def t22_10_14 : PartialAudit := .closed (.cycle 13 17 true (1))
theorem c22_10_14 : canonicalCheck 89 p22_10_14 5 t22_10_14 = true := by decide +kernel
theorem nr22_10_14 : canonicalResiduals p22_10_14 5 t22_10_14 = [] := by decide +kernel
abbrev p22_10_15 := refine p22_10 (4,false) (some ⟨true,false,3⟩)
def t22_10_15 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 17, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c22_10_15 : canonicalCheck 89 p22_10_15 5 t22_10_15 = true := by decide +kernel
theorem nr22_10_15 : canonicalResiduals p22_10_15 5 t22_10_15 = [] := by decide +kernel
abbrev p22_10_16 := refine p22_10 (4,false) (some ⟨true,false,4⟩)
def t22_10_16 : PartialAudit := .closed (.cycle 38 1 false (6))
theorem c22_10_16 : canonicalCheck 89 p22_10_16 5 t22_10_16 = true := by decide +kernel
theorem nr22_10_16 : canonicalResiduals p22_10_16 5 t22_10_16 = [] := by decide +kernel
abbrev p22_10_17 := refine p22_10 (4,false) (some ⟨true,false,5⟩)
def t22_10_17 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.last 22 (5,true),
.cycle 13 19 true (1),
.far false 3 ⟨0,[0, 1, 2, 1, 0, 1],[128, 256, 8, 16, 16, 16, 128, 256, 32768, 65552, 262144, 262144, 128, 256, 8, 16, 262144, 16, 262144],[64, 64, 1024, 64, 16, 262144, 65536, 64, 1024, 65552, 65536, 262144, 64, 64, 1024, 64, 16, 262144, 262144],331264⟩,
.cycle 3 15 false (4),
.cycle 24 2 false (0),
.last 20 (5,true),
.cycle 13 19 true (1),
.cycle 13 15 true (1),
.last 20 (5,true),
.cycle 13 17 true (1),
.cycle 15 3 true (3),
.last 18 (5,true),
.cycle 11 14 true (0),
.cycle 14 12 true (2),
.cycle 14 14 true (2),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 16, 16, 128, 256, 8, 16, 4096, 16, 4096],[64, 64, 1024, 64, 16, 4096, 16, 64, 1024, 16, 16, 4096, 4096],5120⟩,
.cycle 38 2 false (6),
.last 20 (5,true),
.cycle 15 5 true (3),
.cycle 13 15 true (1),
.last 20 (5,true),
.cycle 14 18 true (2),
.cycle 15 3 true (3),
.last 18 (5,true)]))
theorem c22_10_17 : canonicalCheck 89 p22_10_17 6 t22_10_17 = true := by decide +kernel
theorem nr22_10_17 : canonicalResiduals p22_10_17 6 t22_10_17 = [] := by decide +kernel
abbrev p22_10_18 := refine p22_10 (4,false) (some ⟨true,true,0⟩)
def t22_10_18 : PartialAudit := .closed (.cycle 13 13 true (1))
theorem c22_10_18 : canonicalCheck 89 p22_10_18 5 t22_10_18 = true := by decide +kernel
theorem nr22_10_18 : canonicalResiduals p22_10_18 5 t22_10_18 = [] := by decide +kernel
abbrev p22_10_19 := refine p22_10 (4,false) (some ⟨true,true,1⟩)
def t22_10_19 : PartialAudit := .closed (.cycle 1 16 true (-1))
theorem c22_10_19 : canonicalCheck 89 p22_10_19 5 t22_10_19 = true := by decide +kernel
theorem nr22_10_19 : canonicalResiduals p22_10_19 5 t22_10_19 = [] := by decide +kernel
abbrev p22_10_20 := refine p22_10 (4,false) (some ⟨true,true,2⟩)
def t22_10_20 : PartialAudit := .closed (.cycle 14 11 true (2))
theorem c22_10_20 : canonicalCheck 89 p22_10_20 5 t22_10_20 = true := by decide +kernel
theorem nr22_10_20 : canonicalResiduals p22_10_20 5 t22_10_20 = [] := by decide +kernel
abbrev p22_10_21 := refine p22_10 (4,false) (some ⟨true,true,3⟩)
def t22_10_21 : PartialAudit := .closed (.cycle 15 8 true (3))
theorem c22_10_21 : canonicalCheck 89 p22_10_21 5 t22_10_21 = true := by decide +kernel
theorem nr22_10_21 : canonicalResiduals p22_10_21 5 t22_10_21 = [] := by decide +kernel
abbrev p22_10_22 := refine p22_10 (4,false) (some ⟨true,true,4⟩)
def t22_10_22 : PartialAudit := .closed (.cycle 16 1 true (4))
theorem c22_10_22 : canonicalCheck 89 p22_10_22 5 t22_10_22 = true := by decide +kernel
theorem nr22_10_22 : canonicalResiduals p22_10_22 5 t22_10_22 = [] := by decide +kernel
abbrev p22_10_23 := refine p22_10 (4,false) (some ⟨true,true,5⟩)
def t22_10_23 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 13 19 true (1),
.cycle 13 15 true (1),
.cycle 16 3 true (4),
.cycle 13 17 true (1),
.cycle 15 3 true (3),
.last 18 (5,true),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.cycle 8 14 true (-1),
.cycle 14 11 true (2),
.cycle 16 2 true (4),
.cycle 17 1 true (5),
.cycle 15 10 true (3),
.cycle 15 6 true (3),
.cycle 15 4 true (3),
.cycle 15 8 true (3),
.cycle 14 4 true (2),
.last 18 (5,true),
.cycle 13 14 true (1),
.cycle 13 13 true (1),
.cycle 2 16 true (-1),
.cycle 14 13 true (2),
.cycle 16 2 true (4),
.cycle 17 1 true (5)]))
theorem c22_10_23 : canonicalCheck 89 p22_10_23 6 t22_10_23 = true := by decide +kernel
theorem nr22_10_23 : canonicalResiduals p22_10_23 6 t22_10_23 = [] := by decide +kernel
def k22_10 : Move → PartialAudit := byPartialMove [t22_10_00,t22_10_01,t22_10_02,t22_10_03,t22_10_04,t22_10_05,t22_10_06,t22_10_07,t22_10_08,t22_10_09,t22_10_10,t22_10_11,t22_10_12,t22_10_13,t22_10_14,t22_10_15,t22_10_16,t22_10_17,t22_10_18,t22_10_19,t22_10_20,t22_10_21,t22_10_22,t22_10_23]
def t22_10 : PartialAudit := .split 16 (4,false) k22_10
theorem q22_10 : zipQueryOK 89 p22_10 16 (4,false) = true := by decide
theorem ck22_10 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p22_10 (4,false) (some m)) (max 5 (m.next.val+1)) (k22_10 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_10_00
  · exact c22_10_06
  · exact c22_10_12
  · exact c22_10_18
  · exact c22_10_01
  · exact c22_10_07
  · exact c22_10_13
  · exact c22_10_19
  · exact c22_10_02
  · exact c22_10_08
  · exact c22_10_14
  · exact c22_10_20
  · exact c22_10_03
  · exact c22_10_09
  · exact c22_10_15
  · exact c22_10_21
  · exact c22_10_04
  · exact c22_10_10
  · exact c22_10_16
  · exact c22_10_22
  · exact c22_10_05
  · exact c22_10_11
  · exact c22_10_17
  · exact c22_10_23
theorem c22_10 : canonicalCheck 89 p22_10 5 t22_10 = true := by
  simp only [t22_10,canonicalCheck,q22_10,Bool.true_and]
  exact allMoves_of _ ck22_10
theorem nr22_10 : canonicalResiduals p22_10 5 t22_10 = [] := by
  unfold t22_10
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_10_00
  · exact nr22_10_06
  · exact nr22_10_12
  · exact nr22_10_18
  · exact nr22_10_01
  · exact nr22_10_07
  · exact nr22_10_13
  · exact nr22_10_19
  · exact nr22_10_02
  · exact nr22_10_08
  · exact nr22_10_14
  · exact nr22_10_20
  · exact nr22_10_03
  · exact nr22_10_09
  · exact nr22_10_15
  · exact nr22_10_21
  · exact nr22_10_04
  · exact nr22_10_10
  · exact nr22_10_16
  · exact nr22_10_22
  · exact nr22_10_05
  · exact nr22_10_11
  · exact nr22_10_17
  · exact nr22_10_23
end BB6.Agent19Raw40.Raw40C1LC1RA
