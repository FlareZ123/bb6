import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p10_11 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,true,5⟩)
abbrev p10_11_00 := refine p10_11 (5,true) (some ⟨false,false,0⟩)
def t10_11_00 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.last 33 (5,false),
.last 32 (5,false),
.cycle 2 17 true (-1),
.cycle 0 30 true (-1),
.last 21 (5,false),
.last 19 (5,false),
.cycle 0 19 true (-1),
.cycle 0 30 true (-1),
.cycle 0 39 true (-1),
.last 36 (5,false),
.cycle 18 1 true (4),
.last 19 (5,false),
.last 35 (5,false),
.cycle 16 3 true (2),
.last 37 (5,false),
.cycle 4 15 true (-1),
.cycle 13 7 true (1),
.last 19 (5,false),
.last 33 (5,false),
.cycle 1 18 true (-1),
.cycle 0 29 true (-1),
.last 26 (5,false),
.cycle 18 1 true (4),
.last 19 (5,false)]))
theorem c10_11_00 : canonicalCheck 89 p10_11_00 6 t10_11_00 = true := by decide +kernel
theorem nr10_11_00 : canonicalResiduals p10_11_00 6 t10_11_00 = [] := by decide +kernel
abbrev p10_11_01 := refine p10_11 (5,true) (some ⟨false,false,1⟩)
def t10_11_01 : PartialAudit := .closed (.split 38 (5,false) (byMove [
.cycle 0 39 true (-1),
.cycle 39 11 true (6),
.cycle 26 23 true (3),
.cycle 3 36 true (-1),
.last 39 (4,false),
.cycle 19 23 true (3),
.cycle 0 39 true (-1),
.cycle 39 11 true (8),
.cycle 7 49 true (-1),
.cycle 55 11 true (6),
.last 39 (4,false),
.cycle 38 1 true (8),
.cycle 18 21 true (2),
.last 41 (4,false),
.cycle 16 23 true (2),
.cycle 26 21 true (3),
.last 39 (4,false),
.cycle 43 11 true (5),
.cycle 20 19 true (3),
.cycle 1 38 true (-1),
.cycle 39 11 true (7),
.cycle 32 8 true (5),
.last 39 (4,false),
.cycle 38 1 true (8)]))
theorem c10_11_01 : canonicalCheck 89 p10_11_01 6 t10_11_01 = true := by decide +kernel
theorem nr10_11_01 : canonicalResiduals p10_11_01 6 t10_11_01 = [] := by decide +kernel
abbrev p10_11_02 := refine p10_11 (5,true) (some ⟨false,false,2⟩)
def t10_11_02 : PartialAudit := .closed (.cycle 8 11 false (2))
theorem c10_11_02 : canonicalCheck 89 p10_11_02 6 t10_11_02 = true := by decide +kernel
theorem nr10_11_02 : canonicalResiduals p10_11_02 6 t10_11_02 = [] := by decide +kernel
abbrev p10_11_03 := refine p10_11 (5,true) (some ⟨false,false,3⟩)
def t10_11_03 : PartialAudit := .closed (.cycle 8 9 false (2))
theorem c10_11_03 : canonicalCheck 89 p10_11_03 6 t10_11_03 = true := by decide +kernel
theorem nr10_11_03 : canonicalResiduals p10_11_03 6 t10_11_03 = [] := by decide +kernel
abbrev p10_11_04 := refine p10_11 (5,true) (some ⟨false,false,4⟩)
def t10_11_04 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 42 (5,false),
.cycle 1 15 false (3),
.cycle 8 11 false (2),
.last 23 (5,false),
.last 18 (5,false),
.last 16 (5,false),
.last 34 (5,false),
.cycle 18 12 true (4),
.last 38 (5,false),
.cycle 8 11 false (2),
.last 18 (5,false),
.last 16 (5,false),
.last 38 (5,false),
.last 22 (5,false),
.last 42 (5,false),
.cycle 8 9 false (2),
.cycle 19 1 false (-1),
.last 16 (5,false),
.last 34 (5,false),
.cycle 1 18 true (-1),
.last 38 (5,false),
.last 32 (5,false),
.last 18 (5,false),
.last 16 (5,false)]))
theorem c10_11_04 : canonicalCheck 89 p10_11_04 6 t10_11_04 = true := by decide +kernel
theorem nr10_11_04 : canonicalResiduals p10_11_04 6 t10_11_04 = [] := by decide +kernel
abbrev p10_11_05 := refine p10_11 (5,true) (some ⟨false,false,5⟩)
def t10_11_05 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 0 43 true (-1),
.cycle 1 15 false (3),
.cycle 8 11 false (2),
.cycle 8 18 false (2),
.last 16 (4,false),
.cycle 18 1 false (-2),
.cycle 0 35 true (-1),
.last 18 (4,false),
.cycle 26 44 true (3),
.cycle 8 11 false (2),
.last 16 (4,false),
.cycle 18 1 true (2),
.cycle 18 21 true (2),
.last 18 (4,false),
.cycle 20 25 true (2),
.cycle 8 9 false (2),
.last 16 (4,false),
.cycle 18 1 false (-2),
.cycle 18 17 true (3),
.last 18 (4,false),
.cycle 38 11 true (7),
.cycle 24 8 true (1),
.last 16 (4,false),
.cycle 20 1 true (0)]))
theorem c10_11_05 : canonicalCheck 89 p10_11_05 6 t10_11_05 = true := by decide +kernel
theorem nr10_11_05 : canonicalResiduals p10_11_05 6 t10_11_05 = [] := by decide +kernel
abbrev p10_11_06 := refine p10_11 (5,true) (some ⟨false,true,0⟩)
def t10_11_06 : PartialAudit := .closed (.split 38 (5,false) (byMove [
.cycle 0 39 true (-1),
.cycle 0 50 true (-1),
.cycle 8 35 true (-1),
.cycle 0 48 true (-1),
.last 39 (4,false),
.cycle 0 42 true (-1),
.cycle 0 39 true (-1),
.cycle 0 50 true (-1),
.cycle 0 61 true (-1),
.cycle 26 20 true (3),
.last 39 (4,false),
.cycle 38 1 true (8),
.cycle 18 21 true (2),
.last 41 (4,false),
.cycle 16 23 true (2),
.cycle 8 33 true (-1),
.last 39 (4,false),
.cycle 0 51 true (-1),
.cycle 20 19 true (3),
.cycle 1 38 true (-1),
.cycle 0 49 true (-1),
.cycle 32 8 true (5),
.last 39 (4,false),
.cycle 38 1 true (8)]))
theorem c10_11_06 : canonicalCheck 89 p10_11_06 6 t10_11_06 = true := by decide +kernel
theorem nr10_11_06 : canonicalResiduals p10_11_06 6 t10_11_06 = [] := by decide +kernel
abbrev p10_11_07 := refine p10_11 (5,true) (some ⟨false,true,1⟩)
def t10_11_07 : PartialAudit := .closed (.split 30 (5,false) (byMove [
.cycle 0 31 true (-1),
.cycle 31 11 true (6),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 98, 4096, 98, 128, 256, 8, 98, 4096, 4096, 4096],[64, 64, 16, 64, 32, 2, 32, 64, 16, 34, 32, 2, 4096],7184⟩,
.cycle 51 11 true (5),
.last 31 (4,false),
.cycle 39 11 true (-1),
.cycle 0 31 true (-1),
.cycle 31 11 true (8),
.cycle 60 11 true (8),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 35, 64, 8, 64],[35, 1, 16, 35, 32, 2, 64],80⟩,
.last 31 (4,false),
.cycle 30 1 true (8),
.cycle 15 17 true (3),
.last 33 (4,false),
.cycle 15 19 true (3),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 35, 64, 35, 64],[35, 1, 16, 35, 32, 2, 64],80⟩,
.last 31 (4,false),
.cycle 50 11 true (6),
.cycle 16 15 true (3),
.cycle 1 30 true (-1),
.cycle 31 11 true (7),
.cycle 26 8 true (6),
.last 31 (4,false),
.cycle 30 1 true (8)]))
theorem c10_11_07 : canonicalCheck 89 p10_11_07 6 t10_11_07 = true := by decide +kernel
theorem nr10_11_07 : canonicalResiduals p10_11_07 6 t10_11_07 = [] := by decide +kernel
abbrev p10_11_08 := refine p10_11 (5,true) (some ⟨false,true,2⟩)
def t10_11_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 0 17 true (-1),
.proven BB6.Agent19Raw40.A1LC1RACompact.M80.table BB6.Agent19Raw40.A1LC1RACompact.M80.never,
.proven BB6.Agent19Raw40.A1LC1RACompact.M81.table BB6.Agent19Raw40.A1LC1RACompact.M81.never,
.last 30 (5,false),
.last 22 (5,false),
.last 17 (5,false),
.cycle 0 17 true (-1),
.proven BB6.Agent19Raw40.A1LC1RACompact.M82.table BB6.Agent19Raw40.A1LC1RACompact.M82.never,
.last 37 (5,false),
.proven BB6.Agent19Raw40.A1LC1RACompact.M83.table BB6.Agent19Raw40.A1LC1RACompact.M83.never,
.cycle 16 1 true (4),
.last 17 (5,false),
.last 31 (5,false),
.cycle 15 3 true (3),
.last 33 (5,false),
.proven BB6.Agent19Raw40.A1LC1RACompact.M84.table BB6.Agent19Raw40.A1LC1RACompact.M84.never,
.cycle 27 1 false (5),
.last 17 (5,false),
.last 29 (5,false),
.cycle 1 16 true (-1),
.proven BB6.Agent19Raw40.A1LC1RACompact.M85.table BB6.Agent19Raw40.A1LC1RACompact.M85.never,
.last 24 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false)]))
theorem c10_11_08 : canonicalCheck 89 p10_11_08 6 t10_11_08 = true := by decide +kernel
theorem nr10_11_08 : canonicalResiduals p10_11_08 6 t10_11_08 = [] := by decide +kernel
abbrev p10_11_09 := refine p10_11 (5,true) (some ⟨false,true,3⟩)
def t10_11_09 : PartialAudit := .closed (.split 34 (5,false) (byMove [
.cycle 0 35 true (-1),
.cycle 24 50 true (3),
.cycle 8 31 true (-1),
.cycle 24 27 true (3),
.last 35 (4,false),
.cycle 37 63 false (7),
.cycle 0 35 true (-1),
.cycle 24 29 true (3),
.cycle 24 38 true (3),
.cycle 24 18 true (3),
.last 35 (4,false),
.cycle 34 1 true (8),
.cycle 16 19 true (2),
.last 37 (4,false),
.cycle 15 21 true (2),
.cycle 8 29 true (-1),
.last 35 (4,false),
.cycle 24 28 true (3),
.cycle 18 17 true (3),
.cycle 1 34 true (-1),
.cycle 24 28 true (3),
.cycle 28 8 true (5),
.last 35 (4,false),
.cycle 34 1 true (8)]))
theorem c10_11_09 : canonicalCheck 89 p10_11_09 6 t10_11_09 = true := by decide +kernel
theorem nr10_11_09 : canonicalResiduals p10_11_09 6 t10_11_09 = [] := by decide +kernel
abbrev p10_11_10 := refine p10_11 (5,true) (some ⟨false,true,4⟩)
def t10_11_10 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 true (-1),
.last 28 (4,false),
.far true 4 ⟨0,[0, 1, 2, 3, 2, 2, 2, 1],[1048576, 64, 2097152, 512, 16777216, 4, 16777216, 16777216, 16777216, 2097152, 16777216, 16384, 20239168, 20239168, 20239168, 32768, 16777216, 16384, 262144, 262144, 262144, 512, 16777216, 16384, 16777216],[256, 16777216, 16777216, 64, 2097152, 16777216, 1048576, 512, 512, 262144, 16777216, 512, 16384, 20239168, 20239168, 4096, 20239168, 20239168, 256, 16777216, 16777216, 64, 2097152, 16777216, 16777216],29588946⟩,
.last 30 (4,false),
.last 17 (4,false),
.last 22 (4,false),
.cycle 0 17 true (-1),
.last 28 (4,false),
.far true 4 ⟨0,[0, 1, 2, 3, 2, 2, 2, 1],[1048576, 64, 2097152, 512, 16777216, 512, 16777216, 16777216, 16777216, 2097152, 16777216, 16777216, 20239168, 20239168, 20239168, 32768, 16777216, 20239168, 262144, 262144, 262144, 512, 16777216, 2097152, 16777216],[256, 16777216, 16777216, 64, 2097152, 16777216, 1048576, 512, 512, 262144, 16777216, 512, 16384, 20239168, 20239168, 4096, 20239168, 20239168, 256, 16777216, 16777216, 64, 2097152, 16777216, 16777216],21200338⟩,
.last 34 (4,false),
.last 17 (4,false),
.cycle 16 1 true (4),
.last 31 (4,false),
.last 19 (4,false),
.last 33 (4,false),
.far true 4 ⟨0,[0, 1, 2, 3, 2, 2, 2, 1],[1048576, 64, 2097152, 512, 16777216, 512, 16777216, 16777216, 16777216, 2097152, 16777216, 2097152, 20239168, 20239168, 20239168, 32768, 16777216, 32768, 262144, 262144, 262144, 512, 16777216, 512, 16777216],[256, 16777216, 16777216, 64, 2097152, 16777216, 1048576, 512, 512, 262144, 16777216, 512, 16384, 20239168, 18907648, 4096, 18907648, 18907648, 256, 16777216, 16777216, 64, 2097152, 16777216, 16777216],21067218⟩,
.last 17 (4,false),
.cycle 27 1 false (5),
.last 29 (4,false),
.cycle 1 16 true (-1),
.last 27 (4,false),
.cycle 15 8 true (3),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c10_11_10 : canonicalCheck 89 p10_11_10 6 t10_11_10 = true := by decide +kernel
theorem nr10_11_10 : canonicalResiduals p10_11_10 6 t10_11_10 = [] := by decide +kernel
abbrev p10_11_11 := refine p10_11 (5,true) (some ⟨false,true,5⟩)
def t10_11_11 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 true (-1),
.cycle 15 12 true (2),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 32, 4096, 32, 128, 256, 8, 32, 4096, 4096, 4096],[64, 64, 16, 64, 32, 32, 32, 64, 16, 32, 32, 32, 4096],7184⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 2, 64],[33, 1, 16, 33, 32, 32, 64],80⟩,
.last 17 (4,false),
.cycle 22 1 false (0),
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
.cycle 27 1 false (5),
.cycle 14 13 true (2),
.cycle 1 16 true (-1),
.cycle 15 11 true (3),
.cycle 16 8 true (3),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c10_11_11 : canonicalCheck 89 p10_11_11 6 t10_11_11 = true := by decide +kernel
theorem nr10_11_11 : canonicalResiduals p10_11_11 6 t10_11_11 = [] := by decide +kernel
abbrev p10_11_12 := refine p10_11 (5,true) (some ⟨true,false,0⟩)
def t10_11_12 : PartialAudit := .closed (.split 20 (5,false) (byMove [
.cycle 0 21 true (-1),
.cycle 26 18 true (2),
.cycle 8 17 true (-1),
.cycle 24 18 true (0),
.last 21 (4,false),
.cycle 23 18 true (0),
.cycle 0 21 true (-1),
.cycle 26 18 true (4),
.cycle 9 25 true (-1),
.cycle 28 18 true (1),
.last 21 (4,false),
.cycle 20 1 true (4),
.cycle 21 18 true (3),
.last 23 (4,false),
.cycle 23 18 true (3),
.cycle 8 15 true (-1),
.last 21 (4,false),
.cycle 9 15 true (-1),
.cycle 21 18 true (4),
.cycle 1 20 true (-1),
.cycle 25 18 true (3),
.cycle 15 8 true (1),
.last 21 (4,false),
.cycle 20 1 true (4)]))
theorem c10_11_12 : canonicalCheck 89 p10_11_12 6 t10_11_12 = true := by decide +kernel
theorem nr10_11_12 : canonicalResiduals p10_11_12 6 t10_11_12 = [] := by decide +kernel
abbrev p10_11_13 := refine p10_11 (5,true) (some ⟨true,false,1⟩)
def t10_11_13 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 0 19 true (-1),
.last 32 (4,false),
.cycle 8 15 true (-1),
.last 30 (4,false),
.last 19 (4,false),
.last 24 (4,false),
.cycle 0 19 true (-1),
.last 32 (4,false),
.cycle 12 21 true (0),
.last 36 (4,false),
.last 19 (4,false),
.cycle 18 1 true (4),
.last 37 (4,false),
.last 21 (4,false),
.last 39 (4,false),
.cycle 8 13 true (-1),
.last 19 (4,false),
.cycle 12 11 true (0),
.last 35 (4,false),
.cycle 1 18 true (-1),
.last 31 (4,false),
.cycle 16 8 true (2),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c10_11_13 : canonicalCheck 89 p10_11_13 6 t10_11_13 = true := by decide +kernel
theorem nr10_11_13 : canonicalResiduals p10_11_13 6 t10_11_13 = [] := by decide +kernel
abbrev p10_11_14 := refine p10_11 (5,true) (some ⟨true,false,2⟩)
def t10_11_14 : PartialAudit := .closed (.split 22 (5,false) (byMove [
.cycle 0 23 true (-1),
.cycle 27 22 true (2),
.cycle 8 19 true (-1),
.cycle 25 22 true (0),
.last 23 (4,false),
.cycle 25 22 true (0),
.cycle 0 23 true (-1),
.cycle 27 22 true (4),
.cycle 7 29 true (-1),
.cycle 30 22 true (1),
.last 23 (4,false),
.cycle 22 1 true (4),
.cycle 23 22 true (3),
.last 25 (4,false),
.cycle 23 22 true (3),
.cycle 8 17 true (-1),
.last 23 (4,false),
.cycle 7 19 true (-1),
.cycle 23 22 true (4),
.cycle 1 22 true (-1),
.cycle 26 22 true (3),
.cycle 16 8 true (1),
.last 23 (4,false),
.cycle 22 1 true (4)]))
theorem c10_11_14 : canonicalCheck 89 p10_11_14 6 t10_11_14 = true := by decide +kernel
theorem nr10_11_14 : canonicalResiduals p10_11_14 6 t10_11_14 = [] := by decide +kernel
abbrev p10_11_15 := refine p10_11 (5,true) (some ⟨true,false,3⟩)
def t10_11_15 : PartialAudit := .closed (.cycle 8 9 false (2))
theorem c10_11_15 : canonicalCheck 89 p10_11_15 6 t10_11_15 = true := by decide +kernel
theorem nr10_11_15 : canonicalResiduals p10_11_15 6 t10_11_15 = [] := by decide +kernel
abbrev p10_11_16 := refine p10_11 (5,true) (some ⟨true,false,4⟩)
def t10_11_16 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 20 (5,false),
.last 24 (5,false),
.cycle 8 11 false (2),
.last 23 (5,false),
.last 18 (5,false),
.last 16 (5,false),
.last 24 (5,false),
.last 20 (5,false),
.last 18 (5,false),
.last 22 (5,false),
.last 20 (5,false),
.cycle 14 2 true (1),
.last 28 (5,false),
.last 24 (5,false),
.last 32 (5,false),
.cycle 8 9 false (2),
.cycle 19 1 false (-1),
.last 16 (5,false),
.last 24 (5,false),
.last 20 (5,false),
.last 18 (5,false),
.last 36 (5,false),
.last 20 (5,false),
.cycle 13 4 true (1)]))
theorem c10_11_16 : canonicalCheck 89 p10_11_16 6 t10_11_16 = true := by decide +kernel
theorem nr10_11_16 : canonicalResiduals p10_11_16 6 t10_11_16 = [] := by decide +kernel
abbrev p10_11_17 := refine p10_11 (5,true) (some ⟨true,false,5⟩)
def t10_11_17 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 0 21 true (-1),
.cycle 29 26 true (2),
.cycle 8 11 false (2),
.cycle 8 18 false (2),
.last 16 (4,false),
.cycle 18 1 false (-2),
.cycle 0 25 true (-1),
.cycle 27 18 true (5),
.far true 4 ⟨0,[0, 1, 2, 3, 2, 2, 2, 1],[1048576, 64, 2097152, 512, 16777216, 512, 16777216, 16777216, 16777216, 2097152, 16777216, 16777216, 20239168, 20239168, 20239168, 32768, 16777216, 20239168, 262144, 262144, 262144, 512, 16777216, 2097152, 16777216],[256, 16777216, 16777216, 64, 2097152, 2048, 1048576, 512, 512, 262144, 16777216, 8388608, 16384, 20239168, 20239168, 4096, 20239168, 131072, 256, 16777216, 16777216, 64, 2097152, 2048, 16777216],21200338⟩,
.cycle 30 22 true (1),
.last 21 (4,false),
.cycle 14 2 true (1),
.cycle 9 33 true (-1),
.last 27 (4,false),
.cycle 7 41 true (-1),
.cycle 8 9 false (2),
.last 16 (4,false),
.cycle 18 1 false (-2),
.cycle 11 25 true (0),
.cycle 1 20 true (-1),
.last 31 (4,false),
.cycle 30 8 true (1),
.last 21 (4,false),
.cycle 20 3 false (0)]))
theorem c10_11_17 : canonicalCheck 89 p10_11_17 6 t10_11_17 = true := by decide +kernel
theorem nr10_11_17 : canonicalResiduals p10_11_17 6 t10_11_17 = [] := by decide +kernel
abbrev p10_11_18 := refine p10_11 (5,true) (some ⟨true,true,0⟩)
def t10_11_18 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 0 19 true (-1),
.cycle 26 14 true (3),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 96, 4096, 96, 128, 256, 8, 96, 4096, 4096, 4096],[64, 64, 16, 64, 32, 64, 32, 64, 16, 96, 32, 64, 4096],7184⟩,
.cycle 26 14 true (-1),
.last 19 (4,false),
.cycle 23 14 true (-1),
.cycle 0 19 true (-1),
.cycle 26 14 true (5),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 4, 64],[33, 1, 16, 33, 32, 1, 64],80⟩,
.cycle 32 14 true (1),
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 21 14 true (4),
.last 21 (4,false),
.cycle 23 14 true (4),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 33, 64],[33, 1, 16, 33, 32, 1, 64],80⟩,
.last 19 (4,false),
.cycle 35 1 false (5),
.cycle 19 14 true (4),
.cycle 1 18 true (-1),
.cycle 25 14 true (4),
.cycle 15 8 true (2),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c10_11_18 : canonicalCheck 89 p10_11_18 6 t10_11_18 = true := by decide +kernel
theorem nr10_11_18 : canonicalResiduals p10_11_18 6 t10_11_18 = [] := by decide +kernel
abbrev p10_11_19 := refine p10_11 (5,true) (some ⟨true,true,1⟩)
def t10_11_19 : PartialAudit := .closed (.split 30 (5,false) (byMove [
.cycle 0 31 true (-1),
.cycle 1 41 true (-1),
.cycle 8 27 true (-1),
.cycle 1 39 true (-1),
.last 31 (4,false),
.cycle 1 33 true (-1),
.cycle 0 31 true (-1),
.cycle 1 41 true (-1),
.cycle 1 48 true (-1),
.cycle 22 16 true (3),
.last 31 (4,false),
.cycle 30 1 true (8),
.cycle 15 17 true (3),
.last 33 (4,false),
.cycle 15 19 true (3),
.cycle 8 25 true (-1),
.last 31 (4,false),
.cycle 1 38 true (-1),
.cycle 16 15 true (3),
.cycle 1 30 true (-1),
.cycle 1 40 true (-1),
.cycle 26 8 true (6),
.last 31 (4,false),
.cycle 30 1 true (8)]))
theorem c10_11_19 : canonicalCheck 89 p10_11_19 6 t10_11_19 = true := by decide +kernel
theorem nr10_11_19 : canonicalResiduals p10_11_19 6 t10_11_19 = [] := by decide +kernel
abbrev p10_11_20 := refine p10_11 (5,true) (some ⟨true,true,2⟩)
def t10_11_20 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.last 29 (5,false),
.cycle 1 16 true (-1),
.cycle 17 10 true (1),
.last 24 (5,false),
.last 19 (5,false),
.last 17 (5,false),
.cycle 0 17 true (-1),
.cycle 18 10 true (4),
.last 31 (5,false),
.cycle 8 12 true (-1),
.cycle 16 1 true (4),
.last 17 (5,false),
.last 31 (5,false),
.cycle 15 3 true (3),
.last 33 (5,false),
.cycle 17 10 true (1),
.cycle 13 5 true (1),
.last 17 (5,false),
.last 29 (5,false),
.cycle 1 16 true (-1),
.cycle 17 10 true (3),
.last 24 (5,false),
.cycle 16 1 true (4),
.last 17 (5,false)]))
theorem c10_11_20 : canonicalCheck 89 p10_11_20 6 t10_11_20 = true := by decide +kernel
theorem nr10_11_20 : canonicalResiduals p10_11_20 6 t10_11_20 = [] := by decide +kernel
abbrev p10_11_21 := refine p10_11 (5,true) (some ⟨true,true,3⟩)
def t10_11_21 : PartialAudit := .closed (.split 24 (5,false) (byMove [
.cycle 0 25 true (-1),
.cycle 18 19 true (1),
.cycle 8 21 true (-1),
.cycle 18 17 true (0),
.last 25 (4,false),
.cycle 18 33 false (4),
.cycle 0 25 true (-1),
.cycle 18 19 true (1),
.cycle 5 33 true (-1),
.cycle 18 29 true (0),
.last 25 (4,false),
.cycle 24 1 true (4),
.cycle 18 30 true (1),
.last 27 (4,false),
.cycle 18 32 true (1),
.cycle 8 19 true (-1),
.last 25 (4,false),
.cycle 5 23 true (-1),
.cycle 18 28 true (1),
.cycle 1 24 true (-1),
.cycle 18 18 true (1),
.cycle 18 8 true (1),
.last 25 (4,false),
.cycle 24 1 true (4)]))
theorem c10_11_21 : canonicalCheck 89 p10_11_21 6 t10_11_21 = true := by decide +kernel
theorem nr10_11_21 : canonicalResiduals p10_11_21 6 t10_11_21 = [] := by decide +kernel
abbrev p10_11_22 := refine p10_11 (5,true) (some ⟨true,true,4⟩)
def t10_11_22 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.last 29 (4,false),
.cycle 1 16 true (-1),
.last 27 (4,false),
.last 34 (4,false),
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
theorem c10_11_22 : canonicalCheck 89 p10_11_22 6 t10_11_22 = true := by decide +kernel
theorem nr10_11_22 : canonicalResiduals p10_11_22 6 t10_11_22 = [] := by decide +kernel
abbrev p10_11_23 := refine p10_11 (5,true) (some ⟨true,true,5⟩)
def t10_11_23 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 21 true (-1),
.cycle 14 14 true (2),
.last 18 (4,false),
.cycle 32 22 true (1),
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
.cycle 8 29 true (-1),
.cycle 15 3 true (3),
.cycle 14 3 true (2),
.cycle 14 13 true (2),
.cycle 14 12 true (2),
.cycle 14 11 true (2),
.cycle 11 8 true (0),
.last 17 (4,false),
.cycle 16 1 true (4)]))
theorem c10_11_23 : canonicalCheck 89 p10_11_23 6 t10_11_23 = true := by decide +kernel
theorem nr10_11_23 : canonicalResiduals p10_11_23 6 t10_11_23 = [] := by decide +kernel
def k10_11 : Move → PartialAudit := byPartialMove [t10_11_00,t10_11_01,t10_11_02,t10_11_03,t10_11_04,t10_11_05,t10_11_06,t10_11_07,t10_11_08,t10_11_09,t10_11_10,t10_11_11,t10_11_12,t10_11_13,t10_11_14,t10_11_15,t10_11_16,t10_11_17,t10_11_18,t10_11_19,t10_11_20,t10_11_21,t10_11_22,t10_11_23]
def t10_11 : PartialAudit := .split 14 (5,true) k10_11
theorem q10_11 : zipQueryOK 89 p10_11 14 (5,true) = true := by decide
theorem ck10_11 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p10_11 (5,true) (some m)) (max 6 (m.next.val+1)) (k10_11 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_11_00
  · exact c10_11_06
  · exact c10_11_12
  · exact c10_11_18
  · exact c10_11_01
  · exact c10_11_07
  · exact c10_11_13
  · exact c10_11_19
  · exact c10_11_02
  · exact c10_11_08
  · exact c10_11_14
  · exact c10_11_20
  · exact c10_11_03
  · exact c10_11_09
  · exact c10_11_15
  · exact c10_11_21
  · exact c10_11_04
  · exact c10_11_10
  · exact c10_11_16
  · exact c10_11_22
  · exact c10_11_05
  · exact c10_11_11
  · exact c10_11_17
  · exact c10_11_23
theorem c10_11 : canonicalCheck 89 p10_11 6 t10_11 = true := by
  simp only [t10_11,canonicalCheck,q10_11,Bool.true_and]
  exact allMoves_of _ ck10_11
theorem nr10_11 : canonicalResiduals p10_11 6 t10_11 = [] := by
  unfold t10_11
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_11_00
  · exact nr10_11_06
  · exact nr10_11_12
  · exact nr10_11_18
  · exact nr10_11_01
  · exact nr10_11_07
  · exact nr10_11_13
  · exact nr10_11_19
  · exact nr10_11_02
  · exact nr10_11_08
  · exact nr10_11_14
  · exact nr10_11_20
  · exact nr10_11_03
  · exact nr10_11_09
  · exact nr10_11_15
  · exact nr10_11_21
  · exact nr10_11_04
  · exact nr10_11_10
  · exact nr10_11_16
  · exact nr10_11_22
  · exact nr10_11_05
  · exact nr10_11_11
  · exact nr10_11_17
  · exact nr10_11_23
abbrev p10_12 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,false,0⟩)
def t10_12 : PartialAudit := .closed (.cycle 9 26 true (-1))
theorem c10_12 : canonicalCheck 89 p10_12 5 t10_12 = true := by decide +kernel
theorem nr10_12 : canonicalResiduals p10_12 5 t10_12 = [] := by decide +kernel
end BB6.Agent19Raw40.Raw40C1LC1RA
