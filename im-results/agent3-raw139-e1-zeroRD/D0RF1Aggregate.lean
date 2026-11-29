import Raw139E1ZeroRDD0Split
import D0RF1OrdinaryShard0
import D0RF1OrdinaryShard1
import D0RF1OrdinaryShard2
import D0RF1OrdinaryShard3
import D0RF1OrdinaryShard4
import D0RF1OrdinaryShard5
import D0RF1OrdinaryShard6
import D0RF1OrdinaryShard7
import D0RF1OrdinaryShard8
import D0RF1OrdinaryShard9
import D0RF1OrdinaryShard10
import D0RF1OrdinaryShard11
import D0RF1OrdinaryShard12
import D0RF1OrdinaryShard13
import D0RF1OrdinaryShard14
import D0RF1OrdinaryShard15

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3D0RF1Aggregate
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent3PackedAudit BB6.Agent3PackedCycle

-- Exact replay plan: 1151 ordinary regions, 50 expanded split nodes.
-- Parent table: [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 24]; weighted bound: 8543.

def pS2 : PartialMachine := fromCodes [7, 2, 11, 24, 14, 24, 23, 16, 24, 13, 24, 0]
def slotS2 : Slot := (1, true)
def childS2 (i : Fin 24) : PartialMachine := fromCodes [7, 2, 11, i.val, 14, 24, 23, 16, 24, 13, 24, 0]

theorem haltS2 : Cover (WeightedBound 8543) (refine pS2 slotS2 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS2 9 slotS2 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS2 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS2 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS2 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS2 slotS2 9 8543 hw)

theorem kidsS2 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS2 slotS2 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS2 slotS2 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR12 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR12
  · have he : refine pS2 slotS2 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR13 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR13
  · have he : refine pS2 slotS2 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR14 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR14
  · have he : refine pS2 slotS2 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR15 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR15
  · have he : refine pS2 slotS2 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR16 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR16
  · have he : refine pS2 slotS2 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR17 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR17
  · have he : refine pS2 slotS2 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR18 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR18
  · have he : refine pS2 slotS2 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR19 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR19
  · have he : refine pS2 slotS2 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR20 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR20
  · have he : refine pS2 slotS2 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR21 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR21
  · have he : refine pS2 slotS2 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR22 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR22
  · have he : refine pS2 slotS2 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR23 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR23
  · have he : refine pS2 slotS2 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR24 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR24
  · have he : refine pS2 slotS2 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR25 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR25
  · have he : refine pS2 slotS2 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR26 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR26
  · have he : refine pS2 slotS2 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR27 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR27
  · have he : refine pS2 slotS2 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR28 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR28
  · have he : refine pS2 slotS2 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR29 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR29
  · have he : refine pS2 slotS2 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR30 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR30
  · have he : refine pS2 slotS2 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR31 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR31
  · have he : refine pS2 slotS2 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR32 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR32
  · have he : refine pS2 slotS2 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR33 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR33
  · have he : refine pS2 slotS2 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR34 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR34
  · have he : refine pS2 slotS2 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR35 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR35

theorem coverS2 : Cover (WeightedBound 8543) pS2 := by
  apply Cover.branch pS2 slotS2 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS2
  | some mv => exact kidsS2 mv

def pS5 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 5, 23, 16, 24, 13, 24, 8]
def slotS5 : Slot := (4, false)
def childS5 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 5, 23, 16, i.val, 13, 24, 8]

theorem haltS5 : Cover (WeightedBound 8543) (refine pS5 slotS5 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS5 11 slotS5 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS5 11 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS5 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS5 11 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS5 slotS5 11 8543 hw)

theorem kidsS5 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS5 slotS5 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS5 slotS5 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR78 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR78
  · have he : refine pS5 slotS5 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR79 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR79
  · have he : refine pS5 slotS5 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR80 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR80
  · have he : refine pS5 slotS5 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR81 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR81
  · have he : refine pS5 slotS5 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR82 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR82
  · have he : refine pS5 slotS5 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR83 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR83
  · have he : refine pS5 slotS5 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR84 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR84
  · have he : refine pS5 slotS5 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR85 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR85
  · have he : refine pS5 slotS5 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR86 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR86
  · have he : refine pS5 slotS5 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR87 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR87
  · have he : refine pS5 slotS5 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR88 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR88
  · have he : refine pS5 slotS5 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR89 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR89
  · have he : refine pS5 slotS5 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR90 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR90
  · have he : refine pS5 slotS5 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR91 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR91
  · have he : refine pS5 slotS5 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR92 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR92
  · have he : refine pS5 slotS5 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR93 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR93
  · have he : refine pS5 slotS5 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR94 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR94
  · have he : refine pS5 slotS5 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR95 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR95
  · have he : refine pS5 slotS5 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR96 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR96
  · have he : refine pS5 slotS5 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR97 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR97
  · have he : refine pS5 slotS5 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR98 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR98
  · have he : refine pS5 slotS5 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR99 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR99
  · have he : refine pS5 slotS5 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR100 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR100
  · have he : refine pS5 slotS5 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR101 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR101

theorem coverS5 : Cover (WeightedBound 8543) pS5 := by
  apply Cover.branch pS5 slotS5 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS5
  | some mv => exact kidsS5 mv

def pS6 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 2, 23, 16, 24, 13, 24, 8]
def slotS6 : Slot := (1, true)
def childS6 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 2, 23, 16, 24, 13, 24, 8]

theorem haltS6 : Cover (WeightedBound 8543) (refine pS6 slotS6 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS6 9 slotS6 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS6 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS6 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS6 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS6 slotS6 9 8543 hw)

theorem kidsS6 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS6 slotS6 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS6 slotS6 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR106 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR106
  · have he : refine pS6 slotS6 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR107 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR107
  · have he : refine pS6 slotS6 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR108 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR108
  · have he : refine pS6 slotS6 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR109 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR109
  · have he : refine pS6 slotS6 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR110 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR110
  · have he : refine pS6 slotS6 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR111 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR111
  · have he : refine pS6 slotS6 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR112 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR112
  · have he : refine pS6 slotS6 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR113 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR113
  · have he : refine pS6 slotS6 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR114 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR114
  · have he : refine pS6 slotS6 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR115 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR115
  · have he : refine pS6 slotS6 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR116 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR116
  · have he : refine pS6 slotS6 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR117 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR117
  · have he : refine pS6 slotS6 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR118 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR118
  · have he : refine pS6 slotS6 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR119 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR119
  · have he : refine pS6 slotS6 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR120 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR120
  · have he : refine pS6 slotS6 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR121 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR121
  · have he : refine pS6 slotS6 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR122 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR122
  · have he : refine pS6 slotS6 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR123 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR123
  · have he : refine pS6 slotS6 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR124 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR124
  · have he : refine pS6 slotS6 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR125 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR125
  · have he : refine pS6 slotS6 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR126 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR126
  · have he : refine pS6 slotS6 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR127 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR127
  · have he : refine pS6 slotS6 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR128 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR128
  · have he : refine pS6 slotS6 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR129 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR129

theorem coverS6 : Cover (WeightedBound 8543) pS6 := by
  apply Cover.branch pS6 slotS6 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS6
  | some mv => exact kidsS6 mv

def pS8 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 2, 13, 24, 12]
def slotS8 : Slot := (1, true)
def childS8 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 2, 13, 24, 12]

theorem haltS8 : Cover (WeightedBound 8543) (refine pS8 slotS8 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS8 10 slotS8 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS8 10 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS8 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS8 10 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS8 slotS8 10 8543 hw)

theorem kidsS8 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS8 slotS8 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS8 slotS8 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR153 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR153
  · have he : refine pS8 slotS8 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR154 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR154
  · have he : refine pS8 slotS8 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR155 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR155
  · have he : refine pS8 slotS8 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR156 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR156
  · have he : refine pS8 slotS8 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR157 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR157
  · have he : refine pS8 slotS8 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR158 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR158
  · have he : refine pS8 slotS8 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR159 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR159
  · have he : refine pS8 slotS8 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR160 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR160
  · have he : refine pS8 slotS8 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR161 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR161
  · have he : refine pS8 slotS8 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR162 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR162
  · have he : refine pS8 slotS8 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR163 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR163
  · have he : refine pS8 slotS8 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR164 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR164
  · have he : refine pS8 slotS8 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR165 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR165
  · have he : refine pS8 slotS8 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR166 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR166
  · have he : refine pS8 slotS8 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR167 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR167
  · have he : refine pS8 slotS8 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR168 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR168
  · have he : refine pS8 slotS8 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR169 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR169
  · have he : refine pS8 slotS8 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR170 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR170
  · have he : refine pS8 slotS8 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR171 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR171
  · have he : refine pS8 slotS8 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR172 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR172
  · have he : refine pS8 slotS8 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR173 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR173
  · have he : refine pS8 slotS8 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR174 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR174
  · have he : refine pS8 slotS8 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR175 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR175
  · have he : refine pS8 slotS8 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR176 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR176

theorem coverS8 : Cover (WeightedBound 8543) pS8 := by
  apply Cover.branch pS8 slotS8 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS8
  | some mv => exact kidsS8 mv

def pS9 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 6, 13, 24, 12]
def slotS9 : Slot := (2, true)
def childS9 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, i.val, 23, 16, 6, 13, 24, 12]

theorem haltS9 : Cover (WeightedBound 8543) (refine pS9 slotS9 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS9 10 slotS9 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS9 10 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS9 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS9 10 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS9 slotS9 10 8543 hw)

theorem kidsS9 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS9 slotS9 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS9 slotS9 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR177 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR177
  · have he : refine pS9 slotS9 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR178 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR178
  · have he : refine pS9 slotS9 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR179 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR179
  · have he : refine pS9 slotS9 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR180 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR180
  · have he : refine pS9 slotS9 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR181 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR181
  · have he : refine pS9 slotS9 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR182 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR182
  · have he : refine pS9 slotS9 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR183 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR183
  · have he : refine pS9 slotS9 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR184 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR184
  · have he : refine pS9 slotS9 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR185 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR185
  · have he : refine pS9 slotS9 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR186 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR186
  · have he : refine pS9 slotS9 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR187 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR187
  · have he : refine pS9 slotS9 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR188 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR188
  · have he : refine pS9 slotS9 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR189 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR189
  · have he : refine pS9 slotS9 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR190 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR190
  · have he : refine pS9 slotS9 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR191 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR191
  · have he : refine pS9 slotS9 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR192 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR192
  · have he : refine pS9 slotS9 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR193 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR193
  · have he : refine pS9 slotS9 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR194 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR194
  · have he : refine pS9 slotS9 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR195 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR195
  · have he : refine pS9 slotS9 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR196 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR196
  · have he : refine pS9 slotS9 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR197 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR197
  · have he : refine pS9 slotS9 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR198 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR198
  · have he : refine pS9 slotS9 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR199 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR199
  · have he : refine pS9 slotS9 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR200 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR200

theorem coverS9 : Cover (WeightedBound 8543) pS9 := by
  apply Cover.branch pS9 slotS9 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS9
  | some mv => exact kidsS9 mv

def pS13 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 0, 13, 24, 5]
def slotS13 : Slot := (0, true)
def childS13 (i : Fin 24) : PartialMachine := fromCodes [7, i.val, 11, 24, 14, 24, 23, 16, 0, 13, 24, 5]

theorem haltS13 : Cover (WeightedBound 8543) (refine pS13 slotS13 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS13 11 slotS13 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS13 11 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS13 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS13 11 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS13 slotS13 11 8543 hw)

theorem kidsS13 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS13 slotS13 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS13 slotS13 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR260 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR260
  · have he : refine pS13 slotS13 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR261 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR261
  · have he : refine pS13 slotS13 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR262 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR262
  · have he : refine pS13 slotS13 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR263 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR263
  · have he : refine pS13 slotS13 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR264 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR264
  · have he : refine pS13 slotS13 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR265 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR265
  · have he : refine pS13 slotS13 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR266 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR266
  · have he : refine pS13 slotS13 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR267 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR267
  · have he : refine pS13 slotS13 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR268 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR268
  · have he : refine pS13 slotS13 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR269 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR269
  · have he : refine pS13 slotS13 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR270 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR270
  · have he : refine pS13 slotS13 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR271 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR271
  · have he : refine pS13 slotS13 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR272 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR272
  · have he : refine pS13 slotS13 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR273 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR273
  · have he : refine pS13 slotS13 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR274 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR274
  · have he : refine pS13 slotS13 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR275 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR275
  · have he : refine pS13 slotS13 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR276 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR276
  · have he : refine pS13 slotS13 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR277 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR277
  · have he : refine pS13 slotS13 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR278 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR278
  · have he : refine pS13 slotS13 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR279 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR279
  · have he : refine pS13 slotS13 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR280 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR280
  · have he : refine pS13 slotS13 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR281 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR281
  · have he : refine pS13 slotS13 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR282 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR282
  · have he : refine pS13 slotS13 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR283 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR283

theorem coverS13 : Cover (WeightedBound 8543) pS13 := by
  apply Cover.branch pS13 slotS13 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS13
  | some mv => exact kidsS13 mv

def pS14 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 20, 13, 24, 5]
def slotS14 : Slot := (5, false)
def childS14 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 20, 13, i.val, 5]

theorem haltS14 : Cover (WeightedBound 8543) (refine pS14 slotS14 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS14 16 slotS14 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS14 16 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS14 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS14 16 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS14 slotS14 16 8543 hw)

theorem kidsS14 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS14 slotS14 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS14 slotS14 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR288 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR288
  · have he : refine pS14 slotS14 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR289 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR289
  · have he : refine pS14 slotS14 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR290 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR290
  · have he : refine pS14 slotS14 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR291 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR291
  · have he : refine pS14 slotS14 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR292 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR292
  · have he : refine pS14 slotS14 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR293 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR293
  · have he : refine pS14 slotS14 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR294 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR294
  · have he : refine pS14 slotS14 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR295 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR295
  · have he : refine pS14 slotS14 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR296 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR296
  · have he : refine pS14 slotS14 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR297 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR297
  · have he : refine pS14 slotS14 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR298 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR298
  · have he : refine pS14 slotS14 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR299 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR299
  · have he : refine pS14 slotS14 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR300 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR300
  · have he : refine pS14 slotS14 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR301 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR301
  · have he : refine pS14 slotS14 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR302 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR302
  · have he : refine pS14 slotS14 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR303 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR303
  · have he : refine pS14 slotS14 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR304 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR304
  · have he : refine pS14 slotS14 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR305 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR305
  · have he : refine pS14 slotS14 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR306 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR306
  · have he : refine pS14 slotS14 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR307 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR307
  · have he : refine pS14 slotS14 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR308 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR308
  · have he : refine pS14 slotS14 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR309 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR309
  · have he : refine pS14 slotS14 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR310 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR310
  · have he : refine pS14 slotS14 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR311 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR311

theorem coverS14 : Cover (WeightedBound 8543) pS14 := by
  apply Cover.branch pS14 slotS14 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS14
  | some mv => exact kidsS14 mv

def pS15 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 2, 13, 24, 5]
def slotS15 : Slot := (0, true)
def childS15 (i : Fin 24) : PartialMachine := fromCodes [7, i.val, 11, 24, 14, 24, 23, 16, 2, 13, 24, 5]

theorem haltS15 : Cover (WeightedBound 8543) (refine pS15 slotS15 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS15 11 slotS15 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS15 11 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS15 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS15 11 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS15 slotS15 11 8543 hw)

theorem kidsS15 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS15 slotS15 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS15 slotS15 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR318 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR318
  · have he : refine pS15 slotS15 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR319 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR319
  · have he : refine pS15 slotS15 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR320 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR320
  · have he : refine pS15 slotS15 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR321 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR321
  · have he : refine pS15 slotS15 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR322 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR322
  · have he : refine pS15 slotS15 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR323 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR323
  · have he : refine pS15 slotS15 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR324 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR324
  · have he : refine pS15 slotS15 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR325 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR325
  · have he : refine pS15 slotS15 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR326 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR326
  · have he : refine pS15 slotS15 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR327 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR327
  · have he : refine pS15 slotS15 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR328 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR328
  · have he : refine pS15 slotS15 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR329 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR329
  · have he : refine pS15 slotS15 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR330 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR330
  · have he : refine pS15 slotS15 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR331 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR331
  · have he : refine pS15 slotS15 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR332 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR332
  · have he : refine pS15 slotS15 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR333 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR333
  · have he : refine pS15 slotS15 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR334 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR334
  · have he : refine pS15 slotS15 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR335 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR335
  · have he : refine pS15 slotS15 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR336 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR336
  · have he : refine pS15 slotS15 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR337 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR337
  · have he : refine pS15 slotS15 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR338 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR338
  · have he : refine pS15 slotS15 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR339 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR339
  · have he : refine pS15 slotS15 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR340 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR340
  · have he : refine pS15 slotS15 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR341 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR341

theorem coverS15 : Cover (WeightedBound 8543) pS15 := by
  apply Cover.branch pS15 slotS15 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS15
  | some mv => exact kidsS15 mv

def pS16 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 6, 13, 24, 5]
def slotS16 : Slot := (1, true)
def childS16 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 6, 13, 24, 5]

theorem haltS16 : Cover (WeightedBound 8543) (refine pS16 slotS16 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS16 11 slotS16 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS16 11 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS16 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS16 11 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS16 slotS16 11 8543 hw)

theorem kidsS16 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS16 slotS16 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS16 slotS16 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR342 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR342
  · have he : refine pS16 slotS16 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR343 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR343
  · have he : refine pS16 slotS16 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR344 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR344
  · have he : refine pS16 slotS16 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR345 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR345
  · have he : refine pS16 slotS16 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR346 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR346
  · have he : refine pS16 slotS16 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR347 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR347
  · have he : refine pS16 slotS16 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR348 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR348
  · have he : refine pS16 slotS16 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR349 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR349
  · have he : refine pS16 slotS16 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR350 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR350
  · have he : refine pS16 slotS16 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR351 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR351
  · have he : refine pS16 slotS16 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR352 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR352
  · have he : refine pS16 slotS16 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR353 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR353
  · have he : refine pS16 slotS16 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR354 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR354
  · have he : refine pS16 slotS16 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR355 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR355
  · have he : refine pS16 slotS16 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR356 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR356
  · have he : refine pS16 slotS16 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR357 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR357
  · have he : refine pS16 slotS16 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR358 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR358
  · have he : refine pS16 slotS16 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR359 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR359
  · have he : refine pS16 slotS16 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR360 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR360
  · have he : refine pS16 slotS16 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR361 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR361
  · have he : refine pS16 slotS16 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR362 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR362
  · have he : refine pS16 slotS16 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR363 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR363
  · have he : refine pS16 slotS16 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR364 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR364
  · have he : refine pS16 slotS16 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR365 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR365

theorem coverS16 : Cover (WeightedBound 8543) pS16 := by
  apply Cover.branch pS16 slotS16 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS16
  | some mv => exact kidsS16 mv

def pS17 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 10, 13, 24, 5]
def slotS17 : Slot := (2, true)
def childS17 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, i.val, 23, 16, 10, 13, 24, 5]

theorem haltS17 : Cover (WeightedBound 8543) (refine pS17 slotS17 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS17 11 slotS17 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS17 11 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS17 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS17 11 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS17 slotS17 11 8543 hw)

theorem kidsS17 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS17 slotS17 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS17 slotS17 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR366 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR366
  · have he : refine pS17 slotS17 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR367 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR367
  · have he : refine pS17 slotS17 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR368 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR368
  · have he : refine pS17 slotS17 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR369 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR369
  · have he : refine pS17 slotS17 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR370 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR370
  · have he : refine pS17 slotS17 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR371 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR371
  · have he : refine pS17 slotS17 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR372 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR372
  · have he : refine pS17 slotS17 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR373 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR373
  · have he : refine pS17 slotS17 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR374 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR374
  · have he : refine pS17 slotS17 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR375 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR375
  · have he : refine pS17 slotS17 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR376 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR376
  · have he : refine pS17 slotS17 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR377 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR377
  · have he : refine pS17 slotS17 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR378 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR378
  · have he : refine pS17 slotS17 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR379 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR379
  · have he : refine pS17 slotS17 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR380 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR380
  · have he : refine pS17 slotS17 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR381 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR381
  · have he : refine pS17 slotS17 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR382 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR382
  · have he : refine pS17 slotS17 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR383 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR383
  · have he : refine pS17 slotS17 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR384 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR384
  · have he : refine pS17 slotS17 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR385 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR385
  · have he : refine pS17 slotS17 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR386 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR386
  · have he : refine pS17 slotS17 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR387 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR387
  · have he : refine pS17 slotS17 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR388 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR388
  · have he : refine pS17 slotS17 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR389 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR389

theorem coverS17 : Cover (WeightedBound 8543) pS17 := by
  apply Cover.branch pS17 slotS17 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS17
  | some mv => exact kidsS17 mv

def pS18 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 14, 13, 24, 5]
def slotS18 : Slot := (2, true)
def childS18 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, i.val, 23, 16, 14, 13, 24, 5]

theorem haltS18 : Cover (WeightedBound 8543) (refine pS18 slotS18 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS18 16 slotS18 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS18 16 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS18 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS18 16 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS18 slotS18 16 8543 hw)

theorem kidsS18 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS18 slotS18 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS18 slotS18 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR390 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR390
  · have he : refine pS18 slotS18 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR391 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR391
  · have he : refine pS18 slotS18 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR392 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR392
  · have he : refine pS18 slotS18 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR393 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR393
  · have he : refine pS18 slotS18 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR394 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR394
  · have he : refine pS18 slotS18 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR395 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR395
  · have he : refine pS18 slotS18 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR396 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR396
  · have he : refine pS18 slotS18 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR397 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR397
  · have he : refine pS18 slotS18 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR398 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR398
  · have he : refine pS18 slotS18 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR399 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR399
  · have he : refine pS18 slotS18 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR400 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR400
  · have he : refine pS18 slotS18 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR401 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR401
  · have he : refine pS18 slotS18 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR402 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR402
  · have he : refine pS18 slotS18 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR403 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR403
  · have he : refine pS18 slotS18 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR404 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR404
  · have he : refine pS18 slotS18 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR405 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR405
  · have he : refine pS18 slotS18 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR406 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR406
  · have he : refine pS18 slotS18 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR407 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR407
  · have he : refine pS18 slotS18 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR408 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR408
  · have he : refine pS18 slotS18 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR409 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR409
  · have he : refine pS18 slotS18 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR410 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR410
  · have he : refine pS18 slotS18 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR411 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR411
  · have he : refine pS18 slotS18 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR412 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR412
  · have he : refine pS18 slotS18 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR413 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR413

theorem coverS18 : Cover (WeightedBound 8543) pS18 := by
  apply Cover.branch pS18 slotS18 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS18
  | some mv => exact kidsS18 mv

def pS20 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 2, 13]
def slotS20 : Slot := (0, true)
def childS20 (i : Fin 24) : PartialMachine := fromCodes [7, i.val, 11, 24, 14, 24, 23, 16, 24, 13, 2, 13]

theorem haltS20 : Cover (WeightedBound 8543) (refine pS20 slotS20 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS20 9 slotS20 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS20 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS20 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS20 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS20 slotS20 9 8543 hw)

theorem kidsS20 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS20 slotS20 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS20 slotS20 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR435 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR435
  · have he : refine pS20 slotS20 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR436 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR436
  · have he : refine pS20 slotS20 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR437 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR437
  · have he : refine pS20 slotS20 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR438 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR438
  · have he : refine pS20 slotS20 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR439 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR439
  · have he : refine pS20 slotS20 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR440 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR440
  · have he : refine pS20 slotS20 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR441 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR441
  · have he : refine pS20 slotS20 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR442 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR442
  · have he : refine pS20 slotS20 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR443 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR443
  · have he : refine pS20 slotS20 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR444 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR444
  · have he : refine pS20 slotS20 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR445 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR445
  · have he : refine pS20 slotS20 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR446 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR446
  · have he : refine pS20 slotS20 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR447 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR447
  · have he : refine pS20 slotS20 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR448 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR448
  · have he : refine pS20 slotS20 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR449 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR449
  · have he : refine pS20 slotS20 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR450 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR450
  · have he : refine pS20 slotS20 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR451 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR451
  · have he : refine pS20 slotS20 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR452 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR452
  · have he : refine pS20 slotS20 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR453 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR453
  · have he : refine pS20 slotS20 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR454 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR454
  · have he : refine pS20 slotS20 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR455 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR455
  · have he : refine pS20 slotS20 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR456 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR456
  · have he : refine pS20 slotS20 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR457 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR457
  · have he : refine pS20 slotS20 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR458 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR458

theorem coverS20 : Cover (WeightedBound 8543) pS20 := by
  apply Cover.branch pS20 slotS20 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS20
  | some mv => exact kidsS20 mv

def pS21 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 6, 13]
def slotS21 : Slot := (1, true)
def childS21 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 24, 13, 6, 13]

theorem haltS21 : Cover (WeightedBound 8543) (refine pS21 slotS21 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS21 9 slotS21 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS21 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS21 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS21 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS21 slotS21 9 8543 hw)

theorem kidsS21 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS21 slotS21 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS21 slotS21 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR459 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR459
  · have he : refine pS21 slotS21 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR460 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR460
  · have he : refine pS21 slotS21 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR461 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR461
  · have he : refine pS21 slotS21 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR462 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR462
  · have he : refine pS21 slotS21 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR463 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR463
  · have he : refine pS21 slotS21 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR464 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR464
  · have he : refine pS21 slotS21 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR465 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR465
  · have he : refine pS21 slotS21 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR466 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR466
  · have he : refine pS21 slotS21 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR467 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR467
  · have he : refine pS21 slotS21 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR468 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR468
  · have he : refine pS21 slotS21 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR469 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR469
  · have he : refine pS21 slotS21 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR470 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR470
  · have he : refine pS21 slotS21 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR471 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR471
  · have he : refine pS21 slotS21 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR472 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR472
  · have he : refine pS21 slotS21 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR473 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR473
  · have he : refine pS21 slotS21 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR474 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR474
  · have he : refine pS21 slotS21 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR475 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR475
  · have he : refine pS21 slotS21 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR476 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR476
  · have he : refine pS21 slotS21 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR477 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR477
  · have he : refine pS21 slotS21 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR478 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR478
  · have he : refine pS21 slotS21 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR479 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR479
  · have he : refine pS21 slotS21 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR480 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR480
  · have he : refine pS21 slotS21 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR481 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR481
  · have he : refine pS21 slotS21 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR482 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR482

theorem coverS21 : Cover (WeightedBound 8543) pS21 := by
  apply Cover.branch pS21 slotS21 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS21
  | some mv => exact kidsS21 mv

def pS23 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 2, 13, 24, 17]
def slotS23 : Slot := (1, true)
def childS23 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 2, 13, 24, 17]

theorem haltS23 : Cover (WeightedBound 8543) (refine pS23 slotS23 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS23 9 slotS23 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS23 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS23 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS23 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS23 slotS23 9 8543 hw)

theorem kidsS23 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS23 slotS23 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS23 slotS23 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR505 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR505
  · have he : refine pS23 slotS23 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR506 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR506
  · have he : refine pS23 slotS23 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR507 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR507
  · have he : refine pS23 slotS23 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR508 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR508
  · have he : refine pS23 slotS23 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR509 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR509
  · have he : refine pS23 slotS23 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR510 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR510
  · have he : refine pS23 slotS23 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR511 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR511
  · have he : refine pS23 slotS23 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR512 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR512
  · have he : refine pS23 slotS23 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR513 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR513
  · have he : refine pS23 slotS23 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR514 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR514
  · have he : refine pS23 slotS23 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR515 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR515
  · have he : refine pS23 slotS23 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR516 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR516
  · have he : refine pS23 slotS23 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR517 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR517
  · have he : refine pS23 slotS23 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR518 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR518
  · have he : refine pS23 slotS23 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR519 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR519
  · have he : refine pS23 slotS23 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR520 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR520
  · have he : refine pS23 slotS23 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR521 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR521
  · have he : refine pS23 slotS23 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR522 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR522
  · have he : refine pS23 slotS23 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR523 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR523
  · have he : refine pS23 slotS23 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR524 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR524
  · have he : refine pS23 slotS23 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR525 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR525
  · have he : refine pS23 slotS23 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR526 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR526
  · have he : refine pS23 slotS23 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR527 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR527
  · have he : refine pS23 slotS23 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR528 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR528

theorem coverS23 : Cover (WeightedBound 8543) pS23 := by
  apply Cover.branch pS23 slotS23 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS23
  | some mv => exact kidsS23 mv

def pS24 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 10, 13, 24, 17]
def slotS24 : Slot := (5, false)
def childS24 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 10, 13, i.val, 17]

theorem haltS24 : Cover (WeightedBound 8543) (refine pS24 slotS24 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS24 19 slotS24 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS24 19 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS24 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS24 19 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS24 slotS24 19 8543 hw)

theorem kidsS24 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS24 slotS24 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS24 slotS24 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR530 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR530
  · have he : refine pS24 slotS24 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR531 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR531
  · have he : refine pS24 slotS24 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR532 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR532
  · have he : refine pS24 slotS24 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR533 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR533
  · have he : refine pS24 slotS24 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR534 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR534
  · have he : refine pS24 slotS24 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR535 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR535
  · have he : refine pS24 slotS24 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR536 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR536
  · have he : refine pS24 slotS24 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR537 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR537
  · have he : refine pS24 slotS24 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR538 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR538
  · have he : refine pS24 slotS24 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR539 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR539
  · have he : refine pS24 slotS24 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR540 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR540
  · have he : refine pS24 slotS24 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR541 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR541
  · have he : refine pS24 slotS24 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR542 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR542
  · have he : refine pS24 slotS24 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR543 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR543
  · have he : refine pS24 slotS24 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR544 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR544
  · have he : refine pS24 slotS24 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR545 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR545
  · have he : refine pS24 slotS24 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR546 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR546
  · have he : refine pS24 slotS24 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR547 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR547
  · have he : refine pS24 slotS24 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR548 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR548
  · have he : refine pS24 slotS24 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR549 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR549
  · have he : refine pS24 slotS24 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR550 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR550
  · have he : refine pS24 slotS24 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR551 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR551
  · have he : refine pS24 slotS24 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR552 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR552
  · have he : refine pS24 slotS24 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR553 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR553

theorem coverS24 : Cover (WeightedBound 8543) pS24 := by
  apply Cover.branch pS24 slotS24 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS24
  | some mv => exact kidsS24 mv

def pS26 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 5, 21]
def slotS26 : Slot := (4, false)
def childS26 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, i.val, 13, 5, 21]

theorem haltS26 : Cover (WeightedBound 8543) (refine pS26 slotS26 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS26 11 slotS26 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS26 11 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS26 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS26 11 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS26 slotS26 11 8543 hw)

theorem kidsS26 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS26 slotS26 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS26 slotS26 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR570 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR570
  · have he : refine pS26 slotS26 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR571 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR571
  · have he : refine pS26 slotS26 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR572 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR572
  · have he : refine pS26 slotS26 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR573 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR573
  · have he : refine pS26 slotS26 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR574 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR574
  · have he : refine pS26 slotS26 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR575 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR575
  · have he : refine pS26 slotS26 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR576 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR576
  · have he : refine pS26 slotS26 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR577 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR577
  · have he : refine pS26 slotS26 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR578 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR578
  · have he : refine pS26 slotS26 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR579 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR579
  · have he : refine pS26 slotS26 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR580 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR580
  · have he : refine pS26 slotS26 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR581 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR581
  · have he : refine pS26 slotS26 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR582 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR582
  · have he : refine pS26 slotS26 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR583 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR583
  · have he : refine pS26 slotS26 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR584 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR584
  · have he : refine pS26 slotS26 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR585 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR585
  · have he : refine pS26 slotS26 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR586 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR586
  · have he : refine pS26 slotS26 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR587 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR587
  · have he : refine pS26 slotS26 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR588 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR588
  · have he : refine pS26 slotS26 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR589 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR589
  · have he : refine pS26 slotS26 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR590 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR590
  · have he : refine pS26 slotS26 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR591 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR591
  · have he : refine pS26 slotS26 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR592 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR592
  · have he : refine pS26 slotS26 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR593 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR593

theorem coverS26 : Cover (WeightedBound 8543) pS26 := by
  apply Cover.branch pS26 slotS26 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS26
  | some mv => exact kidsS26 mv

def pS27 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 2, 21]
def slotS27 : Slot := (1, true)
def childS27 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 24, 13, 2, 21]

theorem haltS27 : Cover (WeightedBound 8543) (refine pS27 slotS27 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS27 9 slotS27 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS27 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS27 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS27 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS27 slotS27 9 8543 hw)

theorem kidsS27 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS27 slotS27 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS27 slotS27 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR598 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR598
  · have he : refine pS27 slotS27 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR599 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR599
  · have he : refine pS27 slotS27 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR600 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR600
  · have he : refine pS27 slotS27 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR601 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR601
  · have he : refine pS27 slotS27 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR602 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR602
  · have he : refine pS27 slotS27 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR603 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR603
  · have he : refine pS27 slotS27 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR604 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR604
  · have he : refine pS27 slotS27 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR605 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR605
  · have he : refine pS27 slotS27 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR606 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR606
  · have he : refine pS27 slotS27 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR607 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR607
  · have he : refine pS27 slotS27 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR608 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR608
  · have he : refine pS27 slotS27 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR609 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR609
  · have he : refine pS27 slotS27 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR610 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR610
  · have he : refine pS27 slotS27 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR611 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR611
  · have he : refine pS27 slotS27 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR612 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR612
  · have he : refine pS27 slotS27 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR613 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR613
  · have he : refine pS27 slotS27 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR614 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR614
  · have he : refine pS27 slotS27 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR615 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR615
  · have he : refine pS27 slotS27 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR616 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR616
  · have he : refine pS27 slotS27 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR617 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR617
  · have he : refine pS27 slotS27 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR618 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR618
  · have he : refine pS27 slotS27 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR619 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR619
  · have he : refine pS27 slotS27 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR620 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR620
  · have he : refine pS27 slotS27 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR621 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR621

theorem coverS27 : Cover (WeightedBound 8543) pS27 := by
  apply Cover.branch pS27 slotS27 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS27
  | some mv => exact kidsS27 mv

def pS29 : PartialMachine := fromCodes [7, 4, 11, 24, 14, 24, 23, 16, 24, 13, 24, 2]
def slotS29 : Slot := (4, false)
def childS29 (i : Fin 24) : PartialMachine := fromCodes [7, 4, 11, 24, 14, 24, 23, 16, i.val, 13, 24, 2]

theorem haltS29 : Cover (WeightedBound 8543) (refine pS29 slotS29 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS29 11 slotS29 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS29 11 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS29 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS29 11 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS29 slotS29 11 8543 hw)

theorem kidsS29 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS29 slotS29 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS29 slotS29 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR634 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR634
  · have he : refine pS29 slotS29 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR635 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR635
  · have he : refine pS29 slotS29 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR636 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR636
  · have he : refine pS29 slotS29 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR637 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR637
  · have he : refine pS29 slotS29 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR638 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR638
  · have he : refine pS29 slotS29 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR639 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR639
  · have he : refine pS29 slotS29 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR640 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR640
  · have he : refine pS29 slotS29 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR641 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR641
  · have he : refine pS29 slotS29 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR642 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR642
  · have he : refine pS29 slotS29 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR643 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR643
  · have he : refine pS29 slotS29 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR644 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR644
  · have he : refine pS29 slotS29 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR645 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR645
  · have he : refine pS29 slotS29 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR646 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR646
  · have he : refine pS29 slotS29 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR647 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR647
  · have he : refine pS29 slotS29 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR648 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR648
  · have he : refine pS29 slotS29 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR649 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR649
  · have he : refine pS29 slotS29 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR650 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR650
  · have he : refine pS29 slotS29 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR651 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR651
  · have he : refine pS29 slotS29 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR652 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR652
  · have he : refine pS29 slotS29 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR653 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR653
  · have he : refine pS29 slotS29 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR654 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR654
  · have he : refine pS29 slotS29 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR655 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR655
  · have he : refine pS29 slotS29 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR656 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR656
  · have he : refine pS29 slotS29 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR657 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR657

theorem coverS29 : Cover (WeightedBound 8543) pS29 := by
  apply Cover.branch pS29 slotS29 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS29
  | some mv => exact kidsS29 mv

def pS30 : PartialMachine := fromCodes [7, 12, 11, 24, 14, 24, 23, 16, 24, 13, 24, 2]
def slotS30 : Slot := (5, false)
def childS30 (i : Fin 24) : PartialMachine := fromCodes [7, 12, 11, 24, 14, 24, 23, 16, 24, 13, i.val, 2]

theorem haltS30 : Cover (WeightedBound 8543) (refine pS30 slotS30 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS30 9 slotS30 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS30 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS30 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS30 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS30 slotS30 9 8543 hw)

theorem kidsS30 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS30 slotS30 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS30 slotS30 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR659 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR659
  · have he : refine pS30 slotS30 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR660 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR660
  · have he : refine pS30 slotS30 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR661 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR661
  · have he : refine pS30 slotS30 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR662 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR662
  · have he : refine pS30 slotS30 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR663 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR663
  · have he : refine pS30 slotS30 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR664 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR664
  · have he : refine pS30 slotS30 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR665 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR665
  · have he : refine pS30 slotS30 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR666 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR666
  · have he : refine pS30 slotS30 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR667 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR667
  · have he : refine pS30 slotS30 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR668 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR668
  · have he : refine pS30 slotS30 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR669 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR669
  · have he : refine pS30 slotS30 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR670 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR670
  · have he : refine pS30 slotS30 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR671 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR671
  · have he : refine pS30 slotS30 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR672 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR672
  · have he : refine pS30 slotS30 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR673 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR673
  · have he : refine pS30 slotS30 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR674 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR674
  · have he : refine pS30 slotS30 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR675 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR675
  · have he : refine pS30 slotS30 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR676 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR676
  · have he : refine pS30 slotS30 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR677 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR677
  · have he : refine pS30 slotS30 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR678 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR678
  · have he : refine pS30 slotS30 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR679 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR679
  · have he : refine pS30 slotS30 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR680 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR680
  · have he : refine pS30 slotS30 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR681 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR681
  · have he : refine pS30 slotS30 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR682 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR682

theorem coverS30 : Cover (WeightedBound 8543) pS30 := by
  apply Cover.branch pS30 slotS30 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS30
  | some mv => exact kidsS30 mv

def pS31 : PartialMachine := fromCodes [7, 20, 11, 24, 14, 24, 23, 16, 24, 13, 24, 2]
def slotS31 : Slot := (5, false)
def childS31 (i : Fin 24) : PartialMachine := fromCodes [7, 20, 11, 24, 14, 24, 23, 16, 24, 13, i.val, 2]

theorem haltS31 : Cover (WeightedBound 8543) (refine pS31 slotS31 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS31 8 slotS31 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS31 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS31 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS31 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS31 slotS31 8 8543 hw)

theorem kidsS31 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS31 slotS31 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS31 slotS31 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR684 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR684
  · have he : refine pS31 slotS31 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR685 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR685
  · have he : refine pS31 slotS31 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR686 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR686
  · have he : refine pS31 slotS31 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR687 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR687
  · have he : refine pS31 slotS31 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR688 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR688
  · have he : refine pS31 slotS31 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR689 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR689
  · have he : refine pS31 slotS31 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR690 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR690
  · have he : refine pS31 slotS31 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR691 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR691
  · have he : refine pS31 slotS31 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR692 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR692
  · have he : refine pS31 slotS31 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR693 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR693
  · have he : refine pS31 slotS31 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR694 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR694
  · have he : refine pS31 slotS31 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR695 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR695
  · have he : refine pS31 slotS31 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR696 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR696
  · have he : refine pS31 slotS31 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR697 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR697
  · have he : refine pS31 slotS31 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR698 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR698
  · have he : refine pS31 slotS31 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR699 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR699
  · have he : refine pS31 slotS31 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR700 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR700
  · have he : refine pS31 slotS31 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR701 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR701
  · have he : refine pS31 slotS31 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR702 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR702
  · have he : refine pS31 slotS31 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR703 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR703
  · have he : refine pS31 slotS31 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR704 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR704
  · have he : refine pS31 slotS31 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR705 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR705
  · have he : refine pS31 slotS31 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR706 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR706
  · have he : refine pS31 slotS31 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR707 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR707

theorem coverS31 : Cover (WeightedBound 8543) pS31 := by
  apply Cover.branch pS31 slotS31 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS31
  | some mv => exact kidsS31 mv

def pS34 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 4, 23, 16, 24, 13, 24, 10]
def slotS34 : Slot := (4, false)
def childS34 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 4, 23, 16, i.val, 13, 24, 10]

theorem haltS34 : Cover (WeightedBound 8543) (refine pS34 slotS34 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS34 11 slotS34 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS34 11 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS34 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS34 11 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS34 slotS34 11 8543 hw)

theorem kidsS34 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS34 slotS34 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS34 slotS34 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR751 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR751
  · have he : refine pS34 slotS34 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR752 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR752
  · have he : refine pS34 slotS34 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR753 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR753
  · have he : refine pS34 slotS34 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR754 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR754
  · have he : refine pS34 slotS34 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR755 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR755
  · have he : refine pS34 slotS34 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR756 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR756
  · have he : refine pS34 slotS34 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR757 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR757
  · have he : refine pS34 slotS34 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR758 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR758
  · have he : refine pS34 slotS34 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR759 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR759
  · have he : refine pS34 slotS34 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR760 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR760
  · have he : refine pS34 slotS34 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR761 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR761
  · have he : refine pS34 slotS34 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR762 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR762
  · have he : refine pS34 slotS34 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR763 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR763
  · have he : refine pS34 slotS34 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR764 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR764
  · have he : refine pS34 slotS34 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR765 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR765
  · have he : refine pS34 slotS34 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR766 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR766
  · have he : refine pS34 slotS34 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR767 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR767
  · have he : refine pS34 slotS34 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR768 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR768
  · have he : refine pS34 slotS34 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR769 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR769
  · have he : refine pS34 slotS34 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR770 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR770
  · have he : refine pS34 slotS34 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR771 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR771
  · have he : refine pS34 slotS34 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR772 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR772
  · have he : refine pS34 slotS34 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR773 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR773
  · have he : refine pS34 slotS34 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR774 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR774

theorem coverS34 : Cover (WeightedBound 8543) pS34 := by
  apply Cover.branch pS34 slotS34 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS34
  | some mv => exact kidsS34 mv

def pS35 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 2, 23, 16, 24, 13, 24, 10]
def slotS35 : Slot := (1, true)
def childS35 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 2, 23, 16, 24, 13, 24, 10]

theorem haltS35 : Cover (WeightedBound 8543) (refine pS35 slotS35 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS35 9 slotS35 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS35 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS35 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS35 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS35 slotS35 9 8543 hw)

theorem kidsS35 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS35 slotS35 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS35 slotS35 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR785 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR785
  · have he : refine pS35 slotS35 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR786 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR786
  · have he : refine pS35 slotS35 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR787 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR787
  · have he : refine pS35 slotS35 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR788 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR788
  · have he : refine pS35 slotS35 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR789 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR789
  · have he : refine pS35 slotS35 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR790 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR790
  · have he : refine pS35 slotS35 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR791 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR791
  · have he : refine pS35 slotS35 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR792 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR792
  · have he : refine pS35 slotS35 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR793 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR793
  · have he : refine pS35 slotS35 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR794 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR794
  · have he : refine pS35 slotS35 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR795 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR795
  · have he : refine pS35 slotS35 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR796 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR796
  · have he : refine pS35 slotS35 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR797 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR797
  · have he : refine pS35 slotS35 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR798 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR798
  · have he : refine pS35 slotS35 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR799 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR799
  · have he : refine pS35 slotS35 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR800 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR800
  · have he : refine pS35 slotS35 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR801 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR801
  · have he : refine pS35 slotS35 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR802 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR802
  · have he : refine pS35 slotS35 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR803 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR803
  · have he : refine pS35 slotS35 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR804 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR804
  · have he : refine pS35 slotS35 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR805 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR805
  · have he : refine pS35 slotS35 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR806 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR806
  · have he : refine pS35 slotS35 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR807 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR807
  · have he : refine pS35 slotS35 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR808 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR808

theorem coverS35 : Cover (WeightedBound 8543) pS35 := by
  apply Cover.branch pS35 slotS35 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS35
  | some mv => exact kidsS35 mv

def pS37 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 2, 13, 24, 14]
def slotS37 : Slot := (1, true)
def childS37 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 2, 13, 24, 14]

theorem haltS37 : Cover (WeightedBound 8543) (refine pS37 slotS37 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS37 10 slotS37 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS37 10 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS37 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS37 10 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS37 slotS37 10 8543 hw)

theorem kidsS37 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS37 slotS37 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS37 slotS37 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR832 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR832
  · have he : refine pS37 slotS37 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR833 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR833
  · have he : refine pS37 slotS37 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR834 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR834
  · have he : refine pS37 slotS37 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR835 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR835
  · have he : refine pS37 slotS37 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR836 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR836
  · have he : refine pS37 slotS37 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR837 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR837
  · have he : refine pS37 slotS37 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR838 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR838
  · have he : refine pS37 slotS37 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR839 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR839
  · have he : refine pS37 slotS37 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR840 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR840
  · have he : refine pS37 slotS37 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR841 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR841
  · have he : refine pS37 slotS37 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR842 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR842
  · have he : refine pS37 slotS37 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR843 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR843
  · have he : refine pS37 slotS37 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR844 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR844
  · have he : refine pS37 slotS37 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR845 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR845
  · have he : refine pS37 slotS37 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR846 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR846
  · have he : refine pS37 slotS37 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR847 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR847
  · have he : refine pS37 slotS37 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR848 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR848
  · have he : refine pS37 slotS37 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR849 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR849
  · have he : refine pS37 slotS37 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR850 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR850
  · have he : refine pS37 slotS37 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR851 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR851
  · have he : refine pS37 slotS37 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR852 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR852
  · have he : refine pS37 slotS37 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR853 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR853
  · have he : refine pS37 slotS37 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR854 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR854
  · have he : refine pS37 slotS37 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR855 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR855

theorem coverS37 : Cover (WeightedBound 8543) pS37 := by
  apply Cover.branch pS37 slotS37 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS37
  | some mv => exact kidsS37 mv

def pS40 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 0, 22]
def slotS40 : Slot := (2, true)
def childS40 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, i.val, 23, 16, 24, 13, 0, 22]

theorem haltS40 : Cover (WeightedBound 8543) (refine pS40 slotS40 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS40 11 slotS40 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS40 11 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS40 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS40 11 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS40 slotS40 11 8543 hw)

theorem kidsS40 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS40 slotS40 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS40 slotS40 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR891 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR891
  · have he : refine pS40 slotS40 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR892 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR892
  · have he : refine pS40 slotS40 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR893 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR893
  · have he : refine pS40 slotS40 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR894 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR894
  · have he : refine pS40 slotS40 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR895 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR895
  · have he : refine pS40 slotS40 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR896 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR896
  · have he : refine pS40 slotS40 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR897 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR897
  · have he : refine pS40 slotS40 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR898 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR898
  · have he : refine pS40 slotS40 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR899 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR899
  · have he : refine pS40 slotS40 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR900 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR900
  · have he : refine pS40 slotS40 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR901 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR901
  · have he : refine pS40 slotS40 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR902 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR902
  · have he : refine pS40 slotS40 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR903 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR903
  · have he : refine pS40 slotS40 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR904 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR904
  · have he : refine pS40 slotS40 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR905 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR905
  · have he : refine pS40 slotS40 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR906 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR906
  · have he : refine pS40 slotS40 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR907 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR907
  · have he : refine pS40 slotS40 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR908 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR908
  · have he : refine pS40 slotS40 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR909 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR909
  · have he : refine pS40 slotS40 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR910 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR910
  · have he : refine pS40 slotS40 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR911 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR911
  · have he : refine pS40 slotS40 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR912 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR912
  · have he : refine pS40 slotS40 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR913 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR913
  · have he : refine pS40 slotS40 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR914 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR914

theorem coverS40 : Cover (WeightedBound 8543) pS40 := by
  apply Cover.branch pS40 slotS40 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS40
  | some mv => exact kidsS40 mv

def pS41 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 2, 22]
def slotS41 : Slot := (1, true)
def childS41 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 24, 13, 2, 22]

theorem haltS41 : Cover (WeightedBound 8543) (refine pS41 slotS41 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS41 10 slotS41 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS41 10 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS41 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS41 10 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS41 slotS41 10 8543 hw)

theorem kidsS41 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS41 slotS41 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS41 slotS41 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR926 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR926
  · have he : refine pS41 slotS41 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR927 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR927
  · have he : refine pS41 slotS41 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR928 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR928
  · have he : refine pS41 slotS41 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR929 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR929
  · have he : refine pS41 slotS41 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR930 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR930
  · have he : refine pS41 slotS41 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR931 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR931
  · have he : refine pS41 slotS41 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR932 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR932
  · have he : refine pS41 slotS41 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR933 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR933
  · have he : refine pS41 slotS41 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR934 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR934
  · have he : refine pS41 slotS41 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR935 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR935
  · have he : refine pS41 slotS41 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR936 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR936
  · have he : refine pS41 slotS41 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR937 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR937
  · have he : refine pS41 slotS41 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR938 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR938
  · have he : refine pS41 slotS41 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR939 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR939
  · have he : refine pS41 slotS41 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR940 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR940
  · have he : refine pS41 slotS41 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR941 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR941
  · have he : refine pS41 slotS41 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR942 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR942
  · have he : refine pS41 slotS41 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR943 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR943
  · have he : refine pS41 slotS41 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR944 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR944
  · have he : refine pS41 slotS41 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR945 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR945
  · have he : refine pS41 slotS41 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR946 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR946
  · have he : refine pS41 slotS41 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR947 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR947
  · have he : refine pS41 slotS41 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR948 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR948
  · have he : refine pS41 slotS41 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR949 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR949

theorem coverS41 : Cover (WeightedBound 8543) pS41 := by
  apply Cover.branch pS41 slotS41 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS41
  | some mv => exact kidsS41 mv

def pS42 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 6, 22]
def slotS42 : Slot := (2, true)
def childS42 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, i.val, 23, 16, 24, 13, 6, 22]

theorem haltS42 : Cover (WeightedBound 8543) (refine pS42 slotS42 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS42 10 slotS42 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS42 10 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS42 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS42 10 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS42 slotS42 10 8543 hw)

theorem kidsS42 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS42 slotS42 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS42 slotS42 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR950 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR950
  · have he : refine pS42 slotS42 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR951 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR951
  · have he : refine pS42 slotS42 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR952 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR952
  · have he : refine pS42 slotS42 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR953 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR953
  · have he : refine pS42 slotS42 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR954 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR954
  · have he : refine pS42 slotS42 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR955 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR955
  · have he : refine pS42 slotS42 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR956 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR956
  · have he : refine pS42 slotS42 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR957 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR957
  · have he : refine pS42 slotS42 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR958 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR958
  · have he : refine pS42 slotS42 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR959 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR959
  · have he : refine pS42 slotS42 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR960 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR960
  · have he : refine pS42 slotS42 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR961 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR961
  · have he : refine pS42 slotS42 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR962 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR962
  · have he : refine pS42 slotS42 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR963 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR963
  · have he : refine pS42 slotS42 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR964 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR964
  · have he : refine pS42 slotS42 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR965 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR965
  · have he : refine pS42 slotS42 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR966 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR966
  · have he : refine pS42 slotS42 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR967 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR967
  · have he : refine pS42 slotS42 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR968 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR968
  · have he : refine pS42 slotS42 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR969 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR969
  · have he : refine pS42 slotS42 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR970 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR970
  · have he : refine pS42 slotS42 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR971 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR971
  · have he : refine pS42 slotS42 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR972 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR972
  · have he : refine pS42 slotS42 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR973 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR973

theorem coverS42 : Cover (WeightedBound 8543) pS42 := by
  apply Cover.branch pS42 slotS42 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS42
  | some mv => exact kidsS42 mv

def pS45 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 0, 13, 24, 19]
def slotS45 : Slot := (0, true)
def childS45 (i : Fin 24) : PartialMachine := fromCodes [7, i.val, 11, 24, 14, 24, 23, 16, 0, 13, 24, 19]

theorem haltS45 : Cover (WeightedBound 8543) (refine pS45 slotS45 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS45 8 slotS45 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS45 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS45 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS45 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS45 slotS45 8 8543 hw)

theorem kidsS45 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS45 slotS45 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS45 slotS45 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1011 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1011
  · have he : refine pS45 slotS45 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1012 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1012
  · have he : refine pS45 slotS45 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1013 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1013
  · have he : refine pS45 slotS45 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1014 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1014
  · have he : refine pS45 slotS45 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1015 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1015
  · have he : refine pS45 slotS45 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1016 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1016
  · have he : refine pS45 slotS45 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1017 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1017
  · have he : refine pS45 slotS45 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1018 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1018
  · have he : refine pS45 slotS45 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1019 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1019
  · have he : refine pS45 slotS45 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1020 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1020
  · have he : refine pS45 slotS45 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1021 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1021
  · have he : refine pS45 slotS45 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1022 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1022
  · have he : refine pS45 slotS45 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1023 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1023
  · have he : refine pS45 slotS45 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1024 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1024
  · have he : refine pS45 slotS45 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1025 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1025
  · have he : refine pS45 slotS45 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1026 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1026
  · have he : refine pS45 slotS45 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1027 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1027
  · have he : refine pS45 slotS45 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1028 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1028
  · have he : refine pS45 slotS45 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1029 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1029
  · have he : refine pS45 slotS45 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1030 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1030
  · have he : refine pS45 slotS45 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1031 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1031
  · have he : refine pS45 slotS45 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1032 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1032
  · have he : refine pS45 slotS45 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1033 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1033
  · have he : refine pS45 slotS45 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1034 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1034

theorem coverS45 : Cover (WeightedBound 8543) pS45 := by
  apply Cover.branch pS45 slotS45 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS45
  | some mv => exact kidsS45 mv

def pS46 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 2, 13, 24, 19]
def slotS46 : Slot := (0, true)
def childS46 (i : Fin 24) : PartialMachine := fromCodes [7, i.val, 11, 24, 14, 24, 23, 16, 2, 13, 24, 19]

theorem haltS46 : Cover (WeightedBound 8543) (refine pS46 slotS46 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS46 8 slotS46 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS46 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS46 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS46 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS46 slotS46 8 8543 hw)

theorem kidsS46 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS46 slotS46 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS46 slotS46 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1046 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1046
  · have he : refine pS46 slotS46 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1047 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1047
  · have he : refine pS46 slotS46 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1048 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1048
  · have he : refine pS46 slotS46 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1049 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1049
  · have he : refine pS46 slotS46 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1050 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1050
  · have he : refine pS46 slotS46 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1051 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1051
  · have he : refine pS46 slotS46 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1052 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1052
  · have he : refine pS46 slotS46 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1053 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1053
  · have he : refine pS46 slotS46 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1054 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1054
  · have he : refine pS46 slotS46 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1055 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1055
  · have he : refine pS46 slotS46 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1056 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1056
  · have he : refine pS46 slotS46 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1057 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1057
  · have he : refine pS46 slotS46 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1058 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1058
  · have he : refine pS46 slotS46 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1059 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1059
  · have he : refine pS46 slotS46 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1060 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1060
  · have he : refine pS46 slotS46 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1061 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1061
  · have he : refine pS46 slotS46 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1062 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1062
  · have he : refine pS46 slotS46 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1063 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1063
  · have he : refine pS46 slotS46 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1064 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1064
  · have he : refine pS46 slotS46 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1065 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1065
  · have he : refine pS46 slotS46 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1066 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1066
  · have he : refine pS46 slotS46 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1067 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1067
  · have he : refine pS46 slotS46 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1068 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1068
  · have he : refine pS46 slotS46 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1069 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1069

theorem coverS46 : Cover (WeightedBound 8543) pS46 := by
  apply Cover.branch pS46 slotS46 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS46
  | some mv => exact kidsS46 mv

def pS47 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 6, 13, 24, 19]
def slotS47 : Slot := (1, true)
def childS47 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 6, 13, 24, 19]

theorem haltS47 : Cover (WeightedBound 8543) (refine pS47 slotS47 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS47 8 slotS47 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS47 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS47 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS47 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS47 slotS47 8 8543 hw)

theorem kidsS47 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS47 slotS47 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS47 slotS47 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1070 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1070
  · have he : refine pS47 slotS47 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1071 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1071
  · have he : refine pS47 slotS47 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1072 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1072
  · have he : refine pS47 slotS47 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1073 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1073
  · have he : refine pS47 slotS47 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1074 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1074
  · have he : refine pS47 slotS47 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1075 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1075
  · have he : refine pS47 slotS47 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1076 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1076
  · have he : refine pS47 slotS47 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1077 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1077
  · have he : refine pS47 slotS47 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1078 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1078
  · have he : refine pS47 slotS47 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1079 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1079
  · have he : refine pS47 slotS47 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1080 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1080
  · have he : refine pS47 slotS47 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1081 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1081
  · have he : refine pS47 slotS47 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1082 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1082
  · have he : refine pS47 slotS47 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1083 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1083
  · have he : refine pS47 slotS47 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1084 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1084
  · have he : refine pS47 slotS47 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1085 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1085
  · have he : refine pS47 slotS47 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1086 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1086
  · have he : refine pS47 slotS47 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1087 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1087
  · have he : refine pS47 slotS47 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1088 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1088
  · have he : refine pS47 slotS47 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1089 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1089
  · have he : refine pS47 slotS47 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1090 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1090
  · have he : refine pS47 slotS47 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1091 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1091
  · have he : refine pS47 slotS47 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1092 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1092
  · have he : refine pS47 slotS47 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1093 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1093

theorem coverS47 : Cover (WeightedBound 8543) pS47 := by
  apply Cover.branch pS47 slotS47 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS47
  | some mv => exact kidsS47 mv

def pS49 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 2, 23]
def slotS49 : Slot := (0, true)
def childS49 (i : Fin 24) : PartialMachine := fromCodes [7, i.val, 11, 24, 14, 24, 23, 16, 24, 13, 2, 23]

theorem haltS49 : Cover (WeightedBound 8543) (refine pS49 slotS49 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS49 8 slotS49 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS49 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS49 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS49 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS49 slotS49 8 8543 hw)

theorem kidsS49 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS49 slotS49 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS49 slotS49 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1116 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1116
  · have he : refine pS49 slotS49 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1117 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1117
  · have he : refine pS49 slotS49 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1118 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1118
  · have he : refine pS49 slotS49 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1119 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1119
  · have he : refine pS49 slotS49 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1120 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1120
  · have he : refine pS49 slotS49 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1121 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1121
  · have he : refine pS49 slotS49 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1122 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1122
  · have he : refine pS49 slotS49 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1123 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1123
  · have he : refine pS49 slotS49 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1124 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1124
  · have he : refine pS49 slotS49 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1125 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1125
  · have he : refine pS49 slotS49 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1126 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1126
  · have he : refine pS49 slotS49 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1127 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1127
  · have he : refine pS49 slotS49 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1128 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1128
  · have he : refine pS49 slotS49 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1129 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1129
  · have he : refine pS49 slotS49 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1130 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1130
  · have he : refine pS49 slotS49 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1131 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1131
  · have he : refine pS49 slotS49 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1132 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1132
  · have he : refine pS49 slotS49 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1133 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1133
  · have he : refine pS49 slotS49 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1134 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1134
  · have he : refine pS49 slotS49 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1135 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1135
  · have he : refine pS49 slotS49 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1136 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1136
  · have he : refine pS49 slotS49 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1137 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1137
  · have he : refine pS49 slotS49 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1138 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1138
  · have he : refine pS49 slotS49 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1139 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1139

theorem coverS49 : Cover (WeightedBound 8543) pS49 := by
  apply Cover.branch pS49 slotS49 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS49
  | some mv => exact kidsS49 mv

def pS1 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 0]
def slotS1 : Slot := (0, true)
def childS1 (i : Fin 24) : PartialMachine := fromCodes [7, i.val, 11, 24, 14, 24, 23, 16, 24, 13, 24, 0]

theorem haltS1 : Cover (WeightedBound 8543) (refine pS1 slotS1 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS1 7 slotS1 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS1 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS1 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS1 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS1 slotS1 7 8543 hw)

theorem kidsS1 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS1 slotS1 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS1 slotS1 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR0 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR0
  · have he : refine pS1 slotS1 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1
  · have he : refine pS1 slotS1 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR2 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR2
  · have he : refine pS1 slotS1 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR3 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR3
  · have he : refine pS1 slotS1 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR4 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR4
  · have he : refine pS1 slotS1 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR5 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR5
  · have he : refine pS1 slotS1 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR6 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR6
  · have he : refine pS1 slotS1 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR7 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR7
  · have he : refine pS1 slotS1 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR8 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR8
  · have he : refine pS1 slotS1 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR9 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR9
  · have he : refine pS1 slotS1 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR10 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR10
  · have he : refine pS1 slotS1 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR11 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR11
  · have he : refine pS1 slotS1 (some ⟨true, false, 0⟩) = pS2 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS2
  · have he : refine pS1 slotS1 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR36 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR36
  · have he : refine pS1 slotS1 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR37 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR37
  · have he : refine pS1 slotS1 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR38 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR38
  · have he : refine pS1 slotS1 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR39 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR39
  · have he : refine pS1 slotS1 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR40 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR40
  · have he : refine pS1 slotS1 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR41 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR41
  · have he : refine pS1 slotS1 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR42 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR42
  · have he : refine pS1 slotS1 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR43 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR43
  · have he : refine pS1 slotS1 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR44 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR44
  · have he : refine pS1 slotS1 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR45 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR45
  · have he : refine pS1 slotS1 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR46 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR46

theorem coverS1 : Cover (WeightedBound 8543) pS1 := by
  apply Cover.branch pS1 slotS1 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS1
  | some mv => exact kidsS1 mv

def pS3 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 4]
def slotS3 : Slot := (1, true)
def childS3 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 24, 13, 24, 4]

theorem haltS3 : Cover (WeightedBound 8543) (refine pS3 slotS3 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS3 7 slotS3 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS3 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS3 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS3 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS3 slotS3 7 8543 hw)

theorem kidsS3 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS3 slotS3 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS3 slotS3 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR47 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR47
  · have he : refine pS3 slotS3 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR48 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR48
  · have he : refine pS3 slotS3 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR49 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR49
  · have he : refine pS3 slotS3 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR50 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR50
  · have he : refine pS3 slotS3 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR51 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR51
  · have he : refine pS3 slotS3 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR52 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR52
  · have he : refine pS3 slotS3 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR53 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR53
  · have he : refine pS3 slotS3 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR54 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR54
  · have he : refine pS3 slotS3 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR55 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR55
  · have he : refine pS3 slotS3 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR56 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR56
  · have he : refine pS3 slotS3 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR57 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR57
  · have he : refine pS3 slotS3 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR58 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR58
  · have he : refine pS3 slotS3 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR59 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR59
  · have he : refine pS3 slotS3 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR60 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR60
  · have he : refine pS3 slotS3 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR61 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR61
  · have he : refine pS3 slotS3 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR62 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR62
  · have he : refine pS3 slotS3 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR63 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR63
  · have he : refine pS3 slotS3 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR64 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR64
  · have he : refine pS3 slotS3 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR65 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR65
  · have he : refine pS3 slotS3 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR66 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR66
  · have he : refine pS3 slotS3 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR67 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR67
  · have he : refine pS3 slotS3 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR68 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR68
  · have he : refine pS3 slotS3 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR69 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR69
  · have he : refine pS3 slotS3 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR70 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR70

theorem coverS3 : Cover (WeightedBound 8543) pS3 := by
  apply Cover.branch pS3 slotS3 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS3
  | some mv => exact kidsS3 mv

def pS4 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 8]
def slotS4 : Slot := (2, true)
def childS4 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, i.val, 23, 16, 24, 13, 24, 8]

theorem haltS4 : Cover (WeightedBound 8543) (refine pS4 slotS4 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS4 7 slotS4 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS4 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS4 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS4 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS4 slotS4 7 8543 hw)

theorem kidsS4 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS4 slotS4 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS4 slotS4 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR71 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR71
  · have he : refine pS4 slotS4 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR72 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR72
  · have he : refine pS4 slotS4 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR73 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR73
  · have he : refine pS4 slotS4 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR74 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR74
  · have he : refine pS4 slotS4 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR75 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR75
  · have he : refine pS4 slotS4 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR76 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR76
  · have he : refine pS4 slotS4 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR77 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR77
  · have he : refine pS4 slotS4 (some ⟨false, true, 1⟩) = pS5 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS5
  · have he : refine pS4 slotS4 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR102 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR102
  · have he : refine pS4 slotS4 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR103 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR103
  · have he : refine pS4 slotS4 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR104 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR104
  · have he : refine pS4 slotS4 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR105 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR105
  · have he : refine pS4 slotS4 (some ⟨true, false, 0⟩) = pS6 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS6
  · have he : refine pS4 slotS4 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR130 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR130
  · have he : refine pS4 slotS4 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR131 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR131
  · have he : refine pS4 slotS4 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR132 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR132
  · have he : refine pS4 slotS4 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR133 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR133
  · have he : refine pS4 slotS4 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR134 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR134
  · have he : refine pS4 slotS4 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR135 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR135
  · have he : refine pS4 slotS4 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR136 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR136
  · have he : refine pS4 slotS4 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR137 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR137
  · have he : refine pS4 slotS4 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR138 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR138
  · have he : refine pS4 slotS4 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR139 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR139
  · have he : refine pS4 slotS4 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR140 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR140

theorem coverS4 : Cover (WeightedBound 8543) pS4 := by
  apply Cover.branch pS4 slotS4 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS4
  | some mv => exact kidsS4 mv

def pS7 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 12]
def slotS7 : Slot := (4, false)
def childS7 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, i.val, 13, 24, 12]

theorem haltS7 : Cover (WeightedBound 8543) (refine pS7 slotS7 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS7 8 slotS7 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS7 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS7 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS7 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS7 slotS7 8 8543 hw)

theorem kidsS7 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS7 slotS7 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS7 slotS7 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR141 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR141
  · have he : refine pS7 slotS7 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR142 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR142
  · have he : refine pS7 slotS7 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR143 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR143
  · have he : refine pS7 slotS7 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR144 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR144
  · have he : refine pS7 slotS7 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR145 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR145
  · have he : refine pS7 slotS7 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR146 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR146
  · have he : refine pS7 slotS7 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR147 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR147
  · have he : refine pS7 slotS7 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR148 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR148
  · have he : refine pS7 slotS7 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR149 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR149
  · have he : refine pS7 slotS7 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR150 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR150
  · have he : refine pS7 slotS7 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR151 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR151
  · have he : refine pS7 slotS7 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR152 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR152
  · have he : refine pS7 slotS7 (some ⟨true, false, 0⟩) = pS8 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS8
  · have he : refine pS7 slotS7 (some ⟨true, false, 1⟩) = pS9 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS9
  · have he : refine pS7 slotS7 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR201 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR201
  · have he : refine pS7 slotS7 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR202 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR202
  · have he : refine pS7 slotS7 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR203 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR203
  · have he : refine pS7 slotS7 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR204 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR204
  · have he : refine pS7 slotS7 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR205 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR205
  · have he : refine pS7 slotS7 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR206 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR206
  · have he : refine pS7 slotS7 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR207 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR207
  · have he : refine pS7 slotS7 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR208 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR208
  · have he : refine pS7 slotS7 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR209 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR209
  · have he : refine pS7 slotS7 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR210 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR210

theorem coverS7 : Cover (WeightedBound 8543) pS7 := by
  apply Cover.branch pS7 slotS7 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS7
  | some mv => exact kidsS7 mv

def pS10 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 16]
def slotS10 : Slot := (5, false)
def childS10 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, i.val, 16]

theorem haltS10 : Cover (WeightedBound 8543) (refine pS10 slotS10 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS10 9 slotS10 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS10 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS10 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS10 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS10 slotS10 9 8543 hw)

theorem kidsS10 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS10 slotS10 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS10 slotS10 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR211 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR211
  · have he : refine pS10 slotS10 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR212 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR212
  · have he : refine pS10 slotS10 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR213 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR213
  · have he : refine pS10 slotS10 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR214 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR214
  · have he : refine pS10 slotS10 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR215 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR215
  · have he : refine pS10 slotS10 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR216 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR216
  · have he : refine pS10 slotS10 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR217 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR217
  · have he : refine pS10 slotS10 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR218 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR218
  · have he : refine pS10 slotS10 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR219 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR219
  · have he : refine pS10 slotS10 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR220 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR220
  · have he : refine pS10 slotS10 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR221 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR221
  · have he : refine pS10 slotS10 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR222 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR222
  · have he : refine pS10 slotS10 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR223 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR223
  · have he : refine pS10 slotS10 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR224 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR224
  · have he : refine pS10 slotS10 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR225 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR225
  · have he : refine pS10 slotS10 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR226 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR226
  · have he : refine pS10 slotS10 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR227 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR227
  · have he : refine pS10 slotS10 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR228 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR228
  · have he : refine pS10 slotS10 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR229 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR229
  · have he : refine pS10 slotS10 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR230 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR230
  · have he : refine pS10 slotS10 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR231 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR231
  · have he : refine pS10 slotS10 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR232 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR232
  · have he : refine pS10 slotS10 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR233 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR233
  · have he : refine pS10 slotS10 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR234 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR234

theorem coverS10 : Cover (WeightedBound 8543) pS10 := by
  apply Cover.branch pS10 slotS10 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS10
  | some mv => exact kidsS10 mv

def pS11 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 20]
def slotS11 : Slot := (5, false)
def childS11 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, i.val, 20]

theorem haltS11 : Cover (WeightedBound 8543) (refine pS11 slotS11 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS11 8 slotS11 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS11 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS11 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS11 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS11 slotS11 8 8543 hw)

theorem kidsS11 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS11 slotS11 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS11 slotS11 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR235 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR235
  · have he : refine pS11 slotS11 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR236 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR236
  · have he : refine pS11 slotS11 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR237 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR237
  · have he : refine pS11 slotS11 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR238 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR238
  · have he : refine pS11 slotS11 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR239 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR239
  · have he : refine pS11 slotS11 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR240 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR240
  · have he : refine pS11 slotS11 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR241 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR241
  · have he : refine pS11 slotS11 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR242 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR242
  · have he : refine pS11 slotS11 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR243 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR243
  · have he : refine pS11 slotS11 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR244 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR244
  · have he : refine pS11 slotS11 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR245 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR245
  · have he : refine pS11 slotS11 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR246 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR246
  · have he : refine pS11 slotS11 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR247 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR247
  · have he : refine pS11 slotS11 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR248 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR248
  · have he : refine pS11 slotS11 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR249 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR249
  · have he : refine pS11 slotS11 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR250 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR250
  · have he : refine pS11 slotS11 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR251 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR251
  · have he : refine pS11 slotS11 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR252 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR252
  · have he : refine pS11 slotS11 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR253 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR253
  · have he : refine pS11 slotS11 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR254 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR254
  · have he : refine pS11 slotS11 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR255 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR255
  · have he : refine pS11 slotS11 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR256 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR256
  · have he : refine pS11 slotS11 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR257 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR257
  · have he : refine pS11 slotS11 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR258 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR258

theorem coverS11 : Cover (WeightedBound 8543) pS11 := by
  apply Cover.branch pS11 slotS11 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS11
  | some mv => exact kidsS11 mv

def pS12 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 5]
def slotS12 : Slot := (4, false)
def childS12 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, i.val, 13, 24, 5]

theorem haltS12 : Cover (WeightedBound 8543) (refine pS12 slotS12 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS12 10 slotS12 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS12 10 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS12 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS12 10 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS12 slotS12 10 8543 hw)

theorem kidsS12 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS12 slotS12 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS12 slotS12 (some ⟨false, false, 0⟩) = pS13 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS13
  · have he : refine pS12 slotS12 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR284 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR284
  · have he : refine pS12 slotS12 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR285 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR285
  · have he : refine pS12 slotS12 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR286 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR286
  · have he : refine pS12 slotS12 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR287 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR287
  · have he : refine pS12 slotS12 (some ⟨false, false, 5⟩) = pS14 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS14
  · have he : refine pS12 slotS12 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR312 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR312
  · have he : refine pS12 slotS12 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR313 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR313
  · have he : refine pS12 slotS12 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR314 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR314
  · have he : refine pS12 slotS12 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR315 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR315
  · have he : refine pS12 slotS12 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR316 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR316
  · have he : refine pS12 slotS12 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR317 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR317
  · have he : refine pS12 slotS12 (some ⟨true, false, 0⟩) = pS15 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS15
  · have he : refine pS12 slotS12 (some ⟨true, false, 1⟩) = pS16 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS16
  · have he : refine pS12 slotS12 (some ⟨true, false, 2⟩) = pS17 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS17
  · have he : refine pS12 slotS12 (some ⟨true, false, 3⟩) = pS18 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS18
  · have he : refine pS12 slotS12 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR414 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR414
  · have he : refine pS12 slotS12 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR415 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR415
  · have he : refine pS12 slotS12 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR416 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR416
  · have he : refine pS12 slotS12 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR417 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR417
  · have he : refine pS12 slotS12 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR418 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR418
  · have he : refine pS12 slotS12 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR419 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR419
  · have he : refine pS12 slotS12 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR420 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR420
  · have he : refine pS12 slotS12 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR421 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR421

theorem coverS12 : Cover (WeightedBound 8543) pS12 := by
  apply Cover.branch pS12 slotS12 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS12
  | some mv => exact kidsS12 mv

def pS19 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 13]
def slotS19 : Slot := (5, false)
def childS19 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, i.val, 13]

theorem haltS19 : Cover (WeightedBound 8543) (refine pS19 slotS19 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS19 8 slotS19 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS19 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS19 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS19 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS19 slotS19 8 8543 hw)

theorem kidsS19 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS19 slotS19 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS19 slotS19 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR423 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR423
  · have he : refine pS19 slotS19 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR424 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR424
  · have he : refine pS19 slotS19 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR425 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR425
  · have he : refine pS19 slotS19 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR426 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR426
  · have he : refine pS19 slotS19 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR427 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR427
  · have he : refine pS19 slotS19 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR428 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR428
  · have he : refine pS19 slotS19 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR429 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR429
  · have he : refine pS19 slotS19 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR430 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR430
  · have he : refine pS19 slotS19 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR431 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR431
  · have he : refine pS19 slotS19 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR432 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR432
  · have he : refine pS19 slotS19 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR433 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR433
  · have he : refine pS19 slotS19 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR434 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR434
  · have he : refine pS19 slotS19 (some ⟨true, false, 0⟩) = pS20 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS20
  · have he : refine pS19 slotS19 (some ⟨true, false, 1⟩) = pS21 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS21
  · have he : refine pS19 slotS19 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR483 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR483
  · have he : refine pS19 slotS19 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR484 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR484
  · have he : refine pS19 slotS19 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR485 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR485
  · have he : refine pS19 slotS19 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR486 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR486
  · have he : refine pS19 slotS19 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR487 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR487
  · have he : refine pS19 slotS19 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR488 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR488
  · have he : refine pS19 slotS19 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR489 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR489
  · have he : refine pS19 slotS19 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR490 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR490
  · have he : refine pS19 slotS19 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR491 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR491
  · have he : refine pS19 slotS19 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR492 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR492

theorem coverS19 : Cover (WeightedBound 8543) pS19 := by
  apply Cover.branch pS19 slotS19 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS19
  | some mv => exact kidsS19 mv

def pS22 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 17]
def slotS22 : Slot := (4, false)
def childS22 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, i.val, 13, 24, 17]

theorem haltS22 : Cover (WeightedBound 8543) (refine pS22 slotS22 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS22 7 slotS22 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS22 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS22 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS22 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS22 slotS22 7 8543 hw)

theorem kidsS22 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS22 slotS22 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS22 slotS22 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR493 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR493
  · have he : refine pS22 slotS22 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR494 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR494
  · have he : refine pS22 slotS22 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR495 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR495
  · have he : refine pS22 slotS22 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR496 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR496
  · have he : refine pS22 slotS22 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR497 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR497
  · have he : refine pS22 slotS22 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR498 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR498
  · have he : refine pS22 slotS22 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR499 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR499
  · have he : refine pS22 slotS22 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR500 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR500
  · have he : refine pS22 slotS22 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR501 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR501
  · have he : refine pS22 slotS22 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR502 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR502
  · have he : refine pS22 slotS22 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR503 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR503
  · have he : refine pS22 slotS22 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR504 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR504
  · have he : refine pS22 slotS22 (some ⟨true, false, 0⟩) = pS23 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS23
  · have he : refine pS22 slotS22 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR529 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR529
  · have he : refine pS22 slotS22 (some ⟨true, false, 2⟩) = pS24 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS24
  · have he : refine pS22 slotS22 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR554 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR554
  · have he : refine pS22 slotS22 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR555 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR555
  · have he : refine pS22 slotS22 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR556 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR556
  · have he : refine pS22 slotS22 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR557 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR557
  · have he : refine pS22 slotS22 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR558 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR558
  · have he : refine pS22 slotS22 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR559 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR559
  · have he : refine pS22 slotS22 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR560 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR560
  · have he : refine pS22 slotS22 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR561 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR561
  · have he : refine pS22 slotS22 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR562 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR562

theorem coverS22 : Cover (WeightedBound 8543) pS22 := by
  apply Cover.branch pS22 slotS22 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS22
  | some mv => exact kidsS22 mv

def pS25 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 21]
def slotS25 : Slot := (5, false)
def childS25 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, i.val, 21]

theorem haltS25 : Cover (WeightedBound 8543) (refine pS25 slotS25 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS25 7 slotS25 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS25 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS25 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS25 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS25 slotS25 7 8543 hw)

theorem kidsS25 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS25 slotS25 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS25 slotS25 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR563 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR563
  · have he : refine pS25 slotS25 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR564 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR564
  · have he : refine pS25 slotS25 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR565 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR565
  · have he : refine pS25 slotS25 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR566 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR566
  · have he : refine pS25 slotS25 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR567 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR567
  · have he : refine pS25 slotS25 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR568 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR568
  · have he : refine pS25 slotS25 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR569 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR569
  · have he : refine pS25 slotS25 (some ⟨false, true, 1⟩) = pS26 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS26
  · have he : refine pS25 slotS25 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR594 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR594
  · have he : refine pS25 slotS25 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR595 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR595
  · have he : refine pS25 slotS25 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR596 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR596
  · have he : refine pS25 slotS25 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR597 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR597
  · have he : refine pS25 slotS25 (some ⟨true, false, 0⟩) = pS27 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS27
  · have he : refine pS25 slotS25 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR622 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR622
  · have he : refine pS25 slotS25 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR623 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR623
  · have he : refine pS25 slotS25 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR624 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR624
  · have he : refine pS25 slotS25 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR625 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR625
  · have he : refine pS25 slotS25 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR626 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR626
  · have he : refine pS25 slotS25 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR627 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR627
  · have he : refine pS25 slotS25 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR628 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR628
  · have he : refine pS25 slotS25 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR629 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR629
  · have he : refine pS25 slotS25 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR630 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR630
  · have he : refine pS25 slotS25 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR631 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR631
  · have he : refine pS25 slotS25 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR632 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR632

theorem coverS25 : Cover (WeightedBound 8543) pS25 := by
  apply Cover.branch pS25 slotS25 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS25
  | some mv => exact kidsS25 mv

def pS28 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 2]
def slotS28 : Slot := (0, true)
def childS28 (i : Fin 24) : PartialMachine := fromCodes [7, i.val, 11, 24, 14, 24, 23, 16, 24, 13, 24, 2]

theorem haltS28 : Cover (WeightedBound 8543) (refine pS28 slotS28 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS28 7 slotS28 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS28 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS28 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS28 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS28 slotS28 7 8543 hw)

theorem kidsS28 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS28 slotS28 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS28 slotS28 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR633 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR633
  · have he : refine pS28 slotS28 (some ⟨false, false, 1⟩) = pS29 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS29
  · have he : refine pS28 slotS28 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR658 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR658
  · have he : refine pS28 slotS28 (some ⟨false, false, 3⟩) = pS30 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS30
  · have he : refine pS28 slotS28 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR683 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR683
  · have he : refine pS28 slotS28 (some ⟨false, false, 5⟩) = pS31 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS31
  · have he : refine pS28 slotS28 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR708 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR708
  · have he : refine pS28 slotS28 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR709 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR709
  · have he : refine pS28 slotS28 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR710 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR710
  · have he : refine pS28 slotS28 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR711 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR711
  · have he : refine pS28 slotS28 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR712 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR712
  · have he : refine pS28 slotS28 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR713 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR713
  · have he : refine pS28 slotS28 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR714 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR714
  · have he : refine pS28 slotS28 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR715 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR715
  · have he : refine pS28 slotS28 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR716 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR716
  · have he : refine pS28 slotS28 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR717 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR717
  · have he : refine pS28 slotS28 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR718 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR718
  · have he : refine pS28 slotS28 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR719 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR719
  · have he : refine pS28 slotS28 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR720 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR720
  · have he : refine pS28 slotS28 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR721 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR721
  · have he : refine pS28 slotS28 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR722 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR722
  · have he : refine pS28 slotS28 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR723 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR723
  · have he : refine pS28 slotS28 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR724 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR724
  · have he : refine pS28 slotS28 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR725 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR725

theorem coverS28 : Cover (WeightedBound 8543) pS28 := by
  apply Cover.branch pS28 slotS28 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS28
  | some mv => exact kidsS28 mv

def pS32 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 6]
def slotS32 : Slot := (1, true)
def childS32 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, i.val, 14, 24, 23, 16, 24, 13, 24, 6]

theorem haltS32 : Cover (WeightedBound 8543) (refine pS32 slotS32 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS32 7 slotS32 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS32 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS32 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS32 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS32 slotS32 7 8543 hw)

theorem kidsS32 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS32 slotS32 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS32 slotS32 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR726 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR726
  · have he : refine pS32 slotS32 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR727 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR727
  · have he : refine pS32 slotS32 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR728 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR728
  · have he : refine pS32 slotS32 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR729 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR729
  · have he : refine pS32 slotS32 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR730 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR730
  · have he : refine pS32 slotS32 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR731 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR731
  · have he : refine pS32 slotS32 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR732 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR732
  · have he : refine pS32 slotS32 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR733 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR733
  · have he : refine pS32 slotS32 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR734 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR734
  · have he : refine pS32 slotS32 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR735 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR735
  · have he : refine pS32 slotS32 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR736 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR736
  · have he : refine pS32 slotS32 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR737 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR737
  · have he : refine pS32 slotS32 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR738 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR738
  · have he : refine pS32 slotS32 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR739 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR739
  · have he : refine pS32 slotS32 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR740 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR740
  · have he : refine pS32 slotS32 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR741 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR741
  · have he : refine pS32 slotS32 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR742 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR742
  · have he : refine pS32 slotS32 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR743 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR743
  · have he : refine pS32 slotS32 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR744 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR744
  · have he : refine pS32 slotS32 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR745 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR745
  · have he : refine pS32 slotS32 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR746 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR746
  · have he : refine pS32 slotS32 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR747 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR747
  · have he : refine pS32 slotS32 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR748 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR748
  · have he : refine pS32 slotS32 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR749 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR749

theorem coverS32 : Cover (WeightedBound 8543) pS32 := by
  apply Cover.branch pS32 slotS32 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS32
  | some mv => exact kidsS32 mv

def pS33 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 10]
def slotS33 : Slot := (2, true)
def childS33 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, i.val, 23, 16, 24, 13, 24, 10]

theorem haltS33 : Cover (WeightedBound 8543) (refine pS33 slotS33 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS33 7 slotS33 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS33 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS33 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS33 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS33 slotS33 7 8543 hw)

theorem kidsS33 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS33 slotS33 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS33 slotS33 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR750 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR750
  · have he : refine pS33 slotS33 (some ⟨false, false, 1⟩) = pS34 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS34
  · have he : refine pS33 slotS33 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR775 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR775
  · have he : refine pS33 slotS33 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR776 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR776
  · have he : refine pS33 slotS33 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR777 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR777
  · have he : refine pS33 slotS33 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR778 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR778
  · have he : refine pS33 slotS33 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR779 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR779
  · have he : refine pS33 slotS33 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR780 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR780
  · have he : refine pS33 slotS33 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR781 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR781
  · have he : refine pS33 slotS33 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR782 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR782
  · have he : refine pS33 slotS33 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR783 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR783
  · have he : refine pS33 slotS33 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR784 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR784
  · have he : refine pS33 slotS33 (some ⟨true, false, 0⟩) = pS35 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS35
  · have he : refine pS33 slotS33 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR809 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR809
  · have he : refine pS33 slotS33 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR810 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR810
  · have he : refine pS33 slotS33 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR811 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR811
  · have he : refine pS33 slotS33 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR812 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR812
  · have he : refine pS33 slotS33 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR813 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR813
  · have he : refine pS33 slotS33 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR814 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR814
  · have he : refine pS33 slotS33 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR815 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR815
  · have he : refine pS33 slotS33 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR816 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR816
  · have he : refine pS33 slotS33 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR817 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR817
  · have he : refine pS33 slotS33 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR818 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR818
  · have he : refine pS33 slotS33 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR819 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR819

theorem coverS33 : Cover (WeightedBound 8543) pS33 := by
  apply Cover.branch pS33 slotS33 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS33
  | some mv => exact kidsS33 mv

def pS36 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 14]
def slotS36 : Slot := (4, false)
def childS36 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, i.val, 13, 24, 14]

theorem haltS36 : Cover (WeightedBound 8543) (refine pS36 slotS36 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS36 8 slotS36 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS36 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS36 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS36 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS36 slotS36 8 8543 hw)

theorem kidsS36 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS36 slotS36 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS36 slotS36 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR820 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR820
  · have he : refine pS36 slotS36 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR821 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR821
  · have he : refine pS36 slotS36 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR822 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR822
  · have he : refine pS36 slotS36 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR823 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR823
  · have he : refine pS36 slotS36 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR824 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR824
  · have he : refine pS36 slotS36 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR825 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR825
  · have he : refine pS36 slotS36 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR826 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR826
  · have he : refine pS36 slotS36 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR827 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR827
  · have he : refine pS36 slotS36 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR828 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR828
  · have he : refine pS36 slotS36 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR829 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR829
  · have he : refine pS36 slotS36 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR830 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR830
  · have he : refine pS36 slotS36 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR831 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR831
  · have he : refine pS36 slotS36 (some ⟨true, false, 0⟩) = pS37 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS37
  · have he : refine pS36 slotS36 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR856 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR856
  · have he : refine pS36 slotS36 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR857 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR857
  · have he : refine pS36 slotS36 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR858 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR858
  · have he : refine pS36 slotS36 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR859 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR859
  · have he : refine pS36 slotS36 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR860 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR860
  · have he : refine pS36 slotS36 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR861 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR861
  · have he : refine pS36 slotS36 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR862 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR862
  · have he : refine pS36 slotS36 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR863 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR863
  · have he : refine pS36 slotS36 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR864 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR864
  · have he : refine pS36 slotS36 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR865 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR865
  · have he : refine pS36 slotS36 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR866 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR866

theorem coverS36 : Cover (WeightedBound 8543) pS36 := by
  apply Cover.branch pS36 slotS36 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS36
  | some mv => exact kidsS36 mv

def pS38 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 18]
def slotS38 : Slot := (4, false)
def childS38 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, i.val, 13, 24, 18]

theorem haltS38 : Cover (WeightedBound 8543) (refine pS38 slotS38 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS38 9 slotS38 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS38 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS38 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS38 9 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS38 slotS38 9 8543 hw)

theorem kidsS38 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS38 slotS38 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS38 slotS38 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR867 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR867
  · have he : refine pS38 slotS38 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR868 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR868
  · have he : refine pS38 slotS38 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR869 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR869
  · have he : refine pS38 slotS38 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR870 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR870
  · have he : refine pS38 slotS38 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR871 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR871
  · have he : refine pS38 slotS38 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR872 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR872
  · have he : refine pS38 slotS38 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR873 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR873
  · have he : refine pS38 slotS38 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR874 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR874
  · have he : refine pS38 slotS38 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR875 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR875
  · have he : refine pS38 slotS38 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR876 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR876
  · have he : refine pS38 slotS38 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR877 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR877
  · have he : refine pS38 slotS38 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR878 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR878
  · have he : refine pS38 slotS38 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR879 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR879
  · have he : refine pS38 slotS38 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR880 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR880
  · have he : refine pS38 slotS38 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR881 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR881
  · have he : refine pS38 slotS38 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR882 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR882
  · have he : refine pS38 slotS38 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR883 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR883
  · have he : refine pS38 slotS38 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR884 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR884
  · have he : refine pS38 slotS38 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR885 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR885
  · have he : refine pS38 slotS38 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR886 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR886
  · have he : refine pS38 slotS38 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR887 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR887
  · have he : refine pS38 slotS38 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR888 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR888
  · have he : refine pS38 slotS38 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR889 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR889
  · have he : refine pS38 slotS38 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR890 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR890

theorem coverS38 : Cover (WeightedBound 8543) pS38 := by
  apply Cover.branch pS38 slotS38 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS38
  | some mv => exact kidsS38 mv

def pS39 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 22]
def slotS39 : Slot := (5, false)
def childS39 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, i.val, 22]

theorem haltS39 : Cover (WeightedBound 8543) (refine pS39 slotS39 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS39 8 slotS39 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS39 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS39 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS39 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS39 slotS39 8 8543 hw)

theorem kidsS39 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS39 slotS39 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS39 slotS39 (some ⟨false, false, 0⟩) = pS40 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS40
  · have he : refine pS39 slotS39 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR915 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR915
  · have he : refine pS39 slotS39 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR916 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR916
  · have he : refine pS39 slotS39 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR917 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR917
  · have he : refine pS39 slotS39 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR918 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR918
  · have he : refine pS39 slotS39 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR919 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR919
  · have he : refine pS39 slotS39 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR920 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR920
  · have he : refine pS39 slotS39 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR921 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR921
  · have he : refine pS39 slotS39 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR922 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR922
  · have he : refine pS39 slotS39 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR923 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR923
  · have he : refine pS39 slotS39 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR924 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR924
  · have he : refine pS39 slotS39 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR925 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR925
  · have he : refine pS39 slotS39 (some ⟨true, false, 0⟩) = pS41 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS41
  · have he : refine pS39 slotS39 (some ⟨true, false, 1⟩) = pS42 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS42
  · have he : refine pS39 slotS39 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR974 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR974
  · have he : refine pS39 slotS39 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR975 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR975
  · have he : refine pS39 slotS39 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR976 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR976
  · have he : refine pS39 slotS39 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR977 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR977
  · have he : refine pS39 slotS39 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR978 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR978
  · have he : refine pS39 slotS39 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR979 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR979
  · have he : refine pS39 slotS39 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR980 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR980
  · have he : refine pS39 slotS39 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR981 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR981
  · have he : refine pS39 slotS39 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR982 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR982
  · have he : refine pS39 slotS39 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR983 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR983

theorem coverS39 : Cover (WeightedBound 8543) pS39 := by
  apply Cover.branch pS39 slotS39 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS39
  | some mv => exact kidsS39 mv

def pS43 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 15]
def slotS43 : Slot := (5, false)
def childS43 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, i.val, 15]

theorem haltS43 : Cover (WeightedBound 8543) (refine pS43 slotS43 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS43 8 slotS43 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS43 8 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS43 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS43 8 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS43 slotS43 8 8543 hw)

theorem kidsS43 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS43 slotS43 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS43 slotS43 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR987 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR987
  · have he : refine pS43 slotS43 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR988 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR988
  · have he : refine pS43 slotS43 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR989 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR989
  · have he : refine pS43 slotS43 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR990 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR990
  · have he : refine pS43 slotS43 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR991 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR991
  · have he : refine pS43 slotS43 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR992 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR992
  · have he : refine pS43 slotS43 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR993 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR993
  · have he : refine pS43 slotS43 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR994 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR994
  · have he : refine pS43 slotS43 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR995 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR995
  · have he : refine pS43 slotS43 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR996 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR996
  · have he : refine pS43 slotS43 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR997 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR997
  · have he : refine pS43 slotS43 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR998 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR998
  · have he : refine pS43 slotS43 (some ⟨true, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR999 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR999
  · have he : refine pS43 slotS43 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1000 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1000
  · have he : refine pS43 slotS43 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1001 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1001
  · have he : refine pS43 slotS43 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1002 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1002
  · have he : refine pS43 slotS43 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1003 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1003
  · have he : refine pS43 slotS43 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1004 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1004
  · have he : refine pS43 slotS43 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1005 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1005
  · have he : refine pS43 slotS43 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1006 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1006
  · have he : refine pS43 slotS43 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1007 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1007
  · have he : refine pS43 slotS43 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1008 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1008
  · have he : refine pS43 slotS43 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1009 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1009
  · have he : refine pS43 slotS43 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1010 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1010

theorem coverS43 : Cover (WeightedBound 8543) pS43 := by
  apply Cover.branch pS43 slotS43 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS43
  | some mv => exact kidsS43 mv

def pS44 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 19]
def slotS44 : Slot := (4, false)
def childS44 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, i.val, 13, 24, 19]

theorem haltS44 : Cover (WeightedBound 8543) (refine pS44 slotS44 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS44 7 slotS44 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS44 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS44 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS44 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS44 slotS44 7 8543 hw)

theorem kidsS44 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS44 slotS44 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS44 slotS44 (some ⟨false, false, 0⟩) = pS45 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS45
  · have he : refine pS44 slotS44 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1035 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1035
  · have he : refine pS44 slotS44 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1036 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1036
  · have he : refine pS44 slotS44 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1037 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1037
  · have he : refine pS44 slotS44 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1038 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1038
  · have he : refine pS44 slotS44 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1039 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1039
  · have he : refine pS44 slotS44 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1040 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1040
  · have he : refine pS44 slotS44 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1041 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1041
  · have he : refine pS44 slotS44 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1042 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1042
  · have he : refine pS44 slotS44 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1043 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1043
  · have he : refine pS44 slotS44 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1044 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1044
  · have he : refine pS44 slotS44 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1045 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1045
  · have he : refine pS44 slotS44 (some ⟨true, false, 0⟩) = pS46 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS46
  · have he : refine pS44 slotS44 (some ⟨true, false, 1⟩) = pS47 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS47
  · have he : refine pS44 slotS44 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1094 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1094
  · have he : refine pS44 slotS44 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1095 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1095
  · have he : refine pS44 slotS44 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1096 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1096
  · have he : refine pS44 slotS44 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1097 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1097
  · have he : refine pS44 slotS44 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1098 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1098
  · have he : refine pS44 slotS44 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1099 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1099
  · have he : refine pS44 slotS44 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1100 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1100
  · have he : refine pS44 slotS44 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1101 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1101
  · have he : refine pS44 slotS44 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1102 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1102
  · have he : refine pS44 slotS44 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1103 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1103

theorem coverS44 : Cover (WeightedBound 8543) pS44 := by
  apply Cover.branch pS44 slotS44 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS44
  | some mv => exact kidsS44 mv

def pS48 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 23]
def slotS48 : Slot := (5, false)
def childS48 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, i.val, 23]

theorem haltS48 : Cover (WeightedBound 8543) (refine pS48 slotS48 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS48 7 slotS48 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS48 7 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS48 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS48 7 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS48 slotS48 7 8543 hw)

theorem kidsS48 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS48 slotS48 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS48 slotS48 (some ⟨false, false, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1104 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1104
  · have he : refine pS48 slotS48 (some ⟨false, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1105 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1105
  · have he : refine pS48 slotS48 (some ⟨false, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1106 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1106
  · have he : refine pS48 slotS48 (some ⟨false, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1107 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1107
  · have he : refine pS48 slotS48 (some ⟨false, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1108 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1108
  · have he : refine pS48 slotS48 (some ⟨false, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1109 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1109
  · have he : refine pS48 slotS48 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1110 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1110
  · have he : refine pS48 slotS48 (some ⟨false, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1111 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1111
  · have he : refine pS48 slotS48 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1112 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1112
  · have he : refine pS48 slotS48 (some ⟨false, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1113 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1113
  · have he : refine pS48 slotS48 (some ⟨false, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1114 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1114
  · have he : refine pS48 slotS48 (some ⟨false, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1115 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1115
  · have he : refine pS48 slotS48 (some ⟨true, false, 0⟩) = pS49 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS49
  · have he : refine pS48 slotS48 (some ⟨true, false, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1140 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1140
  · have he : refine pS48 slotS48 (some ⟨true, false, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1141 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1141
  · have he : refine pS48 slotS48 (some ⟨true, false, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1142 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1142
  · have he : refine pS48 slotS48 (some ⟨true, false, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1143 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1143
  · have he : refine pS48 slotS48 (some ⟨true, false, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1144 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1144
  · have he : refine pS48 slotS48 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR1145 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1145
  · have he : refine pS48 slotS48 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR1146 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1146
  · have he : refine pS48 slotS48 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR1147 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1147
  · have he : refine pS48 slotS48 (some ⟨true, true, 3⟩) = BB6.Agent3D0RF1Ordinary.pR1148 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1148
  · have he : refine pS48 slotS48 (some ⟨true, true, 4⟩) = BB6.Agent3D0RF1Ordinary.pR1149 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1149
  · have he : refine pS48 slotS48 (some ⟨true, true, 5⟩) = BB6.Agent3D0RF1Ordinary.pR1150 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR1150

theorem coverS48 : Cover (WeightedBound 8543) pS48 := by
  apply Cover.branch pS48 slotS48 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS48
  | some mv => exact kidsS48 mv

def pS0 : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 24]
def slotS0 : Slot := (5, true)
def childS0 (i : Fin 24) : PartialMachine := fromCodes [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, i.val]

theorem haltS0 : Cover (WeightedBound 8543) (refine pS0 slotS0 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 8543 pS0 6 slotS0 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun pS0 6 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slotS0 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 8543 pS0 6 c (by decide +kernel) hr
      (by simpa only [hs] using hu)
      (by simpa only [hs] using weightOK_sound pS0 slotS0 6 8543 hw)

theorem kidsS0 (mv : Move) :
    Cover (WeightedBound 8543) (refine pS0 slotS0 (some mv)) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q
  · have he : refine pS0 slotS0 (some ⟨false, false, 0⟩) = pS1 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS1
  · have he : refine pS0 slotS0 (some ⟨false, false, 1⟩) = pS3 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS3
  · have he : refine pS0 slotS0 (some ⟨false, false, 2⟩) = pS4 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS4
  · have he : refine pS0 slotS0 (some ⟨false, false, 3⟩) = pS7 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS7
  · have he : refine pS0 slotS0 (some ⟨false, false, 4⟩) = pS10 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS10
  · have he : refine pS0 slotS0 (some ⟨false, false, 5⟩) = pS11 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS11
  · have he : refine pS0 slotS0 (some ⟨false, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR259 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR259
  · have he : refine pS0 slotS0 (some ⟨false, true, 1⟩) = pS12 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS12
  · have he : refine pS0 slotS0 (some ⟨false, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR422 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR422
  · have he : refine pS0 slotS0 (some ⟨false, true, 3⟩) = pS19 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS19
  · have he : refine pS0 slotS0 (some ⟨false, true, 4⟩) = pS22 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS22
  · have he : refine pS0 slotS0 (some ⟨false, true, 5⟩) = pS25 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS25
  · have he : refine pS0 slotS0 (some ⟨true, false, 0⟩) = pS28 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS28
  · have he : refine pS0 slotS0 (some ⟨true, false, 1⟩) = pS32 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS32
  · have he : refine pS0 slotS0 (some ⟨true, false, 2⟩) = pS33 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS33
  · have he : refine pS0 slotS0 (some ⟨true, false, 3⟩) = pS36 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS36
  · have he : refine pS0 slotS0 (some ⟨true, false, 4⟩) = pS38 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS38
  · have he : refine pS0 slotS0 (some ⟨true, false, 5⟩) = pS39 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS39
  · have he : refine pS0 slotS0 (some ⟨true, true, 0⟩) = BB6.Agent3D0RF1Ordinary.pR984 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR984
  · have he : refine pS0 slotS0 (some ⟨true, true, 1⟩) = BB6.Agent3D0RF1Ordinary.pR985 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR985
  · have he : refine pS0 slotS0 (some ⟨true, true, 2⟩) = BB6.Agent3D0RF1Ordinary.pR986 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact BB6.Agent3D0RF1Ordinary.coverR986
  · have he : refine pS0 slotS0 (some ⟨true, true, 3⟩) = pS43 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS43
  · have he : refine pS0 slotS0 (some ⟨true, true, 4⟩) = pS44 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS44
  · have he : refine pS0 slotS0 (some ⟨true, true, 5⟩) = pS48 := by
      apply tableOK_sound
      decide +kernel
    rw [he]
    exact coverS48

theorem coverS0 : Cover (WeightedBound 8543) pS0 := by
  apply Cover.branch pS0 slotS0 (by decide +kernel)
  intro t _
  cases t with
  | none => exact haltS0
  | some mv => exact kidsS0 mv

def parent : PartialMachine := pS0
theorem parent_cover : Cover (WeightedBound 8543) parent := by
  exact coverS0

#print axioms parent_cover
end BB6.Agent3D0RF1Aggregate
