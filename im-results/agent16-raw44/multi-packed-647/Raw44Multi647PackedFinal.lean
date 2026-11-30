import Raw44Multi647PackedDecFinal
import Raw44Multi647PackedZeroFinal
import Raw44Multi647PackedResetFinal
import Raw44Multi647PackedEntryPart0
import Raw44Multi647PackedEntryPart16
import Raw44Multi647PackedEntryPart32
import Raw44Multi647PackedEntryPart48
import Raw44Multi647PackedEntryPart64
import Raw44Multi647PackedEntryPart80
import Raw44Multi647PackedEntryPart96
import Raw44Multi647PackedEntryPart112
import Raw44Multi647PackedEntryPart128
import Raw44Multi647PackedEntryPart144
import Raw44Multi647PackedEntryPart160
import Raw44Multi647PackedEntryPart176
import Raw44Multi647PackedEntryPart192
import Raw44Multi647PackedEntryPart208
import Raw44Multi647PackedEntryPart224
import Raw44Multi647PackedEntryPart240
import Raw44Multi647PackedEntryPart256
import Raw44Multi647PackedEntryPart272
import Raw44Multi647PackedEntryPart288
import Raw44Multi647PackedEntryPart304
import Raw44Multi647PackedEntryPart320
import Raw44Multi647PackedEntryPart336
import Raw44Multi647PackedEntryPart352
import Raw44Multi647PackedEntryPart368
import Raw44Multi647PackedEntryPart384
import Raw44Multi647PackedEntryPart400
import Raw44Multi647PackedEntryPart416
import Raw44Multi647PackedEntryPart432
import Raw44Multi647PackedEntryPart448
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi

theorem entry : run0 table 46231 ⟨0,[],[]⟩ = some (F 26 2 10 2) := by
  have h : run0 table 46231 ez0 = some ez463 := (join0 (join0 (join0 (join0 entryPart0 (join0 entryPart16 entryPart32)) (join0 (join0 entryPart48 entryPart64) (join0 entryPart80 entryPart96))) (join0 (join0 entryPart112 (join0 entryPart128 entryPart144)) (join0 (join0 entryPart160 entryPart176) (join0 entryPart192 entryPart208)))) (join0 (join0 (join0 entryPart224 (join0 entryPart240 entryPart256)) (join0 (join0 entryPart272 entryPart288) (join0 entryPart304 entryPart320))) (join0 (join0 (join0 entryPart336 entryPart352) (join0 entryPart368 entryPart384)) (join0 (join0 entryPart400 entryPart416) (join0 entryPart432 entryPart448)))))
  have he : ez463 = F 26 2 10 2 := by decide +kernel
  rw [he] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6Coverage.Agent16.CounterInvariant.never table F G 46231 26 2 10 2 entry dec zero reset m hm

#print axioms never

end BB6Coverage.Agent16.Raw44Multi647Packed
