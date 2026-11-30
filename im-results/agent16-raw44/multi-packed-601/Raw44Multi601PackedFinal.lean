import Raw44Multi601PackedDecFinal
import Raw44Multi601PackedZeroFinal
import Raw44Multi601PackedResetFinal
import Raw44Multi601PackedEntryPart0
import Raw44Multi601PackedEntryPart16
import Raw44Multi601PackedEntryPart32
import Raw44Multi601PackedEntryPart48
import Raw44Multi601PackedEntryPart64
import Raw44Multi601PackedEntryPart80
import Raw44Multi601PackedEntryPart96
import Raw44Multi601PackedEntryPart112
import Raw44Multi601PackedEntryPart128
import Raw44Multi601PackedEntryPart144
import Raw44Multi601PackedEntryPart160
import Raw44Multi601PackedEntryPart176
import Raw44Multi601PackedEntryPart192
import Raw44Multi601PackedEntryPart208
import Raw44Multi601PackedEntryPart224
import Raw44Multi601PackedEntryPart240
import Raw44Multi601PackedEntryPart256
import Raw44Multi601PackedEntryPart272
import Raw44Multi601PackedEntryPart288
import Raw44Multi601PackedEntryPart304
import Raw44Multi601PackedEntryPart320
import Raw44Multi601PackedEntryPart336
import Raw44Multi601PackedEntryPart352
import Raw44Multi601PackedEntryPart368
import Raw44Multi601PackedEntryPart384
import Raw44Multi601PackedEntryPart400
import Raw44Multi601PackedEntryPart416
import Raw44Multi601PackedEntryPart432
import Raw44Multi601PackedEntryPart448
import Raw44Multi601PackedEntryPart464
import Raw44Multi601PackedEntryPart480
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi

theorem entry : run0 table 48349 ⟨0,[],[]⟩ = some (F 26 2 10 2) := by
  have h : run0 table 48349 ez0 = some ez484 := (join0 (join0 (join0 (join0 entryPart0 (join0 entryPart16 entryPart32)) (join0 (join0 entryPart48 entryPart64) (join0 entryPart80 entryPart96))) (join0 (join0 (join0 entryPart112 entryPart128) (join0 entryPart144 entryPart160)) (join0 (join0 entryPart176 entryPart192) (join0 entryPart208 entryPart224)))) (join0 (join0 (join0 (join0 entryPart240 entryPart256) (join0 entryPart272 entryPart288)) (join0 (join0 entryPart304 entryPart320) (join0 entryPart336 entryPart352))) (join0 (join0 (join0 entryPart368 entryPart384) (join0 entryPart400 entryPart416)) (join0 (join0 entryPart432 entryPart448) (join0 entryPart464 entryPart480)))))
  have he : ez484 = F 26 2 10 2 := by decide +kernel
  rw [he] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6Coverage.Agent16.CounterInvariant.never table F G 48349 26 2 10 2 entry dec zero reset m hm

#print axioms never

end BB6Coverage.Agent16.Raw44Multi601Packed
