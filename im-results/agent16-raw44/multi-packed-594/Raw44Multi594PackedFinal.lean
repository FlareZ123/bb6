import Raw44Multi594PackedDecFinal
import Raw44Multi594PackedZeroFinal
import Raw44Multi594PackedResetFinal
import Raw44Multi594PackedEntryPart0
import Raw44Multi594PackedEntryPart16
import Raw44Multi594PackedEntryPart32
import Raw44Multi594PackedEntryPart48
import Raw44Multi594PackedEntryPart64
import Raw44Multi594PackedEntryPart80
import Raw44Multi594PackedEntryPart96
import Raw44Multi594PackedEntryPart112
import Raw44Multi594PackedEntryPart128
import Raw44Multi594PackedEntryPart144
import Raw44Multi594PackedEntryPart160
import Raw44Multi594PackedEntryPart176
import Raw44Multi594PackedEntryPart192
import Raw44Multi594PackedEntryPart208
import Raw44Multi594PackedEntryPart224
import Raw44Multi594PackedEntryPart240
import Raw44Multi594PackedEntryPart256
import Raw44Multi594PackedEntryPart272
import Raw44Multi594PackedEntryPart288
import Raw44Multi594PackedEntryPart304
import Raw44Multi594PackedEntryPart320
import Raw44Multi594PackedEntryPart336
import Raw44Multi594PackedEntryPart352
import Raw44Multi594PackedEntryPart368
import Raw44Multi594PackedEntryPart384
import Raw44Multi594PackedEntryPart400
import Raw44Multi594PackedEntryPart416
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi

theorem entry : run0 table 42703 ⟨0,[],[]⟩ = some (F 26 2 10 2) := by
  have h : run0 table 42703 ez0 = some ez428 := (join0 (join0 (join0 (join0 entryPart0 (join0 entryPart16 entryPart32)) (join0 entryPart48 (join0 entryPart64 entryPart80))) (join0 (join0 entryPart96 (join0 entryPart112 entryPart128)) (join0 (join0 entryPart144 entryPart160) (join0 entryPart176 entryPart192)))) (join0 (join0 (join0 entryPart208 (join0 entryPart224 entryPart240)) (join0 (join0 entryPart256 entryPart272) (join0 entryPart288 entryPart304))) (join0 (join0 entryPart320 (join0 entryPart336 entryPart352)) (join0 (join0 entryPart368 entryPart384) (join0 entryPart400 entryPart416)))))
  have he : ez428 = F 26 2 10 2 := by decide +kernel
  rw [he] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6Coverage.Agent16.CounterInvariant.never table F G 42703 26 2 10 2 entry dec zero reset m hm

#print axioms never

end BB6Coverage.Agent16.Raw44Multi594Packed
