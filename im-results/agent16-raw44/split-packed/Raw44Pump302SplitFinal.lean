import Raw44Pump302SplitPart0
import Raw44Pump302SplitPart16
import Raw44Pump302SplitPart32
import Raw44Pump302SplitPart48
import Raw44Pump302SplitPart64
import Raw44Pump302SplitPart80
import Raw44Pump302SplitPart96
import Raw44Pump302SplitPart112
import Raw44Pump302SplitPart128
import Raw44Pump302SplitPart144
import Raw44Pump302SplitPart160
import Raw44Pump302SplitPart176
import Raw44Pump302SplitPart192
import Raw44Pump302SplitPart208
import Raw44Pump302SplitPart224
import Raw44Pump302SplitPart240
import Raw44Pump302SplitPart256
import Raw44Pump302SplitPart272
import Raw44Pump302SplitPart288
import Raw44Pump302SplitPart304
import Raw44Pump302SplitPart320
import Raw44Pump302SplitPart336
import Raw44Pump302SplitPart352
import Raw44Pump302SplitPart368
import Raw44Pump302SplitPart384
import Raw44Pump302SplitPart400
import Raw44Pump302SplitPart416
import Raw44Pump302SplitPart432
import Raw44Pump302SplitPart448
import Raw44Pump302SplitPart464
import Raw44Pump302SplitPart480
import Raw44Pump302SplitPart496
import Raw44Pump302SplitPart512
import Raw44Pump302SplitPart528
import Raw44Pump302SplitPart544
import Raw44Pump302SplitPart560
import Raw44Pump302SplitPart576
import Raw44Pump302SplitPart592
import Raw44Pump302SplitPart608
import Raw44Pump302SplitPart624
import Raw44Pump302SplitPart640
import Raw44Pump302SplitPart656
import Raw44Pump302SplitPart672
import Raw44Pump302SplitPart688
import Raw44Pump302SplitPart704
import Raw44Pump302SplitPart720
import Raw44Pump302SplitPart736
import Raw44Pump302SplitPart752
import Raw44Pump302SplitPart768
import Raw44Pump302SplitPart784
import Raw44Pump302SplitPart800
import Raw44Pump302SplitPart816
import Raw44Pump302SplitPart832
import Raw44Pump302SplitPart848
import Raw44Pump302SplitPart864
import Raw44Pump302SplitPart880
import Raw44Pump302SplitPart896
import Raw44Pump302SplitEntry0
import Raw44Pump302SplitEntry12
import Raw44Pump302SplitEntry24
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem entry : run0 table 3022 ⟨0,[],[]⟩ = some (z0.eval 0) := by
  exact (join0 ep0 (join0 ep12 ep24))

theorem finalNorm : z904.norm = (z0.grow 1).norm := by decide +kernel

theorem transfer (n : Nat) : run0 table (51480*n+42719) (z0.eval n) = some (z0.eval (n+1)) := by
  have h : run0 table (51480*n+42719) (z0.eval n) = some (z904.eval n) :=
    (affineJoin (affineJoin (affineJoin (affineJoin (affineJoin (part0 n) (affineJoin (part16 n) (part32 n))) (affineJoin (affineJoin (part48 n) (part64 n)) (affineJoin (part80 n) (part96 n)))) (affineJoin (affineJoin (part112 n) (affineJoin (part128 n) (part144 n))) (affineJoin (affineJoin (part160 n) (part176 n)) (affineJoin (part192 n) (part208 n))))) (affineJoin (affineJoin (affineJoin (part224 n) (affineJoin (part240 n) (part256 n))) (affineJoin (affineJoin (part272 n) (part288 n)) (affineJoin (part304 n) (part320 n)))) (affineJoin (affineJoin (part336 n) (affineJoin (part352 n) (part368 n))) (affineJoin (affineJoin (part384 n) (part400 n)) (affineJoin (part416 n) (part432 n)))))) (affineJoin (affineJoin (affineJoin (affineJoin (part448 n) (affineJoin (part464 n) (part480 n))) (affineJoin (affineJoin (part496 n) (part512 n)) (affineJoin (part528 n) (part544 n)))) (affineJoin (affineJoin (part560 n) (affineJoin (part576 n) (part592 n))) (affineJoin (affineJoin (part608 n) (part624 n)) (affineJoin (part640 n) (part656 n))))) (affineJoin (affineJoin (affineJoin (part672 n) (affineJoin (part688 n) (part704 n))) (affineJoin (affineJoin (part720 n) (part736 n)) (affineJoin (part752 n) (part768 n)))) (affineJoin (affineJoin (affineJoin (part784 n) (part800 n)) (affineJoin (part816 n) (part832 n))) (affineJoin (affineJoin (part848 n) (part864 n)) (affineJoin (part880 n) (part896 n)))))))
  have hn := congrArg (fun z : PZ => z.eval n) finalNorm
  rw [PZ.norm_sound,PZ.norm_sound,PZ.grow_sound] at hn
  rw [hn] at h
  simpa only [Nat.add_comm 1 n] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => z0.eval n) 3022 (fun n => 51480*n+42719) entry (by intro n; omega) transfer m hm

#print axioms never

end BB6Coverage.Agent16.Raw44Pump302Split
