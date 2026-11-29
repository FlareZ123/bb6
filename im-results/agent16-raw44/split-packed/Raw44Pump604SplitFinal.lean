import Raw44Pump604SplitPart0
import Raw44Pump604SplitPart16
import Raw44Pump604SplitPart32
import Raw44Pump604SplitPart48
import Raw44Pump604SplitPart64
import Raw44Pump604SplitPart80
import Raw44Pump604SplitPart96
import Raw44Pump604SplitPart112
import Raw44Pump604SplitPart128
import Raw44Pump604SplitPart144
import Raw44Pump604SplitPart160
import Raw44Pump604SplitPart176
import Raw44Pump604SplitPart192
import Raw44Pump604SplitPart208
import Raw44Pump604SplitPart224
import Raw44Pump604SplitPart240
import Raw44Pump604SplitPart256
import Raw44Pump604SplitPart272
import Raw44Pump604SplitPart288
import Raw44Pump604SplitPart304
import Raw44Pump604SplitPart320
import Raw44Pump604SplitPart336
import Raw44Pump604SplitPart352
import Raw44Pump604SplitPart368
import Raw44Pump604SplitPart384
import Raw44Pump604SplitPart400
import Raw44Pump604SplitPart416
import Raw44Pump604SplitPart432
import Raw44Pump604SplitPart448
import Raw44Pump604SplitPart464
import Raw44Pump604SplitPart480
import Raw44Pump604SplitPart496
import Raw44Pump604SplitPart512
import Raw44Pump604SplitPart528
import Raw44Pump604SplitPart544
import Raw44Pump604SplitPart560
import Raw44Pump604SplitPart576
import Raw44Pump604SplitPart592
import Raw44Pump604SplitPart608
import Raw44Pump604SplitPart624
import Raw44Pump604SplitPart640
import Raw44Pump604SplitPart656
import Raw44Pump604SplitPart672
import Raw44Pump604SplitPart688
import Raw44Pump604SplitPart704
import Raw44Pump604SplitPart720
import Raw44Pump604SplitPart736
import Raw44Pump604SplitPart752
import Raw44Pump604SplitPart768
import Raw44Pump604SplitPart784
import Raw44Pump604SplitPart800
import Raw44Pump604SplitPart816
import Raw44Pump604SplitPart832
import Raw44Pump604SplitPart848
import Raw44Pump604SplitPart864
import Raw44Pump604SplitPart880
import Raw44Pump604SplitPart896
import Raw44Pump604SplitPart912
import Raw44Pump604SplitPart928
import Raw44Pump604SplitPart944
import Raw44Pump604SplitPart960
import Raw44Pump604SplitPart976
import Raw44Pump604SplitPart992
import Raw44Pump604SplitPart1008
import Raw44Pump604SplitPart1024
import Raw44Pump604SplitPart1040
import Raw44Pump604SplitPart1056
import Raw44Pump604SplitPart1072
import Raw44Pump604SplitPart1088
import Raw44Pump604SplitPart1104
import Raw44Pump604SplitPart1120
import Raw44Pump604SplitPart1136
import Raw44Pump604SplitPart1152
import Raw44Pump604SplitEntry0
import Raw44Pump604SplitEntry12
import Raw44Pump604SplitEntry24
import Raw44Pump604SplitEntry36
import Raw44Pump604SplitEntry48
import Raw44Pump604SplitEntry60
import Raw44Pump604SplitEntry72
import Raw44Pump604SplitEntry84
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem entry : run0 table 9063 ⟨0,[],[]⟩ = some (z0.eval 0) := by
  exact (join0 (join0 (join0 ep0 ep12) (join0 ep24 ep36)) (join0 (join0 ep48 ep60) (join0 ep72 ep84)))

theorem finalNorm : z1162.norm = (z0.grow 1).norm := by decide +kernel

theorem transfer (n : Nat) : run0 table (41160*n+46490) (z0.eval n) = some (z0.eval (n+1)) := by
  have h : run0 table (41160*n+46490) (z0.eval n) = some (z1162.eval n) :=
    (affineJoin (affineJoin (affineJoin (affineJoin (affineJoin (affineJoin (part0 n) (part16 n)) (affineJoin (part32 n) (part48 n))) (affineJoin (affineJoin (part64 n) (part80 n)) (affineJoin (part96 n) (affineJoin (part112 n) (part128 n))))) (affineJoin (affineJoin (affineJoin (part144 n) (part160 n)) (affineJoin (part176 n) (part192 n))) (affineJoin (affineJoin (part208 n) (part224 n)) (affineJoin (part240 n) (affineJoin (part256 n) (part272 n)))))) (affineJoin (affineJoin (affineJoin (affineJoin (part288 n) (part304 n)) (affineJoin (part320 n) (part336 n))) (affineJoin (affineJoin (part352 n) (part368 n)) (affineJoin (part384 n) (affineJoin (part400 n) (part416 n))))) (affineJoin (affineJoin (affineJoin (part432 n) (part448 n)) (affineJoin (part464 n) (part480 n))) (affineJoin (affineJoin (part496 n) (part512 n)) (affineJoin (part528 n) (affineJoin (part544 n) (part560 n))))))) (affineJoin (affineJoin (affineJoin (affineJoin (affineJoin (part576 n) (part592 n)) (affineJoin (part608 n) (part624 n))) (affineJoin (affineJoin (part640 n) (part656 n)) (affineJoin (part672 n) (affineJoin (part688 n) (part704 n))))) (affineJoin (affineJoin (affineJoin (part720 n) (part736 n)) (affineJoin (part752 n) (part768 n))) (affineJoin (affineJoin (part784 n) (part800 n)) (affineJoin (part816 n) (affineJoin (part832 n) (part848 n)))))) (affineJoin (affineJoin (affineJoin (affineJoin (part864 n) (part880 n)) (affineJoin (part896 n) (part912 n))) (affineJoin (affineJoin (part928 n) (part944 n)) (affineJoin (part960 n) (affineJoin (part976 n) (part992 n))))) (affineJoin (affineJoin (affineJoin (part1008 n) (part1024 n)) (affineJoin (part1040 n) (affineJoin (part1056 n) (part1072 n)))) (affineJoin (affineJoin (part1088 n) (part1104 n)) (affineJoin (part1120 n) (affineJoin (part1136 n) (part1152 n))))))))
  have hn := congrArg (fun z : PZ => z.eval n) finalNorm
  rw [PZ.norm_sound,PZ.norm_sound,PZ.grow_sound] at hn
  rw [hn] at h
  simpa only [Nat.add_comm 1 n] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => z0.eval n) 9063 (fun n => 41160*n+46490) entry (by intro n; omega) transfer m hm

#print axioms never

end BB6Coverage.Agent16.Raw44Pump604Split
