import F368Packed302Group00
import F368Packed302Group01
import F368Packed302Group02
import F368Packed302Group03
import F368Packed302Group04
import F368Packed302Group05
import F368Packed302Group06
import F368Packed302Group07
import F368Packed302Group08
import F368Packed302Group09
import F368Packed302Group10
import F368Packed302Group11
import F368Packed302Group12
import F368Packed302Group13
import F368Packed302Group14
import F368Packed302Group15
import F368Packed302Group16
import F368Packed302Group17
import F368Packed302Group18
import F368Packed302Group19
import F368Packed302Group20
import F368Packed302Group21
import F368Packed302Group22
import F368Packed302Group23
import F368Packed302Group24
import F368Packed302Group25
import F368Packed302Group26
import F368Packed302Group27
import F368Packed302Group28
namespace F368.Grammar.RunPacked
open F368.IndexedRows
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def chunks302 : List (List Nat) := [rows00,rows01,rows02,rows03,rows04,rows05,rows06,rows07,rows08,rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]

theorem chunks302_checked : checkChunks roster302 row302 0 chunks302 = true := by
  change (checkSlice roster302 row302 0 rows00 && checkChunks roster302 row302 (0+rows00.length) [rows01,rows02,rows03,rows04,rows05,rows06,rows07,rows08,rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group00_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 16 rows01 && checkChunks roster302 row302 (16+rows01.length) [rows02,rows03,rows04,rows05,rows06,rows07,rows08,rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group01_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 32 rows02 && checkChunks roster302 row302 (32+rows02.length) [rows03,rows04,rows05,rows06,rows07,rows08,rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group02_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 48 rows03 && checkChunks roster302 row302 (48+rows03.length) [rows04,rows05,rows06,rows07,rows08,rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group03_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 64 rows04 && checkChunks roster302 row302 (64+rows04.length) [rows05,rows06,rows07,rows08,rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group04_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 80 rows05 && checkChunks roster302 row302 (80+rows05.length) [rows06,rows07,rows08,rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group05_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 96 rows06 && checkChunks roster302 row302 (96+rows06.length) [rows07,rows08,rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group06_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 112 rows07 && checkChunks roster302 row302 (112+rows07.length) [rows08,rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group07_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 128 rows08 && checkChunks roster302 row302 (128+rows08.length) [rows09,rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group08_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 144 rows09 && checkChunks roster302 row302 (144+rows09.length) [rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group09_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 160 rows10 && checkChunks roster302 row302 (160+rows10.length) [rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group10_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 176 rows11 && checkChunks roster302 row302 (176+rows11.length) [rows12,rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group11_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 192 rows12 && checkChunks roster302 row302 (192+rows12.length) [rows13,rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group12_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 208 rows13 && checkChunks roster302 row302 (208+rows13.length) [rows14,rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group13_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 224 rows14 && checkChunks roster302 row302 (224+rows14.length) [rows15,rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group14_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 240 rows15 && checkChunks roster302 row302 (240+rows15.length) [rows16,rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group15_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 256 rows16 && checkChunks roster302 row302 (256+rows16.length) [rows17,rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group16_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 272 rows17 && checkChunks roster302 row302 (272+rows17.length) [rows18,rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group17_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 288 rows18 && checkChunks roster302 row302 (288+rows18.length) [rows19,rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group18_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 304 rows19 && checkChunks roster302 row302 (304+rows19.length) [rows20,rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group19_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 320 rows20 && checkChunks roster302 row302 (320+rows20.length) [rows21,rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group20_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 336 rows21 && checkChunks roster302 row302 (336+rows21.length) [rows22,rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group21_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 352 rows22 && checkChunks roster302 row302 (352+rows22.length) [rows23,rows24,rows25,rows26,rows27,rows28]) = true
  rw [group22_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 368 rows23 && checkChunks roster302 row302 (368+rows23.length) [rows24,rows25,rows26,rows27,rows28]) = true
  rw [group23_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 384 rows24 && checkChunks roster302 row302 (384+rows24.length) [rows25,rows26,rows27,rows28]) = true
  rw [group24_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 400 rows25 && checkChunks roster302 row302 (400+rows25.length) [rows26,rows27,rows28]) = true
  rw [group25_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 416 rows26 && checkChunks roster302 row302 (416+rows26.length) [rows27,rows28]) = true
  rw [group26_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 432 rows27 && checkChunks roster302 row302 (432+rows27.length) [rows28]) = true
  rw [group27_checked]
  simp only [Bool.true_and]
  change (checkSlice roster302 row302 448 rows28 && checkChunks roster302 row302 (448+rows28.length) []) = true
  rw [group28_checked]
  simp only [Bool.true_and]
  rfl

theorem chunks302_size : roster302.size = chunks302.flatten.length := by decide +kernel

theorem packed302_safe (s : RW) (hs : s ∈ roster302.toList) :
    F368.BoundedExcursion.RowSafe roster302.toList packedRule 302 s := by
  obtain ⟨c,hc⟩ := checkChunks_sound roster302 row302 chunks302 chunks302_checked chunks302_size s hs
  exact row302_safe hc

theorem packed302_first_pending (s : RW) (hs : s ∈ roster302.toList) :
    firstPendingOK s = true := by
  obtain ⟨c,hc⟩ := checkChunks_sound roster302 row302 chunks302 chunks302_checked chunks302_size s hs
  exact (Bool.and_eq_true.mp hc).1

#print axioms packed302_safe
#print axioms packed302_first_pending
end F368.Grammar.RunPacked
