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

theorem chunks302_checked : checkChunks roster302 row302 0 chunks302 = true :=
  checkChunks_cons group00_checked (checkChunks_cons group01_checked (checkChunks_cons group02_checked (checkChunks_cons group03_checked (checkChunks_cons group04_checked (checkChunks_cons group05_checked (checkChunks_cons group06_checked (checkChunks_cons group07_checked (checkChunks_cons group08_checked (checkChunks_cons group09_checked (checkChunks_cons group10_checked (checkChunks_cons group11_checked (checkChunks_cons group12_checked (checkChunks_cons group13_checked (checkChunks_cons group14_checked (checkChunks_cons group15_checked (checkChunks_cons group16_checked (checkChunks_cons group17_checked (checkChunks_cons group18_checked (checkChunks_cons group19_checked (checkChunks_cons group20_checked (checkChunks_cons group21_checked (checkChunks_cons group22_checked (checkChunks_cons group23_checked (checkChunks_cons group24_checked (checkChunks_cons group25_checked (checkChunks_cons group26_checked (checkChunks_cons group27_checked (checkChunks_cons group28_checked (rfl)))))))))))))))))))))))))))))

theorem chunks302_size : roster302.size = chunks302.flatten.length := by decide +kernel

theorem packed302_safe (s : RW) (hs : s ∈ roster302.toList) :
    F368.BoundedExcursion.RowSafe roster302.toList packedRule 302 s := by
  obtain ⟨c,hc⟩ := checkChunks_sound roster302 row302 chunks302 chunks302_checked chunks302_size s hs
  exact row302_safe hc

theorem packed302_first_pending (s : RW) (hs : s ∈ roster302.toList) :
    firstPendingOK s = true := by
  obtain ⟨c,hc⟩ := checkChunks_sound roster302 row302 chunks302 chunks302_checked chunks302_size s hs
  simp only [row302, Bool.and_eq_true] at hc
  exact hc.1

#print axioms packed302_safe
#print axioms packed302_first_pending
end F368.Grammar.RunPacked
