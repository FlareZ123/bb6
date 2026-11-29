import Raw140SecondB
import Raw140BMarkerWord
import Raw140BMarkerCover
import Raw140BMarkerOuter
import Raw140ACEntry

open BB6BlockFAR Raw140Orbit Raw140Double (Reach)
open Raw140SiblingBSeed Raw140BMarkerLow Raw140DoubleOnes
open Raw140BMarkerWord Raw140BMarkerCover Raw140BMarkerOuter
open Raw140ACEntry Raw140SecondB Raw140CDWord Raw140VariantTransfer Raw140ERSuffix

namespace Raw140SecondBReturn

/-- One zero/zero B-word pair. -/
private theorem pair00 (p q k : Nat) (W : List Nat) (s : Raw140Double.Tail) :
    Reach base
      (Raw140BMarkerWord.K p q (k + 3) (0 :: 0 :: W) s [])
      (Raw140BMarkerWord.K (p + 6) (q + 3) k
        (W ++ Raw140BMarkerWord.extraToken s) (Raw140Double.rho s) []) := by
  exact Raw140BMarkerWord.pair 0 0 p q k W s []

/--
The 20-zero suffix in secondB is consumed by ten explicit B-word pairs.
The carry at s62542 leaves one zero token, with the tail at s62542.
-/
private theorem drain20 :
    Reach base
      (Raw140BMarkerWord.K 49 0 284 (List.replicate 20 0) .s64 [])
      (Raw140BMarkerWord.K 109 30 254 [0] .s62542 []) := by
  have h1 :
      Reach base
        (Raw140BMarkerWord.K 49 0 284 (List.replicate 20 0) .s64 [])
        (Raw140BMarkerWord.K 55 3 281 (List.replicate 18 0) .s6221 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 49 0 281 (List.replicate 18 0) .s64)
  have h2 :
      Reach base
        (Raw140BMarkerWord.K 55 3 281 (List.replicate 18 0) .s6221 [])
        (Raw140BMarkerWord.K 61 6 278 (List.replicate 16 0) .s6421 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 55 3 278 (List.replicate 16 0) .s6221)
  have h3 :
      Reach base
        (Raw140BMarkerWord.K 61 6 278 (List.replicate 16 0) .s6421 [])
        (Raw140BMarkerWord.K 67 9 275 (List.replicate 14 0) .s6405 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 61 6 275 (List.replicate 14 0) .s6421)
  have h4 :
      Reach base
        (Raw140BMarkerWord.K 67 9 275 (List.replicate 14 0) .s6405 [])
        (Raw140BMarkerWord.K 73 12 272 (List.replicate 12 0) .s62542 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 67 9 272 (List.replicate 12 0) .s6405)
  have h5 :
      Reach base
        (Raw140BMarkerWord.K 73 12 272 (List.replicate 12 0) .s62542 [])
        (Raw140BMarkerWord.K 79 15 269 (List.replicate 10 0 ++ [0]) .s62 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 73 12 269 (List.replicate 10 0) .s62542)
  have h6 :
      Reach base
        (Raw140BMarkerWord.K 79 15 269 (List.replicate 10 0 ++ [0]) .s62 [])
        (Raw140BMarkerWord.K 85 18 266 (List.replicate 8 0 ++ [0]) .s64 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 79 15 266 (List.replicate 8 0 ++ [0]) .s62)
  have h7 :
      Reach base
        (Raw140BMarkerWord.K 85 18 266 (List.replicate 8 0 ++ [0]) .s64 [])
        (Raw140BMarkerWord.K 91 21 263 (List.replicate 6 0 ++ [0]) .s6221 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 85 18 263 (List.replicate 6 0 ++ [0]) .s64)
  have h8 :
      Reach base
        (Raw140BMarkerWord.K 91 21 263 (List.replicate 6 0 ++ [0]) .s6221 [])
        (Raw140BMarkerWord.K 97 24 260 (List.replicate 4 0 ++ [0]) .s6421 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 91 21 260 (List.replicate 4 0 ++ [0]) .s6221)
  have h9 :
      Reach base
        (Raw140BMarkerWord.K 97 24 260 (List.replicate 4 0 ++ [0]) .s6421 [])
        (Raw140BMarkerWord.K 103 27 257 (List.replicate 2 0 ++ [0]) .s6405 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 97 24 257 (List.replicate 2 0 ++ [0]) .s6421)
  have h10 :
      Reach base
        (Raw140BMarkerWord.K 103 27 257 (List.replicate 2 0 ++ [0]) .s6405 [])
        (Raw140BMarkerWord.K 109 30 254 [0] .s62542 []) := by
    simpa [Raw140BMarkerWord.extraToken, Raw140Double.carry, Raw140Double.rho,
      List.replicate_succ] using
      (pair00 103 27 254 [0] .s6405)
  exact Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans h4
    (Reach.trans h5 (Reach.trans h6 (Reach.trans h7 (Reach.trans h8
      (Reach.trans h9 h10)))))))

/--
A high B-word seed with twenty 644 tokens returns through the low 215
frontier to a concrete A-state. This is the common base-machine
continuation used by both M43 and M74.
-/
private theorem secondB_to_A_base :
    Reach base
      (Raw140BMarkerWord.K 49 0 284 (List.replicate 20 0) .s64 [])
      (Raw140ACEntry.A 570 114
        (Raw140ERSuffix.trip115 41 ++ Raw140ERSuffix.tailWord .t542)) := by
  have hDrain := drain20
  have hLow :
      Reach base
        (Raw140BMarkerWord.K 109 30 254 [0] .s62542 [])
        (Raw140BMarkerCover.frontier 109 30 254 1 .s62542 []) := by
    simpa [Raw140BMarkerWord.K, Raw140BMarkerWord.suffix, Raw140BMarkerWord.enc,
      Raw140BMarkerWord.tokens, Raw140BMarker.K, Raw140SiblingBSeed.counter,
      Raw140CDWord.trips, Raw140CDWord.word, Raw140VariantTransfer.word,
      Raw140VariantTransfer.trips] using
      (Raw140BMarkerCover.low 109 30 254 1 .s62542 []
        (by omega) (by omega) (by omega))
  have hIter :
      Raw140DoubleOnes.iterate 246 0 Raw140ERSuffix.Tail.t542 =
        (41, Raw140ERSuffix.Tail.t542) := by
    decide
  have hOuter :
      Reach base
        (Raw140BMarkerCover.frontier 109 30 254 1 .s62542 [])
        (Raw140ACEntry.A 570 114
          (Raw140ERSuffix.trip115 41 ++ Raw140ERSuffix.tailWord .t542)) := by
    simpa [Raw140BMarkerCover.frontier, Raw140BMarkerCover.lowA,
      Raw140BMarkerCover.lowB, Raw140BMarkerCover.lowJ,
      Raw140BMarkerCover.lowTail, Raw140BMarkerLowReturn.ER,
      Raw140ACEntry.A, Raw140Orbit.U, hIter] using
      (Raw140BMarkerOuter.outer215 36 114 246 (by decide))
  exact Reach.trans hDrain (Reach.trans hLow hOuter)

/-- The M43 blank-tape orbit reaches the common high A-state. -/
theorem secondB43_to_A :
    Reach Raw140VariantTransfer.M43 primBlank
      (Raw140ACEntry.A 570 114
        (Raw140ERSuffix.trip115 41 ++ Raw140ERSuffix.tailWord .t542)) := by
  have hStart :
      Reach Raw140VariantTransfer.M43 Raw140SecondB.secondB
        (Raw140BMarkerWord.K 49 0 284 (List.replicate 20 0) .s64 []) := by
    simpa [Raw140SecondB.secondB, Raw140BMarkerWord.suffix,
      Raw140BMarkerWord.enc, Raw140BMarkerWord.tokens,
      Raw140CDWord.trips, Raw140CDWord.word, Raw140VariantTransfer.word,
      Raw140VariantTransfer.trips] using
      (Raw140BMarkerWord.start43 24 284 (List.replicate 20 0) .s64 [])
  exact Reach.trans Raw140SecondB.secondB43
    (Reach.trans hStart (Reach.ext (fill_extends _ _) secondB_to_A_base))

/-- The M74 blank-tape orbit reaches the same common high A-state. -/
theorem secondB74_to_A :
    Reach Raw140VariantTransfer.M74 primBlank
      (Raw140ACEntry.A 570 114
        (Raw140ERSuffix.trip115 41 ++ Raw140ERSuffix.tailWord .t542)) := by
  have hStart :
      Reach Raw140VariantTransfer.M74 Raw140SecondB.secondB
        (Raw140BMarkerWord.K 49 0 284 (List.replicate 20 0) .s64 []) := by
    simpa [Raw140SecondB.secondB, Raw140BMarkerWord.suffix,
      Raw140BMarkerWord.enc, Raw140BMarkerWord.tokens,
      Raw140CDWord.trips, Raw140CDWord.word, Raw140VariantTransfer.word,
      Raw140VariantTransfer.trips] using
      (Raw140BMarkerWord.start74 24 284 (List.replicate 20 0) .s64 [])
  exact Reach.trans Raw140SecondB.secondB74
    (Reach.trans hStart (Reach.ext (fill_extends _ _) secondB_to_A_base))

end Raw140SecondBReturn
