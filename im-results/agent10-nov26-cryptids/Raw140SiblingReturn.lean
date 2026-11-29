import Raw140ACDrain
import Raw140BMarkerWord
import Raw140BMarkerCover
import Raw140MixedCD
import Raw140CDLow

namespace Raw140SiblingReturn
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer
open Raw140Double (Reach)
open Raw140CDConversion (F F_extend)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary
set_option linter.unusedSimpArgs false

def arank : Raw140ERSuffix.Tail → Nat
  | .t542 => 0 | .t152 => 1 | .t1121 => 2 | .t5215 => 3 | .t1155 => 4 | .t11511 => 5

def atail : Nat → Raw140ERSuffix.Tail
  | 0 => .t542 | 1 => .t152 | 2 => .t1121 | 3 => .t5215 | 4 => .t1155 | _ => .t11511

theorem arank_lt (s : Raw140ERSuffix.Tail) : arank s < 6 := by cases s <;> decide
theorem atail_arank (s : Raw140ERSuffix.Tail) : atail (arank s) = s := by cases s <;> rfl

def Aphase (k a b n : Nat) (s : Raw140ERSuffix.Tail) : Prim :=
  Raw140ACWord.K k (F a b) (Raw140ERExit.trip115 n ++ Raw140ERSuffix.tailWord s)

theorem pairAF (k a b n : Nat) (s : Raw140ERSuffix.Tail) :
    Reach base (Aphase (k+3) a b (n+2) s)
      (Aphase k (a+3) (b+6) (n+Raw140ERExit.extra s) (Raw140ERSuffix.rho s)) := by
  have h := Raw140ACWord.pairA k n (F a b) s
  have e := F_extend a b 3 6
  rw [Nat.add_comm 3 a] at e
  unfold Aphase
  rw [←e]
  exact h

theorem abalance (n : Nat) (s : Raw140ERSuffix.Tail) :
    6*(n+Raw140ERExit.extra s)+arank (Raw140ERSuffix.rho s)=6*(n+2)+arank s-11 := by
  cases s <;> simp [arank,Raw140ERExit.extra,Raw140ERSuffix.rho] <;> omega

theorem iterateA (j k a b n : Nat) (s : Raw140ERSuffix.Tail)
    (hz : j=0 ∨ 11*j<6*n+arank s) (hk : 3*j≤k) :
    Reach base (Aphase k a b n s)
      (Aphase (k-3*j) (a+3*j) (b+6*j) ((6*n+arank s-11*j)/6)
        (atail ((6*n+arank s-11*j)%6))) := by
  induction j generalizing k a b n s with
  | zero =>
    have hr := arank_lt s
    have hq : (6*n+arank s)/6=n := by omega
    have hm : (6*n+arank s)%6=arank s := by omega
    simpa [hq,hm,atail_arank] using Reach.refl base (Aphase k a b n s)
  | succ j ih =>
    have hr := arank_lt s
    have hn : n-2+2=n := by omega
    have hk' : k-3+3=k := by omega
    have h0 := pairAF (k-3) a b (n-2) s
    rw [hn,hk'] at h0
    have hbal := abalance (n-2) s
    rw [hn] at hbal
    have h1 := ih (k-3) (a+3) (b+6) (n-2+Raw140ERExit.extra s) (Raw140ERSuffix.rho s) (by omega) (by omega)
    have he : 6*(n-2+Raw140ERExit.extra s)+arank (Raw140ERSuffix.rho s)-11*j=6*n+arank s-11*(j+1) := by omega
    simpa only [he,show a+3+3*j=a+3*(j+1) by omega,show b+6+6*j=b+6*(j+1) by omega,
      show k-3-3*j=k-3*(j+1) by omega] using Reach.trans h0 h1

def secondA : Prim := Raw140ACEntry.A 570 114
  (Raw140ERExit.trip115 41 ++ Raw140ERSuffix.tailWord .t542)

def highB1 : Prim := Raw140BMarker.K 49 0 284 20 .s64 []

theorem br1High43 : Reach M43 Raw140CDConversion.rootBR highB1 := by
  exact Raw140BMarkerWord.start43 24 284 (List.replicate 20 0) .s64 []

theorem br1High74 : Reach M74 Raw140CDConversion.rootBR highB1 := by
  exact Raw140BMarkerWord.start74 24 284 (List.replicate 20 0) .s64 []

theorem highB1A : Reach base highB1 secondA := by
  have h0 : Reach base highB1 (Raw140BMarker.K 109 30 254 1 .s62542 []) :=
    Raw140BMarker.iterate 10 49 0 20 284 .s64 [] (by decide) (by decide)
  have h1 : Reach base (Raw140BMarker.K 109 30 254 1 .s62542 [])
      (Raw140BMarkerLowReturn.ER 36 114 (U 5 248) [S 2,S 1,S 5]) :=
    Raw140BMarkerCover.low 109 30 254 1 .s62542 [] (by decide) (by decide) (by decide)
  have h2 : Reach base (Raw140BMarkerLowReturn.ER 36 114 (U 5 248) [S 2,S 1,S 5]) secondA :=
    Raw140BMarkerOuter.outer215 36 114 246 (by decide)
  exact Reach.trans h0 (Reach.trans h1 h2)

theorem A2seed43 : Reach M43 secondA (Aphase 570 0 115 41 .t542) :=
  Raw140ACEntry.enter43 570 114 _
theorem A2seed74 : Reach M74 secondA (Aphase 570 0 115 41 .t542) :=
  Raw140ACEntry.enter74 570 114 _

theorem A2seed55 : Reach base (Aphase 570 0 115 41 .t542) Raw140MixedCD.second55 := by
  have h0 : Reach base (Aphase 570 0 115 41 .t542) (Aphase 504 66 247 0 .t1155) :=
    iterateA 22 570 0 115 41 .t542 (by decide) (by decide)
  have h1 := Raw140ACWord.oneStep 503 (F 66 247) [S 1,S 5,S 5]
  have h2 := Raw140ACWord.oneStep 502 (false::F 66 247++[false]) [S 5,S 5]
  exact Reach.trans h0 (Reach.trans h1 h2)

theorem firstBR43 : Reach M43 primBlank Raw140CDConversion.rootBR :=
  Reach.trans Raw140ACDrain.firstBL43 Raw140CDConversion.rootBL43
theorem firstBR74 : Reach M74 primBlank Raw140CDConversion.rootBR :=
  Reach.trans Raw140ACDrain.firstBL74 Raw140CDConversion.rootBL74

theorem secondBR43 : Reach M43 primBlank Raw140MixedCD.secondBR := by
  exact Reach.trans firstBR43 (Reach.trans br1High43 (Reach.trans (Reach.ext (fill_extends _ _) highB1A)
    (Reach.trans A2seed43 (Reach.ext (fill_extends _ _) (Reach.trans A2seed55 Raw140MixedCD.second55_BR)))))

theorem secondBR74 : Reach M74 primBlank Raw140MixedCD.secondBR := by
  exact Reach.trans firstBR74 (Reach.trans br1High74 (Reach.trans (Reach.ext (fill_extends _ _) highB1A)
    (Reach.trans A2seed74 (Reach.ext (fill_extends _ _) (Reach.trans A2seed55 Raw140MixedCD.second55_BR)))))

#print axioms iterateA
#print axioms firstBR43
#print axioms firstBR74
#print axioms secondBR43
#print axioms secondBR74
end Raw140SiblingReturn
