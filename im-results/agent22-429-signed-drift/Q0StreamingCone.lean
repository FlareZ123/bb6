import Q0DoubleBarrier
import StreamingCone

namespace BB429Q0Macro.RankBarrier
open BB429Q0Macro

def coneCoeffs (b : Int) : List Digit → List Int
  | [] => []
  | r::w => (b*digit r+offset r-(digit r:Int)*(L (r::w):Int))::coneCoeffs b w

theorem coneCoeffs_length (b : Int) (w : List Digit) :
    (coneCoeffs b w).length=w.length := by
  induction w with
  | nil => rfl
  | cons r w ih => simp [coneCoeffs,ih]

theorem coneCoeffs_eval (b : Int) (w : List Digit) :
    StreamingCone.eval16 (coneCoeffs b w)=b*D w+E w := by
  induction w with
  | nil => simp [coneCoeffs,StreamingCone.eval16,D,E]
  | cons r w ih =>
    simp only [coneCoeffs,StreamingCone.eval16,D,E,ih,Int.mul_add]
    grind

def coneStream (a b e : Nat) (w : List Digit) : Prop :=
  let cs := coneCoeffs b w
  let c1 := StreamingCone.carry 0 cs
  let c2 := StreamingCone.carry ((b:Int)-L w) (cs.map (fun x => 3*x))
  c1.1 < e ∧ (3*(e:Int)-a<c2.1 ∨ 3*(e:Int)-a=c2.1 ∧ c2.2=true)

theorem cone_stream_iff (a b e : Nat) (w : List Digit) :
    cone a b e w ↔ coneStream a b e w := by
  have h := StreamingCone.cone_iff (a:Int) (b:Int) (L w:Int) (e:Int) (coneCoeffs b w)
  simp only [coneCoeffs_length,coneCoeffs_eval] at h
  unfold cone coneStream M
  rw [←h]
  omega

#print axioms coneCoeffs_eval
#print axioms cone_stream_iff
end BB429Q0Macro.RankBarrier
