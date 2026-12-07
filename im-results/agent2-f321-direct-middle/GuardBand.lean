import WordRosterSource
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine
theorem hFhhh_guard_band {a d P L : Nat}
    (hP : 64≤P) (hL : 0<L) (hLP : L≤P)
    (hRlo : 5*P≤a+d+5) (hRhi : a+d+5≤6*P)
    (ht : 7*(64*((a:Int)+2)-39*((a:Int)+(d:Int)+5)-14)+(L:Int)=16*(P:Int)) :
    ∃ A D, Guarded [.high,.far,.high,.high,.high] a d A D ∧
      7*A+L+14=16*P ∧ A+1≤D ∧ D≤3*A+1 := by
  let a1 := a-d-2
  let d1 := 2*d+3
  have g1 : d+2≤a := by omega
  have g2 : 3*a1+3≤d1 := by dsimp [a1,d1]; omega
  let a2 := 4*a1+6
  let d2 := d1-3*a1
  have g3 : d2+2≤a2 := by dsimp [a2,d2,a1,d1] at *; omega
  let a3 := a2-d2-2
  let d3 := 2*d2+3
  have g4 : d3+2≤a3 := by dsimp [a3,d3,a2,d2,a1,d1] at *; omega
  let a4 := a3-d3-2
  let d4 := 2*d3+3
  have g5 : d4+2≤a4 := by dsimp [a4,d4,a3,d3,a2,d2,a1,d1] at *; omega
  let A := a4-d4-2
  let D := 2*d4+3
  refine ⟨A,D,.high g1 (.far g2 (.high g3 (.high g4 (.high g5 (.nil A D))))), ?_,?_,?_⟩ <;>
    dsimp [A,D,a4,d4,a3,d3,a2,d2,a1,d1] at * <;> omega
#print axioms hFhhh_guard_band
end BB6.Agent2F321LongTail
