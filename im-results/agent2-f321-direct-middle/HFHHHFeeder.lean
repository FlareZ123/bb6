import BlockConverse
import GuardBand
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar

theorem guarded_append {v w : List Letter} {a d b f A D : Nat}
    (h1 : Guarded v a d b f) (h2 : Guarded w b f A D) :
    Guarded (v++w) a d A D := by
  induction h1 with
  | nil => exact h2
  | high hg hs ih => exact .high hg (ih h2)
  | far hg hs ih => exact .far hg (ih h2)

theorem hfhhh_feeder_of_balances {h r z c a d b f P L : Nat}
    (hRank : a+d=z+c+h) (hV : d+3=2^h*(c+3))
    (hfRank : b+f=a+d+6*r) (hfU : b+2=4^r*(a+2)) (hfD : 3≤f)
    (hLast : 0<r → b+2≤a+d+5+6*(r-1))
    (hP : 64≤P) (hL : 0<L) (hLP : L≤P)
    (hRlo : 5*P≤b+f+5) (hRhi : b+f+5≤6*P)
    (ht : 7*(64*((b:Int)+2)-39*((b:Int)+(f:Int)+5)-14)+(L:Int)=16*(P:Int))
    (hphase : (b+f)%2=1) :
    ∃ A D, HighBlock h z c a d ∧
      Guarded (List.replicate r .far ++ [.high,.far,.high,.high,.high]) a d A D ∧
      7*A+L+14=16*P ∧ A+1≤D ∧ D≤3*A+1 ∧ (D-A)%2=1 := by
  have hh := highBlock_of_balance hRank hV
  have hf := farBlock_of_balance hfRank hfU hfD hLast
  obtain ⟨A,D,hg,ht',hlo,hhi⟩ := hFhhh_guard_band hP hL hLP hRlo hRhi ht
  have he := guarded_eval hg
  simp [run,step] at he
  refine ⟨A,D,hh,guarded_append hf hg,ht',hlo,hhi,?_⟩
  omega
#print axioms hfhhh_feeder_of_balances
end BB6.Agent2F321LongTail
