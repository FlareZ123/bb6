import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroRE.Unary

def p : PartialMachine := table [21,3,22,18,11,12,16,23,0,19,14,13]
def bits (b : Bool) (n : Nat) : List Bool := rep [b] n
theorem bits_succ (b : Bool) (n : Nat) : bits b (n+1) = b :: bits b n := rfl
theorem bits_add (b : Bool) (m n : Nat) : bits b (m+n) = bits b m ++ bits b n := by
  induction m with
  | zero => simp [bits,rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,bits_succ,ih,bits_succ]; rfl

theorem pairRep (b : Bool) (n : Nat) : rep [b,b] n = bits b (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,show 2*(n+1)=2*n+1+1 by omega,bits_succ,bits_succ]; rfl

theorem popPairs (n : Nat) (L R : List Bool) :
    run0 p (4*n) ⟨0,bits false (2*n)++L,true::R⟩ =
      some ⟨0,L,true::(bits true (2*n)++R)⟩ := by
  have h := sweepL p 0 [] [true] [false,false] [true,true] 4 (by intro L R; rfl) n L R
  simpa only [List.nil_append,List.cons_append,pairRep] using h

def gate (n : Nat) : Z0 := ⟨0,[true],bits true (2*n+5)⟩
def mid (j r : Nat) : Z0 := ⟨0,false::(bits true j++[false,true]),bits true (2*r+1)⟩

theorem enter (n : Nat) : run0 p (2*n+23) (gate n) = some (mid (2*n) 2) := by
  have h1 : run0 p 3 (gate n) = some ⟨3,[true,false,true],bits true (2*n+4)⟩ := by rfl
  have h2 := sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl) (2*n+4) [false,true] []
  simp only [List.nil_append,List.cons_append,List.append_nil,Nat.one_mul] at h2
  have h3 : run0 p 5 ⟨3,true::(bits true (2*n+4)++[false,true]),[]⟩ =
    some ⟨0,bits true (2*n+4)++[false,true],[true,true]⟩ := by
      rw [show 2*n+4 = 2*n+3+1 by omega,bits_succ,List.cons_append]
      rfl
  have h4 (L : List Bool) : run0 p 7 ⟨0,true::true::true::true::L,[true,true]⟩ =
    some ⟨0,false::false::false::L,[true,true,true]⟩ := by rfl
  have H := join0 (join0 h1 h2) h3
  rw [show 2*n+4=2*n+1+1+1+1 by omega,bits_succ,bits_succ,bits_succ,bits_succ] at H
  have H := join0 H (h4 (bits true (2*n)++[false,true]))
  have H := join0 H (popPairs 1 (false::(bits true (2*n)++[false,true])) [true,true])
  rw [show 3+(2*n+4)+5+7+4*1=2*n+23 by omega] at H
  exact H

theorem inner (j r : Nat) : run0 p (6*r+11) (mid (j+1) r) = some (mid j (r+1)) := by
  have h1 : run0 p 3 (mid (j+1) r) =
    some ⟨5,true::(bits true j++[false,true]),bits true (2*r+2)⟩ := by rfl
  have h2 := sweepR p 5 [true] [] [true] [false] 1 (by intro L R; rfl) (2*r+2) (bits true j++[false,true]) []
  simp only [List.nil_append,List.cons_append,List.append_nil,Nat.one_mul] at h2
  have h3 (L : List Bool) : run0 p 2 ⟨5,true::L,[]⟩ = some ⟨0,false::L,[true]⟩ := by rfl
  have H := join0 (join0 h1 h2) (h3 (bits false (2*r+2)++(bits true j++[false,true])))
  have h4 := popPairs (r+1) (false::(bits true j++[false,true])) []
  have e : false::(bits false (2*r+2)++(bits true j++[false,true])) =
      bits false (2*(r+1))++false::(bits true j++[false,true]) := by
    rw [show 2*(r+1)=2*r+2 by omega]
    change bits false 1 ++ (bits false (2*r+2)++(bits true j++[false,true])) = _
    rw [← List.append_assoc,← bits_add,show 1+(2*r+2)=2*r+2+1 by omega,bits_add]
    simp only [List.append_assoc, show bits false 1 = [false] by rfl,List.cons_append,List.nil_append]
  rw [e] at H
  have H := join0 H h4
  rw [show 3+(2*r+2)+2+4*(r+1)=6*r+11 by omega] at H
  simpa only [mid,List.append_nil,bits_succ] using H

def innerCost : Nat → Nat → Nat
  | 0,_ => 0
  | j+1,r => 6*r+11+innerCost j (r+1)

theorem drain (j r : Nat) : run0 p (innerCost j r) (mid j r) = some (mid 0 (r+j)) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    have H := join0 (inner j r) (ih (r+1))
    simpa only [innerCost,show r+1+j=r+(j+1) by omega] using H

theorem finish (r : Nat) : run0 p 4 (mid 0 r) = some ⟨0,[true],bits true (2*r+3)⟩ := by
  have h := popPairs 1 [true] (bits true (2*r))
  rw [show 2*r+3=2*r+1+1+1 by omega,bits_succ,bits_succ,bits_succ]
  exact h

def period (n : Nat) : Nat := 2*n+23 + innerCost (2*n) 2 + 4

theorem growth (n : Nat) : run0 p (period n) (gate n) = some (gate (2*n+1)) := by
  have H := join0 (join0 (enter n) (drain (2*n) 2)) (finish (2+2*n))
  unfold period gate
  rw [show 2*(2*n+1)+5=2*(2+2*n)+3 by omega]
  exact H

theorem first : run0 p 26 ⟨0,[],[]⟩ = some (gate 0) := by rfl
def index : Nat → Nat
  | 0 => 0
  | n+1 => 2*index n+1

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (fun n => gate (index n)) 26 (fun n => period (index n)) first
    (by intro n; unfold period; omega)
    (by intro n; exact growth (index n)) m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent23C1ZeroRE.Unary
