import FARCheck
import SweepPumping
import Agent46CanonicalCut
namespace BB6.Agent2Raw132LC150154
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- true selects 150; false selects 154. Only F1 differs. -/
def table (v : Bool) : PartialMachine := FAR.fromCodes [7,22,11,0,13,5,17,2,10,24,0,if v then 15 else 22]
def fcost (v : Bool) : Nat := if v then 3 else 1

def O (n : Nat) : List Bool := List.replicate n true

theorem O_add (n m : Nat) : O (n+m) = O n ++ O m := by
  induction n with
  | zero => simp [O]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    simp only [O, List.replicate_succ, List.cons_append] at *
    exact congrArg (true :: ·) ih

def P (b : Bool) : List Bool := if b then [true,false] else [false,true]
def pow (b : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => P b ++ pow b n

theorem pow_snoc (b : Bool) (n : Nat) : pow b n ++ P b = P b ++ pow b n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp only [pow,List.append_assoc,ih]

def enc : List Bool → List Bool
  | [] => []
  | b::w => P b ++ enc w

def inc : List Bool → List Bool
  | [] => [false]
  | false::w => true::w
  | true::w => false::inc w

theorem right_start (v : Bool) (R : List Bool) :
  run0 (table v) 4 ⟨0,[],false::true::true::R⟩ = some ⟨0,[false,true,true],false::R⟩ := by cases v <;> rfl

theorem right_pair (v : Bool) (L R : List Bool) :
  run0 (table v) 4 ⟨0,false::L,false::true::true::R⟩ = some ⟨0,false::true::true::L,false::R⟩ := by cases v <;> rfl

theorem right_sweep (v : Bool) (k : Nat) (L R : List Bool) :
  run0 (table v) (4*k) ⟨0,false::L,false::(O (2*k) ++ R)⟩ = some ⟨0,false::(O (2*k) ++ L),false::R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (right_pair v L (O (2*k) ++ R)) (ih (true::true::L))
    rw [show 4*(k+1)=4+4*k by omega, show 2*(k+1)=2+2*k by omega, O_add]
    have e : O (2*k) ++ [true,true] = O 2 ++ O (2*k) := by
      change O (2*k) ++ O 2 = O 2 ++ O (2*k)
      rw [← O_add, ← O_add, Nat.add_comm]
    have he : O (2*k) ++ true::true::L = (O 2 ++ O (2*k)) ++ L := by
      rw [← e, List.append_assoc]; rfl
    rw [he] at h
    simpa only [show O 2 = [true,true] by rfl,List.append_assoc,List.cons_append,List.nil_append] using h

theorem right_all (v : Bool) (k : Nat) (R : List Bool) :
  run0 (table v) (4+4*k) ⟨0,[],false::(O (2*k+2) ++ R)⟩ = some ⟨0,false::O (2*k+2),false::R⟩ := by
  have h := join0 (right_start v (O (2*k) ++ R)) (right_sweep v k [true,true] R)
  have he : O (2*k) ++ [true,true] = O (2*k+2) := by
    rw [O_add]; rfl
  rw [he] at h
  have hi : O (2*k+2) ++ R = [true,true] ++ (O (2*k) ++ R) := by
    rw [show 2*k+2=2+2*k by omega, O_add, List.append_assoc]; rfl
  rw [hi]; exact h

theorem f_one (v : Bool) (L R : List Bool) :
  run0 (table v) (fcost v) ⟨5,true::L,true::R⟩ = some ⟨5,L,true::true::R⟩ := by cases v <;> rfl

theorem f_sweep (v : Bool) (k : Nat) (R : List Bool) :
  run0 (table v) (fcost v*k) ⟨5,O k,true::R⟩ = some ⟨5,[],O k ++ true::R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (f_one v (O k) R) (ih (true::R))
    rw [Nat.mul_succ, Nat.add_comm (fcost v*k) (fcost v), show k+1=1+k by omega, O_add]
    have he : O k ++ true::true::R = (O 1 ++ O k) ++ true::R := by
      rw [show true::true::R = O 1 ++ true::R by rfl, ← List.append_assoc, ← O_add, Nat.add_comm k 1, O_add]
    rw [he] at h
    exact h

theorem a_to_f (v : Bool) (L R : List Bool) :
  run0 (table v) 1 ⟨0,true::L,R⟩ = some ⟨5,L,true::R⟩ := by cases v <;> rfl

theorem f_finish (v : Bool) (R : List Bool) :
  run0 (table v) 1 ⟨5,[],R⟩ = some ⟨0,[],false::R⟩ := by cases v <;> rfl

theorem unary_return (v : Bool) (k : Nat) (R : List Bool) :
  run0 (table v) (2+fcost v*k) ⟨0,O (k+1),R⟩ = some ⟨0,[],false::(O (k+1) ++ R)⟩ := by
  have h := join0 (a_to_f v (O k) R) (f_sweep v k R)
  have hh := join0 h (f_finish v (O k ++ true::R))
  rw [show 1+fcost v*k+1=2+fcost v*k by omega] at hh
  have he : O k ++ true::R = O (k+1) ++ R := by
    rw [show true::R = O 1 ++ R by rfl, ← List.append_assoc, ← O_add]
  rw [he] at hh
  exact hh

theorem even_middle (v : Bool) (L R : List Bool) :
  run0 (table v) 6 ⟨0,false::L,[false,false,true] ++ R⟩ = some ⟨0,true::true::true::L,false::R⟩ := by cases v <;> rfl

theorem odd_start (v : Bool) (L R : List Bool) :
  run0 (table v) 3 ⟨0,false::L,[false,true,false] ++ R⟩ = some ⟨1,false::false::true::true::L,R⟩ := by cases v <;> rfl

theorem carry_one (v : Bool) (L R : List Bool) :
  run0 (table v) 2 ⟨1,[false,false] ++ L,[true,false] ++ R⟩ = some ⟨1,[false,false,true,false] ++ L,R⟩ := by cases v <;> rfl

theorem carry_zero (v : Bool) (L R : List Bool) :
  run0 (table v) 5 ⟨1,[false,false] ++ L,[false,true] ++ R⟩ = some ⟨0,[true,true,false] ++ L,false::R⟩ := by cases v <;> rfl

theorem zero_turn (v : Bool) (L R : List Bool) :
  run0 (table v) (2+fcost v) ⟨0,[true,true,false] ++ L,false::R⟩ = some ⟨0,L,[false,true,true,false] ++ R⟩ := by cases v <;> rfl

theorem carry_end (v : Bool) (L : List Bool) :
  run0 (table v) 8 ⟨1,[false,false] ++ L,[false]⟩ = some ⟨0,[true,false,true,false] ++ L,[false]⟩ := by cases v <;> rfl

theorem carry_left_one (v : Bool) (L R : List Bool) :
  run0 (table v) 2 ⟨0,[true,false] ++ L,R⟩ = some ⟨0,L,[false,true] ++ R⟩ := by cases v <;> rfl

theorem carry_left (v : Bool) (j : Nat) (L R : List Bool) :
  run0 (table v) (2*j) ⟨0,pow true j ++ L,R⟩ = some ⟨0,L,pow false j ++ R⟩ := by
  induction j generalizing R with
  | zero => rfl
  | succ j ih =>
    have h := join0 (carry_left_one v (pow true j ++ L) R) (ih ([false,true] ++ R))
    rw [show 2*(j+1)=2+2*j by omega]
    have he : pow false j ++ ([false,true] ++ R) = pow false (j+1) ++ R := by
      rw [← List.append_assoc, show [false,true] = P false by rfl, pow_snoc]; rfl
    rw [he] at h
    simpa only [pow,show P true = [true,false] by rfl,List.append_assoc] using h

def carryCost (v : Bool) (j : Nat) : List Bool → Nat
  | [] => 8+2*(j+2)
  | false::_ => 5+(2+fcost v)+2*j
  | true::w => 2+carryCost v (j+1) w

theorem pow_add (b : Bool) (n m : Nat) : pow b (n+m) = pow b n ++ pow b m := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    simp only [pow, ih, List.append_assoc]

theorem carry (v : Bool) (j : Nat) (w L : List Bool) :
  run0 (table v) (carryCost v j w) ⟨1,[false,false] ++ pow true j ++ L,enc w ++ [false]⟩ =
  some ⟨0,L,pow false j ++ [false,true] ++ enc (inc w) ++ [false]⟩ := by
  induction w generalizing j with
  | nil =>
    have h := carry_end v (pow true j ++ L)
    have hh := carry_left v (j+2) L [false]
    have he : pow true (j+2) ++ L = [true,false,true,false] ++ (pow true j ++ L) := by rfl
    rw [he] at hh
    have H := join0 h hh
    rw [pow_add false j 2] at H
    simpa only [carryCost, enc, inc, pow, P, Bool.false_eq_true, ite_false, List.append_assoc, List.nil_append, List.append_nil, List.cons_append] using H
  | cons b w ih =>
    cases b with
    | false =>
      have h := carry_zero v (pow true j ++ L) (enc w ++ [false])
      have hh := zero_turn v (pow true j ++ L) (enc w ++ [false])
      have hhh := carry_left v j L ([false,true,true,false] ++ (enc w ++ [false]))
      have H := join0 (join0 h hh) hhh
      simpa only [carryCost, enc, inc, P, Bool.false_eq_true, ite_false, ite_true, List.append_assoc, List.nil_append, List.cons_append] using H
    | true =>
      have h := carry_one v (pow true j ++ L) (enc w ++ [false])
      have hh := ih (j+1)
      have he : [false,false] ++ pow true (j+1) ++ L = [false,false,true,false] ++ (pow true j ++ L) := by rfl
      rw [he] at hh
      have H := join0 h hh
      rw [show pow false (j+1) = pow false j ++ P false by rw [pow_snoc]; rfl] at H
      simpa only [carryCost, enc, inc, P, Bool.false_eq_true, ite_false, ite_true, List.append_assoc, List.nil_append, List.cons_append] using H

def even (k : Nat) (w : List Bool) : Z0 := ⟨0,[],false::(O (2*k+2) ++ [false,true] ++ enc w ++ [false])⟩
def odd (k : Nat) (w : List Bool) : Z0 := ⟨0,[],false::(O (2*k+5) ++ [false] ++ enc w ++ [false])⟩
def evenCost (v : Bool) (k : Nat) : Nat := 12+4*k+fcost v*(2*k+4)
def oddCost (v : Bool) (k : Nat) (w : List Bool) : Nat := 13+4*k+carryCost v 0 w+fcost v*(2*k+5)

theorem even_step (v : Bool) (k : Nat) (w : List Bool) :
  run0 (table v) (evenCost v k) (even k w) = some (odd k w) := by
  have h := right_all v k ([false,true] ++ enc w ++ [false])
  have hh := even_middle v (O (2*k+2)) (enc w ++ [false])
  have he : O (2*k+4+1) = true::true::true::O (2*k+2) := by
    rw [show 2*k+4+1=3+(2*k+2) by omega, O_add]; rfl
  have hhh := unary_return v (2*k+4) (false::(enc w ++ [false]))
  rw [he] at hhh
  have H := join0 (join0 h hh) hhh
  rw [← he] at H
  rw [show 2*k+4+1=2*k+5 by omega, show 4+4*k+6+(2+fcost v*(2*k+4))=evenCost v k by unfold evenCost; omega] at H
  simpa only [even,odd,List.append_assoc,List.cons_append,List.nil_append] using H

theorem odd_step (v : Bool) (k : Nat) (w : List Bool) :
  run0 (table v) (oddCost v k w) (odd k w) = some (even (k+2) (inc w)) := by
  have h := right_all v (k+1) ([true,false] ++ enc w ++ [false])
  have hh := odd_start v (O (2*(k+1)+2)) (enc w ++ [false])
  have he : O (2*k+5+1) = true::true::O (2*(k+1)+2) := by
    rw [show 2*k+5+1=2+(2*(k+1)+2) by omega, O_add]; rfl
  have hhh := carry v 0 w (O (2*k+5+1))
  rw [he] at hhh
  have H := join0 (join0 h hh) hhh
  rw [← he] at H
  have hhhh := unary_return v (2*k+5) ([false,true] ++ enc (inc w) ++ [false])
  have HH := join0 H hhhh
  rw [show 2*k+5+1=2*(k+2)+2 by omega, show 4+4*(k+1)+3+carryCost v 0 w+(2+fcost v*(2*k+5))=oddCost v k w by unfold oddCost; omega] at HH
  have e : O (2*k+5) = O (2*(k+1)+2) ++ [true] := by
    rw [show 2*k+5=(2*(k+1)+2)+1 by omega, O_add]; rfl
  unfold even odd
  rw [e]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using HH

def bits : Nat → List Bool
  | 0 => []
  | n+1 => inc (bits n)
def family (n : Nat) : Z0 := even (2*n) (bits n)
def entry (v : Bool) : Nat := if v then 16 else 14
def cost (v : Bool) (n : Nat) : Nat := evenCost v (2*n) + oddCost v (2*n) (bits n)

theorem first (v : Bool) : run0 (table v) (entry v) ⟨0,[],[]⟩ = some (family 0) := by cases v <;> rfl
theorem positive (v : Bool) (n : Nat) : 0 < cost v n := by unfold cost evenCost oddCost; omega
theorem growth (v : Bool) (n : Nat) : run0 (table v) (cost v n) (family n) = some (family (n+1)) := by
  have h := join0 (even_step v (2*n) (bits n)) (odd_step v (2*n) (bits n))
  rw [show 2*n+2=2*(n+1) by omega] at h
  exact h

theorem cover (v : Bool) (B : Nat) : Cover (WeightedBound B) (table v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_growth (table v) family (entry v) (cost v) (first v) (positive v) (growth v) m hm)

theorem cover150 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,0,13,5,17,2,10,24,0,15]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_growth (table true) family (entry true) (cost true) (first true) (positive true) (growth true) m hm)

theorem cover154 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,0,13,5,17,2,10,24,0,22]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_growth (table false) family (entry false) (cost false) (first false) (positive false) (growth false) m hm)

#print axioms first
#print axioms growth
#print axioms cover
#print axioms cover150
#print axioms cover154
end BB6.Agent2Raw132LC150154
