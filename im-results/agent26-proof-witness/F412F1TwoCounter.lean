import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1TwoCounter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord

namespace A
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,3⟩) (1,true) (some ⟨false,true,2⟩)) (4,true) (some ⟨false,false,4⟩)) (5,false) (some ⟨false,true,0⟩)
def C (n k : Nat) : Z0 := ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ rep [true,true,true] k ++ [true,false,true],[]⟩

theorem move0 (n k : Nat) : run0 p (6) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,true,true] ++ rep [true,true,true] k ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,true,true] ++ rep [true,true,true] k ++ [true,false,true],[]⟩ := by rfl

theorem move1 (n k : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,true,true] ++ rep [true,true,true] k ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,true,true,true] ++ rep [true,true,true] k ++ [true,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true] [] [false,true,true,false,true,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true,true,true] ++ rep [true,true,true] k ++ [true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move2 (n k : Nat) : run0 p (7) ⟨2,[true,true,false,true,true,false,true,true,true,true,true] ++ rep [true,true,true] k ++ [true,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,true,true] ++ rep [true,true,true] k ++ [true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem move3 (n k : Nat) : run0 p (14*n) ⟨3,[true,true,true,true] ++ rep [true,true,true] k ++ [true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [true,true] ++ rep [true,true,true] k ++ [true,false,true],[false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([true,true] ++ rep [true,true,true] k ++ [true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move4 (n k : Nat) : run0 p (20) ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [true,true] ++ rep [true,true,true] k ++ [true,false,true],[false,true,true,false,true,true,false]⟩ = some ⟨5,[false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true,true] ++ rep [true,true,true] k ++ [true,false,true],[]⟩ := by rfl

theorem move_word (n k : Nat) : [false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true,true] ++ rep [true,true,true] k ++ [true,false,true] = [false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ rep [true,true,true] k ++ [true,false,true] := by
  have ha : [false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true,true] = [false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [false,true,true,false,true,true] [true,true] [] (by rfl) n)
  have hb : rep [true,true,true] k ++ [true,false,true] = rep [true,true,true] k ++ [true,false,true] := by
    rfl
  calc
    [false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true,true] ++ rep [true,true,true] k ++ [true,false,true] = ([false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true,true]) ++ (rep [true,true,true] k ++ [true,false,true]) := by simp only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
    _ = ([false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n) ++ (rep [true,true,true] k ++ [true,false,true]) := by rw [ha,hb]
    _ = [false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ rep [true,true,true] k ++ [true,false,true] := by simp only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append]

theorem advance (n k : Nat) : run0 p (20*n+33) (C n (k+1)) = some (C (n+1) k) := by
  have h := (join0 (join0 (join0 (join0 (move0 n k) (move1 n k)) (move2 n k)) (move3 n k)) (move4 n k))
  rw [move_word n k] at h
  rw [show 20*n+33=6+6*n+7+14*n+20 by omega]
  simpa only [C,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0 (n : Nat) : run0 p (6) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true],[]⟩ := by rfl

theorem reset1 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true] [] [false,true,true,false,true,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset2 (n : Nat) : run0 p (7) ⟨2,[true,true,false,true,true,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset3 (n : Nat) : run0 p (14*n) ⟨3,[true,true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true],[false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset4 (n : Nat) : run0 p (26) ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true],[false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true],[]⟩ := by rfl

theorem reset5 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset6 (n : Nat) : run0 p (12) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset7 (n : Nat) : run0 p (14*n) ⟨2,[false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 2 [false] [true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,false,true] 14
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset8 (n : Nat) : run0 p (35) ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true],[]⟩ := by rfl

theorem reset9 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] [] [true,false,true,true,false,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset10 (n : Nat) : run0 p (19) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true],rep [true,true,false,true,true,false] n⟩ = some ⟨5,[true,true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset11 (n : Nat) : run0 p (14*n) ⟨5,[true,true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨5,[true] ++ rep [true,true,false,true,true,false] n ++ [true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset12 (n : Nat) : run0 p (48) ⟨5,[true] ++ rep [true,true,false,true,true,false] n ++ [true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true],[]⟩ := by rfl

theorem reset13 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset14 (n : Nat) : run0 p (33) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨4,[false,false,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset15 (n : Nat) : run0 p (10*n) ⟨4,[false,false,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true] n ++ [false,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,true,true,true,true] 10
    (by intro l r; rfl) n ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset16 (n : Nat) : run0 p (36) ⟨4,[false] ++ rep [true,true,true,true,true,true] n ++ [false,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨5,[false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [false,true],[]⟩ := by rfl

theorem reset_word (n : Nat) : [false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [false,true] = [false,true,true,false,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true] := by
  symm
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [false,true] (by rfl) n)

theorem reset_norm (n : Nat) : (C 0 (2*n+6)).l = [false,true,true,false,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true] := by
  change [false,true,true,false,true,true] ++ rep [true,true,true] (2*n+6) ++ [true,false,true] = [false,true,true,false,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true]
  have h := expand [false,true,true,false,true,true] [true,true,true] [true,false,true] 2 6 n
  change _ = _ at h
  simpa only [rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_all (n : Nat) : run0 p (76*n+222) (C n 0) = some (C 0 (2*n+6)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (reset0 n) (reset1 n)) (reset2 n)) (reset3 n)) (reset4 n)) (reset5 n)) (reset6 n)) (reset7 n)) (reset8 n)) (reset9 n)) (reset10 n)) (reset11 n)) (reset12 n)) (reset13 n)) (reset14 n)) (reset15 n)) (reset16 n))
  rw [reset_word n, ← reset_norm n] at h
  rw [show 76*n+222=6+6*n+7+14*n+26+6*n+12+14*n+35+6*n+19+14*n+48+6*n+33+10*n+36 by omega]
  simpa only [C,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let (a,b) := pair n; match b with | 0 => (0,2*a+6) | b+1 => (a+1,b)
def family (n : Nat) := C (pair n).1 (pair n).2
def cost (n : Nat) := let (a,b) := pair n; if b=0 then 76*a+222 else 20*a+33
theorem entry : run0 p 51 ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 p (cost n) (family n) = some (family (n+1)) := by
  unfold family cost
  cases h : pair n with
  | mk a b => cases b with
    | zero => simpa [pair,h] using reset_all a
    | succ b => simpa [pair,h] using advance a b
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 51 cost entry (by intro n; unfold cost; cases h : pair n; simp only; split <;> omega) growth m hm
#print axioms never
end A

namespace B
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,3⟩) (1,true) (some ⟨false,true,2⟩)) (4,true) (some ⟨true,false,4⟩)) (5,false) (some ⟨false,true,0⟩)
def C (n k : Nat) : Z0 := ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n ++ rep [true,false,true] k ++ [true,false,true],[]⟩

theorem move0 (n k : Nat) : run0 p (6) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n ++ [true,false,true] ++ rep [true,false,true] k ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n ++ [true,false,true] ++ rep [true,false,true] k ++ [true,false,true],[]⟩ := by rfl

theorem move1 (n k : Nat) : run0 p (9*n) ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n ++ [true,false,true] ++ rep [true,false,true] k ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,true,false,true] ++ rep [true,false,true] k ++ [true,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true] [] [false,true,true,false,true,true,false,true,true] [true,true,false,true,true,false,true,true,false] 9
    (by intro l r; rfl) n ([true,false,true] ++ rep [true,false,true] k ++ [true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move2 (n k : Nat) : run0 p (7) ⟨2,[true,true,false,true,true,false,true,true,true,false,true] ++ rep [true,false,true] k ++ [true,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,false,true] ++ rep [true,false,true] k ++ [true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ := by rfl

theorem move3 (n k : Nat) : run0 p (21*n) ⟨3,[true,true,false,true] ++ rep [true,false,true] k ++ [true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [false,true] ++ rep [true,false,true] k ++ [true,false,true],[false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] 21
    (by intro l r; rfl) n ([false,true] ++ rep [true,false,true] k ++ [true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move4 (n k : Nat) : run0 p (26) ⟨3,[true,true] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [false,true] ++ rep [true,false,true] k ++ [true,false,true],[false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [false,true] ++ rep [true,false,true] k ++ [true,false,true],[]⟩ := by rfl

theorem move5 (n k : Nat) : run0 p (9*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [false,true] ++ rep [true,false,true] k ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true] ++ rep [true,false,true] k ++ [true,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] 9
    (by intro l r; rfl) n ([false,true] ++ rep [true,false,true] k ++ [true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move6 (n k : Nat) : run0 p (12) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true] ++ rep [true,false,true] k ++ [true,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨2,[false,true] ++ rep [true,false,true] k ++ [true,false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ := by rfl

theorem move7 (n k : Nat) : run0 p (21*n) ⟨2,[false,true] ++ rep [true,false,true] k ++ [true,false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true] ++ rep [true,false,true] k ++ [true,false,true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 2 [false] [true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] [true,false,true,true,false,true,true,false,true] 21
    (by intro l r; rfl) n ([true] ++ rep [true,false,true] k ++ [true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move8 (n k : Nat) : run0 p (29) ⟨2,[false] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true] ++ rep [true,false,true] k ++ [true,false,true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨5,[false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true] ++ rep [true,false,true] k ++ [true,false,true],[]⟩ := by rfl

theorem move_word (n k : Nat) : [false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true] ++ rep [true,false,true] k ++ [true,false,true] = [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n ++ rep [true,false,true] k ++ [true,false,true] := by
  have ha : [false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true] = [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,true,true,false,true,true,false,true,true,false,true] [true,false,true,true,false,true,true,false,true] [false,true,true,false,true,true,false,true,true] [true] [] (by rfl) n)
  have hb : rep [true,false,true] k ++ [true,false,true] = rep [true,false,true] k ++ [true,false,true] := by
    rfl
  calc
    [false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true] ++ rep [true,false,true] k ++ [true,false,true] = ([false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true]) ++ (rep [true,false,true] k ++ [true,false,true]) := by simp only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
    _ = ([false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n) ++ (rep [true,false,true] k ++ [true,false,true]) := by rw [ha,hb]
    _ = [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n ++ rep [true,false,true] k ++ [true,false,true] := by simp only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append]

theorem advance (n k : Nat) : run0 p (60*n+80) (C n (k+1)) = some (C (n+1) k) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (move0 n k) (move1 n k)) (move2 n k)) (move3 n k)) (move4 n k)) (move5 n k)) (move6 n k)) (move7 n k)) (move8 n k))
  rw [move_word n k] at h
  rw [show 60*n+80=6+9*n+7+21*n+26+9*n+12+21*n+29 by omega]
  simpa only [C,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0 (n : Nat) : run0 p (6) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n ++ [true,false,true],[]⟩ := by rfl

theorem reset1 (n : Nat) : run0 p (9*n) ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true,false,true,true] n ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,true,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true] [] [false,true,true,false,true,true,false,true,true] [true,true,false,true,true,false,true,true,false] 9
    (by intro l r; rfl) n ([true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset2 (n : Nat) : run0 p (7) ⟨2,[true,true,false,true,true,false,true,true,true,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ := by rfl

theorem reset3 (n : Nat) : run0 p (21*n) ⟨3,[true,true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [false,true],[false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] 21
    (by intro l r; rfl) n ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset4 (n : Nat) : run0 p (26) ⟨3,[true,true] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [false,true],[false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [false,true],[]⟩ := by rfl

theorem reset5 (n : Nat) : run0 p (9*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] 9
    (by intro l r; rfl) n ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset6 (n : Nat) : run0 p (12) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨2,[false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ := by rfl

theorem reset7 (n : Nat) : run0 p (21*n) ⟨2,[false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 2 [false] [true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] [true,false,true,true,false,true,true,false,true] 21
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset8 (n : Nat) : run0 p (35) ⟨2,[false] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true],[]⟩ := by rfl

theorem reset9 (n : Nat) : run0 p (9*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true],rep [true,true,false,true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] [] [true,false,true,true,false,true,true,false,true] [true,true,false,true,true,false,true,true,false] 9
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset10 (n : Nat) : run0 p (19) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true],rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨5,[true,true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ := by rfl

theorem reset11 (n : Nat) : run0 p (21*n) ⟨5,[true,true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨5,[true] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] 21
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset12 (n : Nat) : run0 p (48) ⟨5,[true] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [true],[]⟩ := by rfl

theorem reset13 (n : Nat) : run0 p (9*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] 9
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset14 (n : Nat) : run0 p (29) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ := by rfl

theorem reset15 (n : Nat) : run0 p (33*n) ⟨3,[true,true,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] 33
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset16 (n : Nat) : run0 p (76) ⟨3,[true,true] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨5,[false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [true],[]⟩ := by rfl

theorem reset_word (n : Nat) : [false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,true,false] n ++ [true] = [false,true,true,false,true,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] := by
  symm
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,true,true] [true,false,true,true,false,true,true,false,true] [true,true,false,true,true,false,true,true,false] [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true] (by rfl) n)

theorem reset_norm (n : Nat) : (C 0 (3*n+6)).l = [false,true,true,false,true,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] := by
  change [false,true,true,false,true,true] ++ rep [true,false,true] (3*n+6) ++ [true,false,true] = [false,true,true,false,true,true] ++ rep [true,false,true,true,false,true,true,false,true] n ++ [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true]
  have h := expand [false,true,true,false,true,true] [true,false,true] [true,false,true] 3 6 n
  change _ = _ at h
  simpa only [rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_all (n : Nat) : run0 p (132*n+258) (C n 0) = some (C 0 (3*n+6)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (reset0 n) (reset1 n)) (reset2 n)) (reset3 n)) (reset4 n)) (reset5 n)) (reset6 n)) (reset7 n)) (reset8 n)) (reset9 n)) (reset10 n)) (reset11 n)) (reset12 n)) (reset13 n)) (reset14 n)) (reset15 n)) (reset16 n))
  rw [reset_word n, ← reset_norm n] at h
  rw [show 132*n+258=6+9*n+7+21*n+26+9*n+12+21*n+35+9*n+19+21*n+48+9*n+29+33*n+76 by omega]
  simpa only [C,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let (a,b) := pair n; match b with | 0 => (0,3*a+6) | b+1 => (a+1,b)
def family (n : Nat) := C (pair n).1 (pair n).2
def cost (n : Nat) := let (a,b) := pair n; if b=0 then 132*a+258 else 60*a+80
theorem entry : run0 p 57 ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 p (cost n) (family n) = some (family (n+1)) := by
  unfold family cost
  cases h : pair n with
  | mk a b => cases b with
    | zero => simpa [pair,h] using reset_all a
    | succ b => simpa [pair,h] using advance a b
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 57 cost entry (by intro n; unfold cost; cases h : pair n; simp only; split <;> omega) growth m hm
#print axioms never
end B

end BB6.Agent26F412F1TwoCounter
