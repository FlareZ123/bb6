import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1BudgetCounter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord

def p : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨false,true,1⟩)) (1,true) (some ⟨false,false,3⟩)

theorem move_0 (n : Nat) (Y : List Bool) : run0 p (1) ⟨2,[],[true,true] ++ rep [false,true,false,true] n ++ [false,false,true] ++ Y⟩ = some ⟨5,[true,true],[true] ++ rep [false,true,false,true] n ++ [false,false,true] ++ Y⟩ := by rfl

theorem move_1 (n : Nat) (Y : List Bool) : run0 p (8*n) ⟨5,[true,true],[true] ++ rep [false,true,false,true] n ++ [false,false,true] ++ Y⟩ = some ⟨5,[true] ++ rep [true,true,true,true] n ++ [true],[true,false,false,true] ++ Y⟩ := by
  have h := sweepR p 5 [true] [true] [false,true,false,true] [true,true,true,true] 8
    (by intro l r; rfl) n ([true]) ([false,false,true] ++ Y)
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_2 (n : Nat) (Y : List Bool) : run0 p (6) ⟨5,[true] ++ rep [true,true,true,true] n ++ [true],[true,false,false,true] ++ Y⟩ = some ⟨1,[true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true],Y⟩ := by rfl

theorem move_3 (n : Nat) (Y : List Bool) : run0 p (4*n) ⟨1,[true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true],Y⟩ = some ⟨1,[true,true,true,true,true,true],rep [true,false,true,false] n ++ Y⟩ := by
  have h := sweepL p 1 [true,true,true,true,true] [] [true,true,true,true] [true,false,true,false] 4
    (by intro l r; rfl) n ([true]) (Y)
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_4 (n : Nat) (Y : List Bool) : run0 p (7) ⟨1,[true,true,true,true,true,true],rep [true,false,true,false] n ++ Y⟩ = some ⟨2,[],[true,true,false,true,false,true,false] ++ rep [true,false,true,false] n ++ Y⟩ := by rfl

theorem move_word (n : Nat) (Y : List Bool) : [true,true,false,true,false,true,false] ++ rep [true,false,true,false] n ++ Y = [true,true,false,true,false,true] ++ rep [false,true,false,true] n ++ [false] ++ Y := by
  symm
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [true,true,false,true,false,true] [false,true,false,true] [true,false,true,false] [false] (Y) (by rfl) n)

theorem move_all (n : Nat) (Y : List Bool) : run0 p (12*n+14) ⟨2,[],[true,true] ++ rep [false,true,false,true] n ++ [false,false,true] ++ Y⟩ = some ⟨2,[],[true,true,false,true,false,true] ++ rep [false,true,false,true] n ++ [false] ++ Y⟩ := by
  have h := (join0 (join0 (join0 (join0 (move_0 n Y) (move_1 n Y)) (move_2 n Y)) (move_3 n Y)) (move_4 n Y))
  rw [move_word n Y] at h
  rw [show 12*n+14=1+8*n+6+4*n+7 by omega]
  exact h

theorem reset_0 (n : Nat) : run0 p (1) ⟨2,[],[true,true] ++ rep [false,true,false,true] n ++ [false]⟩ = some ⟨5,[true,true],[true] ++ rep [false,true,false,true] n ++ [false]⟩ := by rfl

theorem reset_1 (n : Nat) : run0 p (8*n) ⟨5,[true,true],[true] ++ rep [false,true,false,true] n ++ [false]⟩ = some ⟨5,[true] ++ rep [true,true,true,true] n ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true] [false,true,false,true] [true,true,true,true] 8
    (by intro l r; rfl) n ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_2 (n : Nat) : run0 p (8) ⟨5,[true] ++ rep [true,true,true,true] n ++ [true],[true,false]⟩ = some ⟨3,[true,true,true] ++ rep [true,true,true,true] n ++ [true],[false,true]⟩ := by rfl

theorem reset_3 (n : Nat) : run0 p (4*n) ⟨3,[true,true,true] ++ rep [true,true,true,true] n ++ [true],[false,true]⟩ = some ⟨3,[true,true,true,true],rep [false,true,false,true] n ++ [false,true]⟩ := by
  have h := sweepL p 3 [true,true,true] [] [true,true,true,true] [false,true,false,true] 4
    (by intro l r; rfl) n ([true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_4 (n : Nat) : run0 p (9) ⟨3,[true,true,true,true],rep [false,true,false,true] n ++ [false,true]⟩ = some ⟨2,[],[true,true,false,false,true] ++ rep [false,true,false,true] n ++ [false,true]⟩ := by rfl

theorem reset_word (n : Nat) : [true,true,false,false,true] ++ rep [false,true,false,true] n ++ [false,true] = [true,true,false] ++ rep [false,true,false,true] n ++ [false,true,false,true] := by
  symm
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [true,true,false] [false,true,false,true] [false,true,false,true] [false,true] ([false,true]) (by rfl) n)

theorem reset_all (n : Nat) : run0 p (12*n+18) ⟨2,[],[true,true] ++ rep [false,true,false,true] n ++ [false]⟩ = some ⟨2,[],[true,true,false] ++ rep [false,true,false,true] n ++ [false,true,false,true]⟩ := by
  have h := (join0 (join0 (join0 (join0 (reset_0 n) (reset_1 n)) (reset_2 n)) (reset_3 n)) (reset_4 n))
  rw [reset_word n] at h
  rw [show 12*n+18=1+8*n+8+4*n+9 by omega]
  exact h

def C (n k : Nat) : Z0 := ⟨2,[],[true,true] ++ rep [false,true,false,true] n ++ [false] ++ rep [false,true] k⟩
theorem advance (n k : Nat) : run0 p (12*n+14) (C n (k+1)) = some (C (n+1) k) := by
  have h := move_all n (rep [false,true] k)
  simpa only [C,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h
theorem reset (n : Nat) : run0 p (12*n+18) (C n 0) = some (C 0 (2*n+2)) := by
  have h := reset_all n
  have he := expand [true,true,false] [false,true] [] 2 2 n
  simp only [rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] at he
  simp only [C,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
  rw [he]
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h
def pair : Nat → Nat × Nat
  | 0 => (0,2)
  | i+1 => let (n,k) := pair i; match k with
    | 0 => (0,2*n+2)
    | k+1 => (n+1,k)
def family (i : Nat) := C (pair i).1 (pair i).2
def cost (i : Nat) := let (n,k) := pair i; if k=0 then 12*n+18 else 12*n+14
theorem entry : run0 p 26 ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (i : Nat) : run0 p (cost i) (family i) = some (family (i+1)) := by
  unfold family cost
  cases h : pair i with
  | mk n k =>
    cases k with
    | zero => simpa [pair,h] using reset n
    | succ k => simpa [pair,h] using advance n k
theorem cost_pos (i : Nat) : 0 < cost i := by
  unfold cost
  cases h : pair i with
  | mk n k => cases k <;> simp <;> omega
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 26 cost entry cost_pos growth m hm
#print axioms never
end BB6.Agent26F412F1BudgetCounter
