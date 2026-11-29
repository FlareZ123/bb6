import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Counter9
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,2⟩) (1,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,true,0⟩)) (5,false) (some ⟨false,false,3⟩)

theorem move0 (n : Nat) (tail : List Bool) : run0 p (6*n) ⟨1,[false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,false,true,true,false,true] ++ tail,[]⟩ = some ⟨1,[false,true,true,false,false,true,true,false,true] ++ tail,rep [true,false,true,true,false,true] n⟩ := by
  have h := sweepL p 1 ([false,true,true]) ([]) ([false,true,true,false,true,true]) ([true,false,true,true,false,true]) 6
    (by intro l r; rfl) n ([false,false,true,true,false,true] ++ tail) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move1 (n : Nat) (tail : List Bool) : run0 p (4) ⟨1,[false,true,true,false,false,true,true,false,true] ++ tail,rep [true,false,true,true,false,true] n⟩ = some ⟨2,[false,true,true,false,true] ++ tail,[true,true,false,true] ++ rep [true,false,true,true,false,true] n⟩ := by
  rfl

theorem move2 (n : Nat) (tail : List Bool) : run0 p (10*n) ⟨2,[false,true,true,false,true] ++ tail,[true,true,false,true] ++ rep [true,false,true,true,false,true] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true,true,false,true] ++ tail,[true,true,false,true]⟩ := by
  have h := sweepR p 2 ([false]) ([true,true,false,true]) ([true,false,true,true,false,true]) ([true,false,true,true,false,true]) 10
    (by intro l r; rfl) n ([true,true,false,true] ++ tail) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move3 (n : Nat) (tail : List Bool) : run0 p (9) ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true,true,false,true] ++ tail,[true,true,false,true]⟩ = some ⟨3,[true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true,true,false,true] ++ tail,[false]⟩ := by
  rfl

theorem move4 (n : Nat) (tail : List Bool) : run0 p (6*n) ⟨3,[true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true,true,false,true] ++ tail,[false]⟩ = some ⟨3,[true,false,true,true,false,true,true,true,false,true] ++ tail,rep [false,true,true,false,true,true] n ++ [false]⟩ := by
  have h := sweepL p 3 ([true,false,true,true,false,true]) ([]) ([true,false,true,true,false,true]) ([false,true,true,false,true,true]) 6
    (by intro l r; rfl) n ([true,true,false,true] ++ tail) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move5 (n : Nat) (tail : List Bool) : run0 p (7) ⟨3,[true,false,true,true,false,true,true,true,false,true] ++ tail,rep [false,true,true,false,true,true] n ++ [false]⟩ = some ⟨1,[true,false,true] ++ tail,[true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false]⟩ := by
  rfl

theorem move6 (n : Nat) (tail : List Bool) : run0 p (6*n) ⟨1,[true,false,true] ++ tail,[true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false]⟩ = some ⟨1,[true] ++ rep [true,true,false,true,true,false] n ++ [false,true] ++ tail,[true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 1 ([true]) ([true,false,true,true,false,true,true]) ([false,true,true,false,true,true]) ([true,true,false,true,true,false]) 6
    (by intro l r; rfl) n ([false,true] ++ tail) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move7 (n : Nat) (tail : List Bool) : run0 p (9) ⟨1,[true] ++ rep [true,true,false,true,true,false] n ++ [false,true] ++ tail,[true,false,true,true,false,true,true,false]⟩ = some ⟨1,[false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true] ++ tail,[]⟩ := by
  rfl

theorem move_word (n : Nat) (tail : List Bool) : [false,true,true,false,true,true,false,true,true,false] ++ rep ([true,true,false,true,true,false]) n ++ ([false,true] ++ tail) = [false,true,true] ++ rep ([false,true,true,false,true,true]) (n+1) ++ ([false,false,true] ++ tail) := by
  have h := extendPrefix ([false,true,true,false,true,true,false,true,true]) ([false,true,true,false,true,true]) ([true,true,false,true,true,false]) ([false]) ([false,true] ++ tail) (by rfl) n
  symm
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using h

theorem move_all (n : Nat) (tail : List Bool) : run0 p (6*n+4+10*n+9+6*n+7+6*n+9) ⟨1,[false,true,true] ++ rep ([false,true,true,false,true,true]) n ++ [false,false,true,true,false,true] ++ tail,[]⟩ = some ⟨1,[false,true,true] ++ rep ([false,true,true,false,true,true]) (n+1) ++ [false,false,true] ++ tail,[]⟩ := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (move0 n tail) (move1 n tail)) (move2 n tail)) (move3 n tail)) (move4 n tail)) (move5 n tail)) (move6 n tail)) (move7 n tail))
  have e := move_word n tail
  simp only [List.append_assoc] at e h ⊢
  rw [← e]
  exact h

theorem reset0 (n : Nat) : run0 p (6*n) ⟨1,[false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,false,true],[]⟩ = some ⟨1,[false,true,true,false,false,true],rep [true,false,true,true,false,true] n⟩ := by
  have h := sweepL p 1 ([false,true,true]) ([]) ([false,true,true,false,true,true]) ([true,false,true,true,false,true]) 6
    (by intro l r; rfl) n ([false,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset1 (n : Nat) : run0 p (4) ⟨1,[false,true,true,false,false,true],rep [true,false,true,true,false,true] n⟩ = some ⟨2,[false,true],[true,true,false,true] ++ rep [true,false,true,true,false,true] n⟩ := by
  rfl

theorem reset2 (n : Nat) : run0 p (10*n) ⟨2,[false,true],[true,true,false,true] ++ rep [true,false,true,true,false,true] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true],[true,true,false,true]⟩ := by
  have h := sweepR p 2 ([false]) ([true,true,false,true]) ([true,false,true,true,false,true]) ([true,false,true,true,false,true]) 10
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset3 (n : Nat) : run0 p (9) ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true],[true,true,false,true]⟩ = some ⟨3,[true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true],[false]⟩ := by
  rfl

theorem reset4 (n : Nat) : run0 p (6*n) ⟨3,[true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true],[false]⟩ = some ⟨3,[true,false,true,true,false,true,true],rep [false,true,true,false,true,true] n ++ [false]⟩ := by
  have h := sweepL p 3 ([true,false,true,true,false,true]) ([]) ([true,false,true,true,false,true]) ([false,true,true,false,true,true]) 6
    (by intro l r; rfl) n ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset5 (n : Nat) : run0 p (9) ⟨3,[true,false,true,true,false,true,true],rep [false,true,true,false,true,true] n ++ [false]⟩ = some ⟨5,[true,true],[true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false]⟩ := by
  rfl

theorem reset6 (n : Nat) : run0 p (10*n) ⟨5,[true,true],[true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false]⟩ = some ⟨5,[true] ++ rep [true,true,false,true,true,false] n ++ [true],[true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 ([true]) ([true,false,true,true,false,true,true]) ([false,true,true,false,true,true]) ([true,true,false,true,true,false]) 10
    (by intro l r; rfl) n ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset7 (n : Nat) : run0 p (20) ⟨5,[true] ++ rep [true,true,false,true,true,false] n ++ [true],[true,false,true,true,false,true,true,false]⟩ = some ⟨1,[false,true,true,false,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true],[]⟩ := by
  rfl

theorem reset_word (n : Nat) : [false,true,true,false,false,true,true,false,true,true,false] ++ rep ([true,true,false,true,true,false]) n ++ [true] = [false,true,true,false,false,true] ++ rep ([true,false,true,true,false,true]) (n+1) := by
  have h := extendPrefix ([false,true,true,false,false,true,true,false,true,true,false]) ([true,true,false,true,true,false]) ([true,false,true,true,false,true]) ([true]) [] (by rfl) n
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h

theorem reset_all (n : Nat) : run0 p (6*n+4+10*n+9+6*n+9+10*n+20) ⟨1,[false,true,true] ++ rep ([false,true,true,false,true,true]) n ++ [false,false,true],[]⟩ = some ⟨1,[false,true,true,false,false,true] ++ rep ([true,false,true,true,false,true]) (n+1),[]⟩ := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (reset0 n) (reset1 n)) (reset2 n)) (reset3 n)) (reset4 n)) (reset5 n)) (reset6 n)) (reset7 n))
  rw [← reset_word n]
  exact h

def C (n k : Nat) : Z0 := ⟨1,[false,true,true] ++ rep ([false,true,true,false,true,true]) n ++ [false,false,true] ++ rep ([true,false,true]) k,[]⟩
theorem advance (n k : Nat) : run0 p (28*n+29) (C n (k+1)) = some (C (n+1) k) := by
  have h := move_all n (rep ([true,false,true]) k)
  rw [show 28*n+29=6*n+4+10*n+9+6*n+7+6*n+9 by omega]
  simpa only [C,rep,List.append_assoc,List.cons_append,List.nil_append] using h

theorem rep_pair (n : Nat) : rep ([true,false,true,true,false,true]) n = rep ([true,false,true]) (2*n) := by
  have h := repmul ([true,false,true]) 2 n
  exact h

theorem reset_all2 (n : Nat) : run0 p (32*n+42) (C n 0) = some (C 0 (2*n+2)) := by
  have h := reset_all n
  rw [rep_pair] at h
  rw [show 32*n+42=6*n+4+10*n+9+6*n+9+10*n+20 by omega]
  simpa only [C,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append,show 2*(n+1)=2*n+2 by omega] using h

def pair : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => let (a,b) := pair n; match b with | 0 => (0,2*a+2) | b+1 => (a+1,b)
def family (n : Nat) := C (pair n).1 (pair n).2
def cost (n : Nat) := let (a,b) := pair n; if b=0 then 32*a+42 else 28*a+29
theorem entry : run0 p 19 ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 p (cost n) (family n) = some (family (n+1)) := by
  unfold family cost
  cases h : pair n with
  | mk a b => cases b with
    | zero => simpa [pair,h] using reset_all2 a
    | succ b => simpa [pair,h] using advance a b

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 19 cost entry (by intro n; unfold cost; cases h : pair n; simp only; split <;> omega) growth m hm
#print axioms never
end BB6.Agent26F412F1Counter9
