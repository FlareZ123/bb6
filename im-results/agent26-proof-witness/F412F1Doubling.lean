import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Doubling
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,3⟩) (1,true) (some ⟨false,true,2⟩)) (4,true) (some ⟨false,true,4⟩)) (5,false) (some ⟨false,true,0⟩)

theorem prefix_0 (n : Nat) : run0 p (2949) ⟨5,[false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] ++ rep [false,true,true,true,false,true] n,[]⟩ = some ⟨5,[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,true] ++ rep [false,true,true,true,false,true] n,[]⟩ := by rfl

theorem prefix_word (n : Nat) : [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,true] ++ rep [false,true,true,true,false,true] n = [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [true,false,true,false,true,true] n ++ [true,false,true] := by
  symm
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] [true,false,true,false,true,true] [false,true,true,true,false,true] [true,false,true] ([]) (by rfl) n)

theorem prefix_all (n : Nat) : run0 p (0*n+2949) ⟨5,[false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] ++ rep [false,true,true,true,false,true] n,[]⟩ = some ⟨5,[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [true,false,true,false,true,true] n ++ [true,false,true],[]⟩ := by
  have h := (prefix_0 n)
  rw [prefix_word n] at h
  rw [show 0*n+2949=2949 by omega]
  exact h

theorem move_0 (n : Nat) (Y : List Bool) : run0 p (6) ⟨5,[false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,false,true,true] ++ Y,[]⟩ = some ⟨2,[true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,false,true,true] ++ Y,[]⟩ := by rfl

theorem move_1 (n : Nat) (Y : List Bool) : run0 p (6*n) ⟨2,[true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,false,true,true] ++ Y,[]⟩ = some ⟨2,[true,true,false,true,true,true,false,true,false,true,true] ++ Y,rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true] [] [false,true,true,false,true,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true,false,true,false,true,true] ++ Y) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_2 (n : Nat) (Y : List Bool) : run0 p (4) ⟨2,[true,true,false,true,true,true,false,true,false,true,true] ++ Y,rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,false,true,false,true,true] ++ Y,[false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem move_3 (n : Nat) (Y : List Bool) : run0 p (14*n) ⟨3,[true,true,false,true,false,true,true] ++ Y,[false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true,false,true,true] ++ Y,[false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([false,true,false,true,true] ++ Y) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_4 (n : Nat) (Y : List Bool) : run0 p (19) ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true,false,true,true] ++ Y,[false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true,false,true,true] ++ Y,[]⟩ := by rfl

theorem move_5 (n : Nat) (Y : List Bool) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true,false,true,true] ++ Y,[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,false,true,false,true,true] ++ Y,rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([false,true,false,true,true] ++ Y) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_6 (n : Nat) (Y : List Bool) : run0 p (9) ⟨2,[true,true,false,true,true,false,true,true,false,false,true,false,true,true] ++ Y,rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false,true,false,true,true] ++ Y,[true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem move_7 (n : Nat) (Y : List Bool) : run0 p (14*n) ⟨2,[false,true,false,true,true] ++ Y,[true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true,false,true,true] ++ Y,[true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 2 [false] [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,false,true] 14
    (by intro l r; rfl) n ([true,false,true,true] ++ Y) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_8 (n : Nat) (Y : List Bool) : run0 p (22) ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true,false,true,true] ++ Y,[true,true,false,true,true,false,true,true,false]⟩ = some ⟨5,[false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true,false,true,true] ++ Y,[]⟩ := by rfl

theorem move_word (n : Nat) (Y : List Bool) : [false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true,false,true,true] ++ Y = [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ Y := by
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,true,true,false,true,true,false,true] [true,false,true,true,false,true] [false,true,true,false,true,true] [true,false,true,true] (Y) (by rfl) n)

theorem move_all (n : Nat) (Y : List Bool) : run0 p (40*n+60) ⟨5,[false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,false,true,true] ++ Y,[]⟩ = some ⟨5,[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ Y,[]⟩ := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (move_0 n Y) (move_1 n Y)) (move_2 n Y)) (move_3 n Y)) (move_4 n Y)) (move_5 n Y)) (move_6 n Y)) (move_7 n Y)) (move_8 n Y))
  rw [move_word n Y] at h
  rw [show 40*n+60=6+6*n+4+14*n+19+6*n+9+14*n+22 by omega]
  exact h

theorem reset_0 (n : Nat) : run0 p (6) ⟨5,[false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true],[]⟩ := by rfl

theorem reset_1 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true] [] [false,true,true,false,true,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_2 (n : Nat) : run0 p (4) ⟨2,[true,true,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,false,true],[false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset_3 (n : Nat) : run0 p (14*n) ⟨3,[true,true,false,true],[false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true],[false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_4 (n : Nat) : run0 p (19) ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true],[false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true],[]⟩ := by rfl

theorem reset_5 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_6 (n : Nat) : run0 p (9) ⟨2,[true,true,false,true,true,false,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false,true],[true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset_7 (n : Nat) : run0 p (14*n) ⟨2,[false,true],[true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true],[true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 2 [false] [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,false,true] 14
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_8 (n : Nat) : run0 p (28) ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true],[true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true],[]⟩ := by rfl

theorem reset_9 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true] [] [true,false,true,true,false,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_10 (n : Nat) : run0 p (16) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true],rep [true,true,false,true,true,false] n⟩ = some ⟨5,[true,true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset_11 (n : Nat) : run0 p (14*n) ⟨5,[true,true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨5,[true] ++ rep [true,true,false,true,true,false] n ++ [true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_12 (n : Nat) : run0 p (41) ⟨5,[true] ++ rep [true,true,false,true,true,false] n ++ [true],[true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true],[]⟩ := by rfl

theorem reset_13 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_14 (n : Nat) : run0 p (25) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨5,[true,true],[true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset_15 (n : Nat) : run0 p (16*n) ⟨5,[true,true],[true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨5,[true] ++ rep [true,false,true,true,true,false] n ++ [true],[true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,true,false] 16
    (by intro l r; rfl) n ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset_16 (n : Nat) : run0 p (45) ⟨5,[true] ++ rep [true,false,true,true,true,false] n ++ [true],[true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨5,[false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ rep [true,false,true,true,true,false] n ++ [true],[]⟩ := by rfl

theorem reset_word (n : Nat) : [false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ rep [true,false,true,true,true,false] n ++ [true] = [false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] ++ rep [false,true,true,true,false,true] n := by
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] [true,false,true,true,true,false] [false,true,true,true,false,true] [true] ([]) (by rfl) n)

theorem reset_all (n : Nat) : run0 p (82*n+193) ⟨5,[false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true],[]⟩ = some ⟨5,[false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] ++ rep [false,true,true,true,false,true] n,[]⟩ := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (reset_0 n) (reset_1 n)) (reset_2 n)) (reset_3 n)) (reset_4 n)) (reset_5 n)) (reset_6 n)) (reset_7 n)) (reset_8 n)) (reset_9 n)) (reset_10 n)) (reset_11 n)) (reset_12 n)) (reset_13 n)) (reset_14 n)) (reset_15 n)) (reset_16 n))
  rw [reset_word n] at h
  rw [show 82*n+193=6+6*n+4+14*n+19+6*n+9+14*n+28+6*n+16+14*n+41+6*n+25+16*n+45 by omega]
  exact h

def W (n : Nat) : Z0 := ⟨5,[false,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] ++ rep [false,true,true,true,false,true] n,[]⟩
def C (j k : Nat) : Z0 := ⟨5,[false,true,true] ++ rep [false,true,true,false,true,true] (15+2*j) ++ rep [true,false,true,false,true,true] k ++ [true,false,true],[]⟩
theorem prefix_rule (n : Nat) : run0 p (0*n+2949) (W n) = some (C 0 n) := by
  have h := prefix_all n
  simpa only [W,C,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h
theorem advance (j k : Nat) : run0 p (40*(15+2*j)+60) (C j (k+1)) = some (C (j+1) k) := by
  have h := move_all (15+2*j) (rep [true,false,true,false,true,true] k ++ [true,false,true])
  simp only [C,show 15+2*(j+1)=(15+2*j)+2 by omega]
  simpa only [rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h
theorem reset (j : Nat) : run0 p (82*(15+2*j)+193) (C j 0) = some (W (15+2*j)) := by
  simpa only [C,W,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using reset_all (15+2*j)
inductive Phase where
  | waiting (n : Nat)
  | sweeping (j k : Nat)
def phase : Nat → Phase
  | 0 => .waiting 11
  | i+1 => match phase i with
    | .waiting n => .sweeping 0 n
    | .sweeping j 0 => .waiting (15+2*j)
    | .sweeping j (k+1) => .sweeping (j+1) k
def family (i : Nat) : Z0 := match phase i with
  | .waiting n => W n
  | .sweeping j k => C j k
def cost (i : Nat) : Nat := match phase i with
  | .waiting n => 0*n+2949
  | .sweeping j 0 => 82*(15+2*j)+193
  | .sweeping j (_+1) => 40*(15+2*j)+60
theorem entry : run0 p 3012 ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (i : Nat) : run0 p (cost i) (family i) = some (family (i+1)) := by
  unfold family cost
  cases h : phase i with
  | waiting n => simpa [phase,h] using prefix_rule n
  | sweeping j k =>
    cases k with
    | zero => simpa [phase,h] using reset j
    | succ k => simpa [phase,h] using advance j k
theorem cost_pos (i : Nat) : 0 < cost i := by
  unfold cost
  cases h : phase i with
  | waiting n => simp
  | sweeping j k => cases k <;> simp <;> omega
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 3012 cost entry cost_pos growth m hm
#print axioms never
end BB6.Agent26F412F1Doubling
