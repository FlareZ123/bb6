import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1AlternatingCounter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,3⟩) (1,true) (some ⟨false,true,2⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨false,true,0⟩)

theorem move_0 (n : Nat) (Y : List Bool) : run0 p (6) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,false,true,true] ++ Y,[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,false,true,true] ++ Y,[]⟩ := by rfl

theorem move_1 (n : Nat) (Y : List Bool) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,false,true,true] ++ Y,[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,true,false,true,false,true,true] ++ Y,rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true] [] [false,true,true,false,true,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true,false,true,false,true,true] ++ Y) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_2 (n : Nat) (Y : List Bool) : run0 p (7) ⟨2,[true,true,false,true,true,false,true,true,true,false,true,false,true,true] ++ Y,rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,false,true,false,true,true] ++ Y,[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem move_3 (n : Nat) (Y : List Bool) : run0 p (14*n) ⟨3,[true,true,false,true,false,true,true] ++ Y,[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true,false,true,true] ++ Y,[false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([false,true,false,true,true] ++ Y) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_4 (n : Nat) (Y : List Bool) : run0 p (26) ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true,false,true,true] ++ Y,[false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true,false,true,true] ++ Y,[]⟩ := by rfl

theorem move_5 (n : Nat) (Y : List Bool) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true,false,true,true] ++ Y,[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true] ++ Y,rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([false,true,false,true,true] ++ Y) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_6 (n : Nat) (Y : List Bool) : run0 p (12) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true] ++ Y,rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false,true,false,true,true] ++ Y,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem move_7 (n : Nat) (Y : List Bool) : run0 p (14*n) ⟨2,[false,true,false,true,true] ++ Y,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true,false,true,true] ++ Y,[true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 2 [false] [true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,false,true] 14
    (by intro l r; rfl) n ([true,false,true,true] ++ Y) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem move_8 (n : Nat) (Y : List Bool) : run0 p (29) ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true,false,true,true] ++ Y,[true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨5,[false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true,false,true,true] ++ Y,[]⟩ := by rfl

theorem move_word (n : Nat) (Y : List Bool) : [false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true,false,true,true] ++ Y = [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ Y := by
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,true,true,false,true,true,false,true,true,false,true] [true,false,true,true,false,true] [false,true,true,false,true,true] [true,false,true,true] (Y) (by rfl) n)

theorem move_all (n : Nat) (Y : List Bool) : run0 p (40*n+80) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,false,true,true] ++ Y,[]⟩ = some ⟨5,[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ Y,[]⟩ := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (move_0 n Y) (move_1 n Y)) (move_2 n Y)) (move_3 n Y)) (move_4 n Y)) (move_5 n Y)) (move_6 n Y)) (move_7 n Y)) (move_8 n Y))
  rw [move_word n Y] at h
  rw [show 40*n+80=6+6*n+7+14*n+26+6*n+12+14*n+29 by omega]
  exact h

theorem reset0_0 (n : Nat) : run0 p (6) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,true,false,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,true,false,false,true],[]⟩ := by rfl

theorem reset0_1 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,true,false,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,true,false,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true] [] [false,true,true,false,true,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true,false,true,true,false,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_2 (n : Nat) : run0 p (7) ⟨2,[true,true,false,true,true,false,true,true,true,false,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,false,true,true,false,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset0_3 (n : Nat) : run0 p (14*n) ⟨3,[true,true,false,true,true,false,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true,true,false,false,true],[false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([false,true,true,false,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_4 (n : Nat) : run0 p (26) ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,true,true,false,false,true],[false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true,true,false,false,true],[]⟩ := by rfl

theorem reset0_5 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,true,true,false,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([false,true,true,false,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_6 (n : Nat) : run0 p (12) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false,true,true,false,false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset0_7 (n : Nat) : run0 p (14*n) ⟨2,[false,true,true,false,false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true,true,false,false,true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 2 [false] [true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,false,true] 14
    (by intro l r; rfl) n ([true,true,false,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_8 (n : Nat) : run0 p (35) ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [true,true,false,false,true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true,true,false,false,true],[]⟩ := by rfl

theorem reset0_9 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true,true,false,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] [] [true,false,true,true,false,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true,true,false,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_10 (n : Nat) : run0 p (16) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,false,false,true],[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset0_11 (n : Nat) : run0 p (14*n) ⟨3,[true,true,false,false,true],[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,false,true],[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([false,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_12 (n : Nat) : run0 p (47) ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,false,true],[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,false,true],[]⟩ := by rfl

theorem reset0_13 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([false,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_14 (n : Nat) : run0 p (21) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false,false,true],[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset0_15 (n : Nat) : run0 p (14*n) ⟨2,[false,false,true],[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [false,true],[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 2 [false] [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,false,true] 14
    (by intro l r; rfl) n ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_16 (n : Nat) : run0 p (56) ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [false,true],[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [false,true],[]⟩ := by rfl

theorem reset0_17 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] [] [true,false,true,true,false,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_18 (n : Nat) : run0 p (46) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨4,[true,false,true,true,true,false,true],[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset0_19 (n : Nat) : run0 p (12*n) ⟨4,[true,false,true,true,true,false,true],[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨4,[true] ++ rep [true,false,true,true,true,false] n ++ [false,true,true,true,false,true],[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 4 [true] [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,true,false] 12
    (by intro l r; rfl) n ([false,true,true,true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset0_20 (n : Nat) : run0 p (49) ⟨4,[true] ++ rep [true,false,true,true,true,false] n ++ [false,true,true,true,false,true],[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨5,[false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ rep [true,false,true,true,true,false] n ++ [false,true,true,true,false,true],[]⟩ := by rfl

theorem reset0_word (n : Nat) : [false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ rep [true,false,true,true,true,false] n ++ [false,true,true,true,false,true] = [false,true,true,false,true,true] ++ rep [true,false,true,false,true,true] n ++ [true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true] := by
  symm
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,true,true] [true,false,true,false,true,true] [true,false,true,true,true,false] [true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ([false,true,true,true,false,true]) (by rfl) n)

theorem reset0_all (n : Nat) : run0 p (98*n+321) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,true,true,false,false,true],[]⟩ = some ⟨5,[false,true,true,false,true,true] ++ rep [true,false,true,false,true,true] n ++ [true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true],[]⟩ := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (reset0_0 n) (reset0_1 n)) (reset0_2 n)) (reset0_3 n)) (reset0_4 n)) (reset0_5 n)) (reset0_6 n)) (reset0_7 n)) (reset0_8 n)) (reset0_9 n)) (reset0_10 n)) (reset0_11 n)) (reset0_12 n)) (reset0_13 n)) (reset0_14 n)) (reset0_15 n)) (reset0_16 n)) (reset0_17 n)) (reset0_18 n)) (reset0_19 n)) (reset0_20 n))
  rw [reset0_word n] at h
  rw [show 98*n+321=6+6*n+7+14*n+26+6*n+12+14*n+35+6*n+16+14*n+47+6*n+21+14*n+56+6*n+46+12*n+49 by omega]
  exact h

theorem reset1_0 (n : Nat) : run0 p (6) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,false,true,true,true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,false,true,true,true,false,true],[]⟩ := by rfl

theorem reset1_1 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,false,true,true,true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,true,false,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true] [] [false,true,true,false,true,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([true,false,false,true,true,true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset1_2 (n : Nat) : run0 p (7) ⟨2,[true,true,false,true,true,false,true,true,true,false,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,false,false,true,true,true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset1_3 (n : Nat) : run0 p (14*n) ⟨3,[true,true,false,false,true,true,true,false,true],[false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,false,true,true,true,false,true],[false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false] 14
    (by intro l r; rfl) n ([false,false,true,true,true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset1_4 (n : Nat) : run0 p (26) ⟨3,[true,true] ++ rep [true,true,false,true,true,false] n ++ [false,false,true,true,true,false,true],[false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,false,true,true,true,false,true],[]⟩ := by rfl

theorem reset1_5 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [false,false,true,true,true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false] [] [true,true,false,true,true,false] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([false,false,true,true,true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset1_6 (n : Nat) : run0 p (12) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false,false,true,true,true,false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset1_7 (n : Nat) : run0 p (14*n) ⟨2,[false,false,true,true,true,false,true],[true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [false,true,true,true,false,true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 2 [false] [true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,false,true] 14
    (by intro l r; rfl) n ([false,true,true,true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset1_8 (n : Nat) : run0 p (35) ⟨2,[false] ++ rep [true,false,true,true,false,true] n ++ [false,true,true,true,false,true],[true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [false,true,true,true,false,true],[]⟩ := by rfl

theorem reset1_9 (n : Nat) : run0 p (6*n) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [false,true,true,true,false,true],[]⟩ = some ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] [] [true,false,true,true,false,true] [true,true,false,true,true,false] 6
    (by intro l r; rfl) n ([false,true,true,true,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset1_10 (n : Nat) : run0 p (29) ⟨2,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,true,false,true],rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true,true,true,false,false,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ := by rfl

theorem reset1_11 (n : Nat) : run0 p (12*n) ⟨3,[true,true,true,true,false,false,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n⟩ = some ⟨3,[true,true] ++ rep [true,false,true,true,true,false] n ++ [true,true,false,false,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 3 [true,true] [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,false,true,true,true,false] 12
    (by intro l r; rfl) n ([true,true,false,false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem reset1_12 (n : Nat) : run0 p (34) ⟨3,[true,true] ++ rep [true,false,true,true,true,false] n ++ [true,true,false,false,true],[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false]⟩ = some ⟨5,[false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ rep [true,false,true,true,true,false] n ++ [true,true,false,false,true],[]⟩ := by rfl

theorem reset1_word (n : Nat) : [false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false] ++ rep [true,false,true,true,true,false] n ++ [true,true,false,false,true] = [false,true,true,false,true,true] ++ rep [true,false,true,false,true,true] n ++ [true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true] := by
  symm
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using (extendPrefix [false,true,true,false,true,true] [true,false,true,false,true,true] [true,false,true,true,true,false] [true,false,true,false,true,true,true,false,true,false,true,true,true,false] ([true,true,false,false,true]) (by rfl) n)

theorem reset1_all (n : Nat) : run0 p (58*n+149) ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [true,false,false,true,true,true,false,true],[]⟩ = some ⟨5,[false,true,true,false,true,true] ++ rep [true,false,true,false,true,true] n ++ [true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true],[]⟩ := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (reset1_0 n) (reset1_1 n)) (reset1_2 n)) (reset1_3 n)) (reset1_4 n)) (reset1_5 n)) (reset1_6 n)) (reset1_7 n)) (reset1_8 n)) (reset1_9 n)) (reset1_10 n)) (reset1_11 n)) (reset1_12 n))
  rw [reset1_word n] at h
  rw [show 58*n+149=6+6*n+7+14*n+26+6*n+12+14*n+35+6*n+29+12*n+34 by omega]
  exact h

def C (n k : Nat) (b : Bool) : Z0 := ⟨5,[false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ rep [true,false,true,false,true,true] k ++ (if b then [true,false,false,true,true,true,false,true] else [true,false,true,true,false,false,true]),[]⟩

theorem advance (n k : Nat) (b : Bool) : run0 p (40*n+80) (C n (k+1) b) = some (C (n+2) k b) := by
  have h := move_all n (rep [true,false,true,false,true,true] k ++ (if b then [true,false,false,true,true,true,false,true] else [true,false,true,true,false,false,true]))
  simpa only [C,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append,show n+2=n+1+1 by omega] using h

theorem reset0 (n : Nat) : run0 p (98*n+321) (C n 0 false) = some (C 0 (n+3) true) := by
  have h := reset0_all n
  unfold C
  rw [← repadd [true,false,true,false,true,true] n 3]
  simpa only [rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Bool.false_eq_true,if_false,if_true] using h

theorem reset1 (n : Nat) : run0 p (58*n+149) (C n 0 true) = some (C 0 (n+2) false) := by
  have h := reset1_all n
  unfold C
  rw [← repadd [true,false,true,false,true,true] n 2]
  simpa only [rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Bool.false_eq_true,if_false,if_true] using h

def triple : Nat → Nat × Nat × Bool
  | 0 => (0,1,false)
  | i+1 => let (n,k,b) := triple i; match k with
    | 0 => if b then (0,n+2,false) else (0,n+3,true)
    | k+1 => (n+2,k,b)
def family (i : Nat) := let (n,k,b) := triple i; C n k b
def cost (i : Nat) := let (n,k,b) := triple i; if k=0 then (if b then 58*n+149 else 98*n+321) else 40*n+80
theorem entry : run0 p 122 ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (i : Nat) : run0 p (cost i) (family i) = some (family (i+1)) := by
  unfold family cost
  cases h : triple i with
  | mk n t =>
    cases t with
    | mk k b =>
      cases k with
      | zero => cases b <;> simp [triple,h,reset0,reset1]
      | succ k => simpa [triple,h] using advance n k b
theorem cost_pos (i : Nat) : 0 < cost i := by
  unfold cost
  cases h : triple i with
  | mk n t => cases t with
    | mk k b => cases k <;> cases b <;> simp <;> omega
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 122 cost entry cost_pos growth m hm
#print axioms never
end BB6.Agent26F412F1AlternatingCounter
