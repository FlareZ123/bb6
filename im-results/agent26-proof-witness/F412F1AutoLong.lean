import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Auto
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord
namespace Case18

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,5⟩) (0,true) (some ⟨false,true,2⟩)) (1,true) (some ⟨true,false,4⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨1,[false,true,true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true],[]⟩

theorem entry : run0 p 310 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨1,[false,true,true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true],[]⟩ = some ⟨2,[true,true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true],[true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (8*(6*n+7)) ⟨2,[true,true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true],[true]⟩ = some ⟨2,[true,true,false,true,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true] [] [true,false,true,false] [true,false,true,false] 8
    (by intro l r; rfl) (6*n+7) ([false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (14) ⟨2,[true,true,false,true,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨2,[false,true,false,true,false,false,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (4*(6*n+7)) ⟨2,[false,true,false,true,false,false,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨2,[false] ++ rep [false,true,false,true] (6*n+7) ++ [true,false,true,false,false,true],[true]⟩ := by
  have h := sweepR p 2 [false] [] [true,false,true,false] [false,true,false,true] 4
    (by intro l r; rfl) (6*n+7) ([true,false,true,false,false,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (5) ⟨2,[false] ++ rep [false,true,false,true] (6*n+7) ++ [true,false,true,false,false,true],[true]⟩ = some ⟨2,[true,true,false,true] ++ rep [false,true,false,true] (6*n+7) ++ [true,false,true,false,false,true],[true]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (12*(6*n+7)) ⟨2,[true,true,false,true] ++ rep [false,true,false,true] (6*n+7) ++ [true,false,true,false,false,true],[true]⟩ = some ⟨2,[true,true,false,true,true,false,true,false,false,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,false,true] [] [false,true,false,true] [true,false,true,false] 12
    (by intro l r; rfl) (6*n+7) ([true,false,true,false,false,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (19) ⟨2,[true,true,false,true,true,false,true,false,false,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨5,[true,false,true,false,true,false,false,true,true],[false] ++ rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (4*(6*n+7)) ⟨5,[true,false,true,false,true,false,false,true,true],[false] ++ rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨5,[true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,false,true,false,false,true,true],[false,true]⟩ := by
  have h := sweepR p 5 [true] [false] [true,false,true,false] [true,false,true,false] 4
    (by intro l r; rfl) (6*n+7) ([false,true,false,true,false,false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (7) ⟨5,[true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,false,true,false,false,true,true],[false,true]⟩ = some ⟨2,[true,true,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,false,true,false,false,true,true],[true]⟩ := by rfl

theorem s9 (n : Nat) : run0 p (8*(6*n+7)) ⟨2,[true,true,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,false,true,false,false,true,true],[true]⟩ = some ⟨2,[true,true,true,false,true,false,false,true,false,true,false,false,true,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 8
    (by intro l r; rfl) (6*n+7) ([false,true,false,true,false,false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s10 (n : Nat) : run0 p (25) ⟨2,[true,true,true,false,true,false,false,true,false,true,false,false,true,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨5,[true,false,true,true,true],[false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by rfl

theorem s11 (n : Nat) : run0 p (4*(6*n+7)) ⟨5,[true,false,true,true,true],[false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨5,[true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true,true],[false,true,false,true,false,true,false,true,false,true]⟩ := by
  have h := sweepR p 5 [true] [false,true,false,true,false,true,false,true,false] [true,false,true,false] [true,false,true,false] 4
    (by intro l r; rfl) (6*n+7) ([false,true,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s12 (n : Nat) : run0 p (15) ⟨5,[true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true,true],[false,true,false,true,false,true,false,true,false,true]⟩ = some ⟨2,[true,true,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true,true],[true]⟩ := by rfl

theorem s13 (n : Nat) : run0 p (8*(6*n+7)) ⟨2,[true,true,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true,true],[true]⟩ = some ⟨2,[true,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,true,false,true,false,true,false,true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 8
    (by intro l r; rfl) (6*n+7) ([false,true,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s14 (n : Nat) : run0 p (41) ⟨2,[true,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨5,[true,false,true,false,true,false,false,true],[false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by rfl

theorem s15 (n : Nat) : run0 p (4*(6*n+7)) ⟨5,[true,false,true,false,true,false,false,true],[false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨5,[true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,false,true,false,false,true],[false,true,false,true,false,true,false,true,false,true,false,true,false,true]⟩ := by
  have h := sweepR p 5 [true] [false,true,false,true,false,true,false,true,false,true,false,true,false] [true,false,true,false] [true,false,true,false] 4
    (by intro l r; rfl) (6*n+7) ([false,true,false,true,false,false,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s16 (n : Nat) : run0 p (19) ⟨5,[true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,false,true,false,false,true],[false,true,false,true,false,true,false,true,false,true,false,true,false,true]⟩ = some ⟨2,[true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,false,true,false,false,true],[true]⟩ := by rfl

theorem s17 (n : Nat) : run0 p (8*(6*n+7)) ⟨2,[true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,false,true,false,false,true],[true]⟩ = some ⟨2,[true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 8
    (by intro l r; rfl) (6*n+7) ([false,true,false,true,false,false,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s18 (n : Nat) : run0 p (49) ⟨2,[true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true],rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨5,[true,false,true,true],[false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [true]⟩ := by rfl

theorem s19 (n : Nat) : run0 p (4*(6*n+7)) ⟨5,[true,false,true,true],[false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [true]⟩ = some ⟨5,[true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true],[false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]⟩ := by
  have h := sweepR p 5 [true] [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] [true,false,true,false] [true,false,true,false] 4
    (by intro l r; rfl) (6*n+7) ([false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s20 (n : Nat) : run0 p (26) ⟨5,[true] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true],[false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]⟩ = some ⟨1,[false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true] = [false,true,true] ++ rep [true,false,true,false] (6*n+13) ++ [false,true,true] := by
  have h1 := expand [false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] [true,false,true,false] [false,true,true] 6 7 n
  change [false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true] = [false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] at h1
  have e1 : [false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (6*n+7) ++ [false,true,true] = [false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true,true] [true,false,true,false] [false,true,true] 6 13 n
  change [false,true,true] ++ rep [true,false,true,false] (6*n+13) ++ [false,true,true] = [false,true,true] ++ rep [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] at h2
  have e2 : [false,true,true] ++ rep [true,false,true,false] (6*n+13) ++ [false,true,true] = [false,true,true] ++ rep [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,true,true] [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] (by rfl) n

def cost (n : Nat) : Nat := 1+8*(6*n+7)+14+4*(6*n+7)+5+12*(6*n+7)+19+4*(6*n+7)+7+8*(6*n+7)+25+4*(6*n+7)+15+8*(6*n+7)+41+4*(6*n+7)+19+8*(6*n+7)+49+4*(6*n+7)+26

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n)) (s9 n)) (s10 n)) (s11 n)) (s12 n)) (s13 n)) (s14 n)) (s15 n)) (s16 n)) (s17 n)) (s18 n)) (s19 n)) (s20 n))
  change run0 p (cost n) (C n) = some ⟨1,[false,true,true] ++ rep [true,false,true,false] (6*n+13) ++ [false,true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 310 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case18

end BB6.Agent26F412F1Auto
