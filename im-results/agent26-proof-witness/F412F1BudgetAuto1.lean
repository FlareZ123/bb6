import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Auto
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord
namespace Case208

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨false,false,1⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨3,[],[false,false,false,false,true] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩

theorem entry : run0 p 69 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (8) ⟨3,[],[false,false,false,false,true] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩ = some ⟨4,[false,false,true,true,false],[false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false,true,true,false],[false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[false,true,false,false,true,false,true,true,false]⟩ := by
  have h := sweepR p 4 [false] [false] [true,false,false,true,false,false,true,false,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false,true,true,false]) ([true,false,false,true,false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (7) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[false,true,false,false,true,false,true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,false,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false,true,true,false]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (25) ⟨2,[true,true,true,true,true,true,true,true,false,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false,false,true,true,false],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false,true,true,false],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[false,true,false,false,true,false,false,true,false,true,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false,true,true,false]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (10) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[false,true,false,false,true,false,false,true,false,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,false,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false,true,true,false]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (28) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,false,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false,false,true,true,false],[false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by rfl

theorem s9 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false,true,true,false],[false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[false,true,false,false,true,false,false,true,false,false,true,false,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false,true,true,false]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s10 (n : Nat) : run0 p (23) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[false,true,false,false,true,false,false,true,false,false,true,false,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[true,true,false]⟩ := by rfl

theorem s11 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true,false],[true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false,true,true,false]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s12 (n : Nat) : run0 p (23) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ = some ⟨3,[],[false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by rfl

theorem final_r (n : Nat) : [false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [false,false,false,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false] := by
  have h1 := expand [false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,false] 1 0 n
  change [false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (1*n+0) ++ [true,true,false] = [false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] at h1
  have e1 : [false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,false,false,false,true,true,false,false,true,false,false,true,false,false] [true,false,false,true,false,false,true,false,false] [true,false,false,true,false,true,true,false] 1 0 n
  change [false,false,false,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (1*n+0) ++ [true,false,false,true,false,true,true,false] = [false,false,false,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] n ++ [true,false,false,true,false,true,true,false] at h2
  have e2 : [false,false,false,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false] = [false,false,false,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] n ++ [true,false,false,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,false,false,false,true,true,false,false,true,false,false,true,false,false] [true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false] [true,false,false,true,false] [true,true,false] (by rfl) n

def cost (n : Nat) : Nat := 8+9*(n)+7+9*(n)+25+9*(n)+10+9*(n)+28+9*(n)+23+9*(n)+23

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n)) (s9 n)) (s10 n)) (s11 n)) (s12 n))
  change run0 p (cost n) (C n) = some ⟨3,[],[false,false,false,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 69 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case208

namespace Case209

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨false,false,0⟩)) (4,true) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],[true,true] ++ rep [false,true,true,false,true,false,true,false,true,true,false,true,true] (n) ++ [false,true,true,false]⟩

theorem entry : run0 p 22 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (2) ⟨2,[],[true,true] ++ rep [false,true,true,false,true,false,true,false,true,true,false,true,true] (n) ++ [false,true,true,false]⟩ = some ⟨4,[true,true,true],rep [false,true,true,false,true,false,true,false,true,true,false,true,true] (n) ++ [false,true,true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (35*(n)) ⟨4,[true,true,true],rep [false,true,true,false,true,false,true,false,true,true,false,true,true] (n) ++ [false,true,true,false]⟩ = some ⟨4,[true] ++ rep [false,true,false,true,true,true,false,true,false,true,true,true,false] (n) ++ [true,true],[false,true,true,false]⟩ := by
  have h := sweepR p 4 [true] [] [false,true,true,false,true,false,true,false,true,true,false,true,true] [false,true,false,true,true,true,false,true,false,true,true,true,false] 35
    (by intro l r; rfl) (n) ([true,true]) ([false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (22) ⟨4,[true] ++ rep [false,true,false,true,true,true,false,true,false,true,true,true,false] (n) ++ [true,true],[false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,true,false] ++ rep [false,true,false,true,true,true,false,true,false,true,true,true,false] (n) ++ [true,true],[]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (25*(n)) ⟨2,[true,true,false,true,true,true,false] ++ rep [false,true,false,true,true,true,false,true,false,true,true,true,false] (n) ++ [true,true],[]⟩ = some ⟨2,[true,true,false,true,true,true,false,true,true],rep [true,true,false,true,true,false,true,false,true,false,true,true,false] (n)⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,true,false] [] [false,true,false,true,true,true,false,true,false,true,true,true,false] [true,true,false,true,true,false,true,false,true,false,true,true,false] 25
    (by intro l r; rfl) (n) ([true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (41) ⟨2,[true,true,false,true,true,true,false,true,true],rep [true,true,false,true,true,false,true,false,true,false,true,true,false] (n)⟩ = some ⟨4,[true,true,true],[false,true,true,false,true,false,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,false,true,false,true,true,false] (n)⟩ := by rfl

theorem s5 (n : Nat) : run0 p (35*(n)) ⟨4,[true,true,true],[false,true,true,false,true,false,true,false,true,true,false] ++ rep [true,true,false,true,true,false,true,false,true,false,true,true,false] (n)⟩ = some ⟨4,[true] ++ rep [false,true,false,true,true,true,false,true,false,true,true,true,false] (n) ++ [true,true],[false,true,true,false,true,false,true,false,true,true,false]⟩ := by
  have h := sweepR p 4 [true] [false,true,true,false,true,false,true,false,true,true,false] [true,true,false,true,true,false,true,false,true,false,true,true,false] [false,true,false,true,true,true,false,true,false,true,true,true,false] 35
    (by intro l r; rfl) (n) ([true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (32) ⟨4,[true] ++ rep [false,true,false,true,true,true,false,true,false,true,true,true,false] (n) ++ [true,true],[false,true,true,false,true,false,true,false,true,true,false]⟩ = some ⟨1,[false,true,false,true,true,true,false,true,false,true,true,true,false] ++ rep [false,true,false,true,true,true,false,true,false,true,true,true,false] (n) ++ [true,true],[]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (25*(n)) ⟨1,[false,true,false,true,true,true,false,true,false,true,true,true,false] ++ rep [false,true,false,true,true,true,false,true,false,true,true,true,false] (n) ++ [true,true],[]⟩ = some ⟨1,[false,true,false,true,true,true,false,true,false,true,true,true,false,true,true],rep [true,false,true,false,true,true,false,true,true,false,true,true,false] (n)⟩ := by
  have h := sweepL p 1 [false,true,false,true,true,true,false,true,false,true,true,true,false] [] [false,true,false,true,true,true,false,true,false,true,true,true,false] [true,false,true,false,true,true,false,true,true,false,true,true,false] 25
    (by intro l r; rfl) (n) ([true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (51) ⟨1,[false,true,false,true,true,true,false,true,false,true,true,true,false,true,true],rep [true,false,true,false,true,true,false,true,true,false,true,true,false] (n)⟩ = some ⟨2,[],[true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,false,true,false,true,true,false,true,true,false,true,true,false] (n)⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,false,true,false,true,true,false,true,true,false,true,true,false] (n) = [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,false,true,false,true,true,false,true,true] (n) ++ [false,true,true,false] := by
  have h1 := expand [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false] [true,false,true,false,true,true,false,true,true,false,true,true,false] [] 1 0 n
  change [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,false,true,false,true,true,false,true,true,false,true,true,false] (1*n+0) ++ [] = [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,false,true,false,true,true,false,true,true,false,true,true,false] n ++ [] at h1
  have e1 : [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,false,true,false,true,true,false,true,true,false,true,true,false] (n) = [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false] ++ rep [true,false,true,false,true,true,false,true,true,false,true,true,false] n ++ [] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] [false,true,true,false,true,false,true,false,true,true,false,true,true] [false,true,true,false] 1 0 n
  change [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,false,true,false,true,true,false,true,true] (1*n+0) ++ [false,true,true,false] = [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,false,true,false,true,true,false,true,true] n ++ [false,true,true,false] at h2
  have e2 : [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,false,true,false,true,true,false,true,true] (n) ++ [false,true,true,false] = [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,false,true,false,true,true,false,true,true] n ++ [false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] [false,true,true,false,true,false,true,false,true,true,false,true,true] [true,false,true,false,true,true,false,true,true,false,true,true,false] [false,true,true,false] [] (by rfl) n

def cost (n : Nat) : Nat := 2+35*(n)+22+25*(n)+41+35*(n)+32+25*(n)+51

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨2,[],[true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,false,true,false,true,true,false,true,true] (n) ++ [false,true,true,false]⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 22 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case209

namespace Case210

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨false,true,0⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],[true,true,false,true] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩

theorem entry : run0 p 52 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (7) ⟨2,[],[true,true,false,true] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩ = some ⟨4,[false,false,true,true],[false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false,true,true],[false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,true,true,false]⟩ := by
  have h := sweepR p 4 [false] [false] [true,false,false,true,false,false,true,false,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([true,false,false,true,false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (7) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (19) ⟨2,[true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false,false,true,true],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false,true,true],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true,false,true,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (10) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true,false,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (22) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false,false,true,true],[false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by rfl

theorem s9 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false,true,true],[false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true,false,false,true,false,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s10 (n : Nat) : run0 p (23) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true,false,false,true,false,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[true,true,false]⟩ := by rfl

theorem s11 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s12 (n : Nat) : run0 p (18) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ = some ⟨2,[],[true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false] := by
  have h1 := expand [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,false] 1 0 n
  change [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (1*n+0) ++ [true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] at h1
  have e1 : [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,false,true,true,false,false,true,false,false,true,false,false] [true,false,false,true,false,false,true,false,false] [true,false,false,true,false,true,true,false] 1 0 n
  change [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (1*n+0) ++ [true,false,false,true,false,true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] n ++ [true,false,false,true,false,true,true,false] at h2
  have e2 : [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] n ++ [true,false,false,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,false,true,true,false,false,true,false,false,true,false,false] [true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false] [true,false,false,true,false] [true,true,false] (by rfl) n

def cost (n : Nat) : Nat := 7+9*(n)+7+9*(n)+19+9*(n)+10+9*(n)+22+9*(n)+23+9*(n)+18

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n)) (s9 n)) (s10 n)) (s11 n)) (s12 n))
  change run0 p (cost n) (C n) = some ⟨2,[],[true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 52 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case210

namespace Case211

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨false,true,0⟩)) (5,false) (some ⟨true,false,1⟩)

def C (n : Nat) : Z0 := ⟨2,[false] ++ rep [true,true,true] (n) ++ [true,true,true,true,false,true,true],[true]⟩

theorem entry : run0 p 45 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (5) ⟨2,[false] ++ rep [true,true,true] (n) ++ [true,true,true,true,false,true,true],[true]⟩ = some ⟨1,[true,true,true,true] ++ rep [true,true,true] (n) ++ [true,true,true,true,false,true,true],[true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (3*(n)) ⟨1,[true,true,true,true] ++ rep [true,true,true] (n) ++ [true,true,true,true,false,true,true],[true]⟩ = some ⟨1,[true,true,true,true,true,true,true,true,false,true,true],rep [true,false,false] (n) ++ [true]⟩ := by
  have h := sweepL p 1 [true,true,true,true] [] [true,true,true] [true,false,false] 3
    (by intro l r; rfl) (n) ([true,true,true,true,false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (9) ⟨1,[true,true,true,true,true,true,true,true,false,true,true],rep [true,false,false] (n) ++ [true]⟩ = some ⟨4,[false,false,true,true],[false,true,false,false,true,false,false] ++ rep [true,false,false] (n) ++ [true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (3*(n)) ⟨4,[false,false,true,true],[false,true,false,false,true,false,false] ++ rep [true,false,false] (n) ++ [true]⟩ = some ⟨4,[false] ++ rep [true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false] [true,false,false] [true,true,true] 3
    (by intro l r; rfl) (n) ([false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (7) ⟨4,[false] ++ rep [true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true]⟩ = some ⟨2,[false,true,true,true,true,true,true,true] ++ rep [true,true,true] (n) ++ [false,true,true],[true]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true,true,true,true] ++ rep [true,true,true] (n) ++ [false,true,true] = [false,true,true,true] ++ rep [true,true,true] (n) ++ [true,true,true,true,false,true,true] := by
  have h1 := expand [false,true,true,true,true,true,true,true] [true,true,true] [false,true,true] 1 0 n
  change [false,true,true,true,true,true,true,true] ++ rep [true,true,true] (1*n+0) ++ [false,true,true] = [false,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true] at h1
  have e1 : [false,true,true,true,true,true,true,true] ++ rep [true,true,true] (n) ++ [false,true,true] = [false,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true,true,true] [true,true,true] [true,true,true,true,false,true,true] 1 0 n
  change [false,true,true,true] ++ rep [true,true,true] (1*n+0) ++ [true,true,true,true,false,true,true] = [false,true,true,true] ++ rep [true,true,true] n ++ [true,true,true,true,false,true,true] at h2
  have e2 : [false,true,true,true] ++ rep [true,true,true] (n) ++ [true,true,true,true,false,true,true] = [false,true,true,true] ++ rep [true,true,true] n ++ [true,true,true,true,false,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,true,true,true] [true,true,true] [true,true,true] [true,true,true,true] [false,true,true] (by rfl) n

def cost (n : Nat) : Nat := 5+3*(n)+9+3*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨2,[false,true,true,true] ++ rep [true,true,true] (n) ++ [true,true,true,true,false,true,true],[true]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 45 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case211

namespace Case212

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨false,true,0⟩)) (5,false) (some ⟨true,false,2⟩)

def C (n : Nat) : Z0 := ⟨2,rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true],[]⟩

theorem entry : run0 p 16 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (6*(n)) ⟨2,rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true],[]⟩ = some ⟨2,[true,true,false,true,true],rep [false,true,false,false,true,false] (n)⟩ := by
  have h := sweepL p 2 [] [] [true,true,true,true,true,true] [false,true,false,false,true,false] 6
    (by intro l r; rfl) (n) ([true,true,false,true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s1 (n : Nat) : run0 p (13) ⟨2,[true,true,false,true,true],rep [false,true,false,false,true,false] (n)⟩ = some ⟨4,[false,false,true,true],[false,true,false] ++ rep [false,true,false,false,true,false] (n)⟩ := by rfl

theorem s2 (n : Nat) : run0 p (6*(n)) ⟨4,[false,false,true,true],[false,true,false] ++ rep [false,true,false,false,true,false] (n)⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false] [false,true,false,false,true,false] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([false,true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s3 (n : Nat) : run0 p (6) ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false]⟩ = some ⟨2,[true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[true]⟩ := by rfl

theorem s4 (n : Nat) : run0 p (6*(n)) ⟨2,[true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[true]⟩ = some ⟨2,[true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false] (n) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true] [] [true,true,true,true,true,true] [false,true,false,false,true,false] 6
    (by intro l r; rfl) (n) ([false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s5 (n : Nat) : run0 p (16) ⟨2,[true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false] (n) ++ [true]⟩ = some ⟨4,[false,false,true,true],[false,true,false,false,true,false] ++ rep [false,true,false,false,true,false] (n) ++ [true]⟩ := by rfl

theorem s6 (n : Nat) : run0 p (6*(n)) ⟨4,[false,false,true,true],[false,true,false,false,true,false] ++ rep [false,true,false,false,true,false] (n) ++ [true]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,true]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false] [false,true,false,false,true,false] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s7 (n : Nat) : run0 p (7) ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,true]⟩ = some ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[]⟩ := by rfl

theorem final_l (n : Nat) : [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true] = [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true] := by
  have h1 := expand [true,true,true,true,true,true,true,true] [true,true,true,true,true,true] [false,true,true] 1 0 n
  change [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (1*n+0) ++ [false,true,true] = [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [false,true,true] at h1
  have e1 : [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true] = [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [false,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,false,true,true] 1 0 n
  change [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (1*n+0) ++ [true,true,false,true,true] = [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,false,true,true] at h2
  have e2 : [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true] = [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,false,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true] [false,true,true] (by rfl) n

def cost (n : Nat) : Nat := 6*(n)+13+6*(n)+6+6*(n)+16+6*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n))
  change run0 p (cost n) (C n) = some ⟨2,[true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 16 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case212

namespace Case213

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨false,true,0⟩)) (5,false) (some ⟨true,false,5⟩)

def C (n : Nat) : Z0 := ⟨2,[],[true,true,false,true] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩

theorem entry : run0 p 54 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (7) ⟨2,[],[true,true,false,true] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩ = some ⟨4,[false,false,true,true],[false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false,true,true],[false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,true,true,false]⟩ := by
  have h := sweepR p 4 [false] [false] [true,false,false,true,false,false,true,false,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([true,false,false,true,false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (7) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (19) ⟨2,[true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false,false,true,true],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false,true,true],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true,false,true,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (10) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true,false,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (22) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false,false,true,true],[false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by rfl

theorem s9 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false,true,true],[false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true,false,false,true,false,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s10 (n : Nat) : run0 p (25) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,false,true,false,false,true,false,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[true,true,false]⟩ := by rfl

theorem s11 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false,true,true],[true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false,true,true]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s12 (n : Nat) : run0 p (18) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ = some ⟨2,[],[true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false] := by
  have h1 := expand [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,false] 1 0 n
  change [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (1*n+0) ++ [true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] at h1
  have e1 : [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,false,true,true,false,false,true,false,false,true,false,false] [true,false,false,true,false,false,true,false,false] [true,false,false,true,false,true,true,false] 1 0 n
  change [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (1*n+0) ++ [true,false,false,true,false,true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] n ++ [true,false,false,true,false,true,true,false] at h2
  have e2 : [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false] = [true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] n ++ [true,false,false,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,false,true,true,false,false,true,false,false,true,false,false] [true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false] [true,false,false,true,false] [true,true,false] (by rfl) n

def cost (n : Nat) : Nat := 7+9*(n)+7+9*(n)+19+9*(n)+10+9*(n)+22+9*(n)+25+9*(n)+18

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n)) (s9 n)) (s10 n)) (s11 n)) (s12 n))
  change run0 p (cost n) (C n) = some ⟨2,[],[true,true,false,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false,true,false,false,true,false,false] (n) ++ [true,false,false,true,false,true,true,false]⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 54 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case213

namespace Case214

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨false,true,0⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true],[]⟩

theorem entry : run0 p 16 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (6*(n)) ⟨2,rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true],[]⟩ = some ⟨2,[true,true,false,true,true],rep [false,true,false,false,true,false] (n)⟩ := by
  have h := sweepL p 2 [] [] [true,true,true,true,true,true] [false,true,false,false,true,false] 6
    (by intro l r; rfl) (n) ([true,true,false,true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s1 (n : Nat) : run0 p (13) ⟨2,[true,true,false,true,true],rep [false,true,false,false,true,false] (n)⟩ = some ⟨4,[false,false,true,true],[false,true,false] ++ rep [false,true,false,false,true,false] (n)⟩ := by rfl

theorem s2 (n : Nat) : run0 p (6*(n)) ⟨4,[false,false,true,true],[false,true,false] ++ rep [false,true,false,false,true,false] (n)⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false] [false,true,false,false,true,false] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([false,true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s3 (n : Nat) : run0 p (8) ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[true]⟩ := by rfl

theorem s4 (n : Nat) : run0 p (6*(n)) ⟨2,[true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[true]⟩ = some ⟨2,[true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false] (n) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true] [] [true,true,true,true,true,true] [false,true,false,false,true,false] 6
    (by intro l r; rfl) (n) ([false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s5 (n : Nat) : run0 p (8) ⟨2,[true,true,true,true,true,true,true,false,true,true],rep [false,true,false,false,true,false] (n) ++ [true]⟩ = some ⟨4,[false,false,true,true],[false,true,false,false,true,false] ++ rep [false,true,false,false,true,false] (n) ++ [true]⟩ := by rfl

theorem s6 (n : Nat) : run0 p (6*(n)) ⟨4,[false,false,true,true],[false,true,false,false,true,false] ++ rep [false,true,false,false,true,false] (n) ++ [true]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,true]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false] [false,true,false,false,true,false] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([false,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s7 (n : Nat) : run0 p (7) ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[false,true,false,false,true,false,true]⟩ = some ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true],[]⟩ := by rfl

theorem final_l (n : Nat) : [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true] = [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true] := by
  have h1 := expand [true,true,true,true,true,true,true,true] [true,true,true,true,true,true] [false,true,true] 1 0 n
  change [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (1*n+0) ++ [false,true,true] = [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [false,true,true] at h1
  have e1 : [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,true] = [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [false,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,false,true,true] 1 0 n
  change [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (1*n+0) ++ [true,true,false,true,true] = [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,false,true,true] at h2
  have e2 : [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true] = [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,false,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true] [false,true,true] (by rfl) n

def cost (n : Nat) : Nat := 6*(n)+13+6*(n)+8+6*(n)+8+6*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n))
  change run0 p (cost n) (C n) = some ⟨2,[true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false,true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 16 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case214

namespace Case215

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,3⟩)) (4,true) (some ⟨false,true,1⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨1,[false,false] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true,true],[]⟩

theorem entry : run0 p 11 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (9) ⟨1,[false,false] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true,true],[]⟩ = some ⟨3,[true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true,true],[false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (8*(n)) ⟨3,[true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true,true],[false,true]⟩ = some ⟨3,[true,true,true,true,true,true,true],rep [false,true,false,true,false,true,false,true] (n) ++ [false,true]⟩ := by
  have h := sweepL p 3 [true,true,true,true,true] [] [true,true,true,true,true,true,true,true] [false,true,false,true,false,true,false,true] 8
    (by intro l r; rfl) (n) ([true,true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (9) ⟨3,[true,true,true,true,true,true,true],rep [false,true,false,true,false,true,false,true] (n) ++ [false,true]⟩ = some ⟨5,[true,true],[true,false,true,false,true,false,true] ++ rep [false,true,false,true,false,true,false,true] (n) ++ [false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (16*(n)) ⟨5,[true,true],[true,false,true,false,true,false,true] ++ rep [false,true,false,true,false,true,false,true] (n) ++ [false,true]⟩ = some ⟨5,[true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true],[true,false,true,false,true,false,true,false,true]⟩ := by
  have h := sweepR p 5 [true] [true,false,true,false,true,false,true] [false,true,false,true,false,true,false,true] [true,true,true,true,true,true,true,true] 16
    (by intro l r; rfl) (n) ([true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (18) ⟨5,[true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true],[true,false,true,false,true,false,true,false,true]⟩ = some ⟨1,[false,false,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,false,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true] = [false,false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true,true] := by
  have h1 := expand [false,false,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true] [true] 1 0 n
  change [false,false,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (1*n+0) ++ [true] = [false,false,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] n ++ [true] at h1
  have e1 : [false,false,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true] = [false,false,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] n ++ [true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,false,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true] [true,true] 1 0 n
  change [false,false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (1*n+0) ++ [true,true] = [false,false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] n ++ [true,true] at h2
  have e2 : [false,false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true,true] = [false,false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] n ++ [true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,false,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true] [true] [true] (by rfl) n

def cost (n : Nat) : Nat := 9+8*(n)+9+16*(n)+18

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨1,[false,false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true] (n) ++ [true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 11 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case215

namespace Case216

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨true,false,1⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨3,[],[false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,false,true,false,true,true,false]⟩

theorem entry : run0 p 39 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨3,[],[false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,false,true,false,true,true,false]⟩ = some ⟨4,[false,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,false,true,false,true,true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,false,true,false,true,true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[false,true,false,false,true,false,true,true,false]⟩ := by
  have h := sweepR p 4 [false] [] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false]) ([false,true,false,false,true,false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (7) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[false,true,false,false,true,false,true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (15) ⟨2,[true,true,true,true,true,true,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false,false],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[false,true,false,false,true,false,false,true,false,true,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (10) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[false,true,false,false,true,false,false,true,false,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (18) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false,false],[false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by rfl

theorem s9 (n : Nat) : run0 p (9*(n)) ⟨4,[false,false],[false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[false,true,false,false,true,false,false,true,false,false,true,false,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([false]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s10 (n : Nat) : run0 p (23) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[false,true,false,false,true,false,false,true,false,false,true,false,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[true,true,false]⟩ := by rfl

theorem s11 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [false],[true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([false]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s12 (n : Nat) : run0 p (20) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ = some ⟨3,[],[false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by rfl

theorem final_r (n : Nat) : [false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,false,true,false,true,true,false] := by
  have h1 := expand [false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,false] 1 0 n
  change [false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (1*n+0) ++ [true,true,false] = [false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] at h1
  have e1 : [false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,true,true,false] 1 0 n
  change [false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (1*n+0) ++ [false,true,false,false,true,false,true,true,false] = [false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [false,true,false,false,true,false,true,true,false] at h2
  have e2 : [false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,false,true,false,true,true,false] = [false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [false,true,false,false,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false] [true,true,false] (by rfl) n

def cost (n : Nat) : Nat := 1+9*(n)+7+9*(n)+15+9*(n)+10+9*(n)+18+9*(n)+23+9*(n)+20

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n)) (s9 n)) (s10 n)) (s11 n)) (s12 n))
  change run0 p (cost n) (C n) = some ⟨3,[],[false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,false,true,false,true,true,false]⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 39 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case216

namespace Case217

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨true,false,1⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,rep [true,true,true,true,true,true] (n) ++ [true,true,false],[]⟩

theorem entry : run0 p 5 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (6*(n)) ⟨2,rep [true,true,true,true,true,true] (n) ++ [true,true,false],[]⟩ = some ⟨2,[true,true,false],rep [false,true,false,false,true,false] (n)⟩ := by
  have h := sweepL p 2 [] [] [true,true,true,true,true,true] [false,true,false,false,true,false] 6
    (by intro l r; rfl) (n) ([true,true,false]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s1 (n : Nat) : run0 p (9) ⟨2,[true,true,false],rep [false,true,false,false,true,false] (n)⟩ = some ⟨4,[false,false],[false,true,false] ++ rep [false,true,false,false,true,false] (n)⟩ := by rfl

theorem s2 (n : Nat) : run0 p (6*(n)) ⟨4,[false,false],[false,true,false] ++ rep [false,true,false,false,true,false] (n)⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false],[false,true,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false] [false,true,false,false,true,false] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([false]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s3 (n : Nat) : run0 p (8) ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false],[false,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false],[true]⟩ := by rfl

theorem s4 (n : Nat) : run0 p (6*(n)) ⟨2,[true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false],[true]⟩ = some ⟨2,[true,true,true,true,true,true,true,false],rep [false,true,false,false,true,false] (n) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true] [] [true,true,true,true,true,true] [false,true,false,false,true,false] 6
    (by intro l r; rfl) (n) ([false]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s5 (n : Nat) : run0 p (8) ⟨2,[true,true,true,true,true,true,true,false],rep [false,true,false,false,true,false] (n) ++ [true]⟩ = some ⟨4,[false,false],[false,true,false,false,true,false] ++ rep [false,true,false,false,true,false] (n) ++ [true]⟩ := by rfl

theorem s6 (n : Nat) : run0 p (6*(n)) ⟨4,[false,false],[false,true,false,false,true,false] ++ rep [false,true,false,false,true,false] (n) ++ [true]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false],[false,true,false,false,true,false,true]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false] [false,true,false,false,true,false] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([false]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s7 (n : Nat) : run0 p (7) ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [false],[false,true,false,false,true,false,true]⟩ = some ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false],[]⟩ := by rfl

theorem final_l (n : Nat) : [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false] = [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false] := by
  have h1 := expand [true,true,true,true,true,true,true,true] [true,true,true,true,true,true] [false] 1 0 n
  change [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (1*n+0) ++ [false] = [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [false] at h1
  have e1 : [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false] = [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,false] 1 0 n
  change [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (1*n+0) ++ [true,true,false] = [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,false] at h2
  have e2 : [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false] = [true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true] [false] (by rfl) n

def cost (n : Nat) : Nat := 6*(n)+9+6*(n)+8+6*(n)+8+6*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n))
  change run0 p (cost n) (C n) = some ⟨2,[true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 5 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case217

end BB6.Agent26F412F1Auto
