import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Auto
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord
namespace Case218

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,5⟩)) (4,true) (some ⟨true,true,0⟩)) (5,false) (some ⟨true,true,3⟩)

def C (n : Nat) : Z0 := ⟨3,[],[false,true,true,false,true,false,false,false,false,false,false,false,true] ++ rep [true,false,true] (n) ++ [true,false,true,false,true]⟩

theorem entry : run0 p 255 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (93) ⟨3,[],[false,true,true,false,true,false,false,false,false,false,false,false,true] ++ rep [true,false,true] (n) ++ [true,false,true,false,true]⟩ = some ⟨3,[],[false,true,true,false,true,false,false,false,false,false,false,false,true,true,false,true] ++ rep [true,false,true] (n) ++ [true,false,true,false,true]⟩ := by rfl

def cost (n : Nat) : Nat := 93

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (s0 n)
  change run0 p (cost n) (C n) = some ⟨3,[],[false,true,true,false,true,false,false,false,false,false,false,false,true,true,false,true] ++ rep [true,false,true] (n) ++ [true,false,true,false,true]⟩
  skip
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 255 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case218

namespace Case219

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (0,true) (some ⟨true,true,4⟩)) (1,true) (some ⟨true,false,1⟩)) (4,true) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨1,[false,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩

theorem entry : run0 p 12 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (3) ⟨1,[false,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩ = some ⟨1,rep [true,true,true,true,true,true] (n) ++ [true,true],[true,false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (6*(n)) ⟨1,rep [true,true,true,true,true,true] (n) ++ [true,true],[true,false,true]⟩ = some ⟨1,[true,true],rep [true,true,true,true,true,true] (n) ++ [true,false,true]⟩ := by
  have h := sweepL p 1 [] [] [true,true,true,true,true,true] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true,true]) ([true,false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (5) ⟨1,[true,true],rep [true,true,true,true,true,true] (n) ++ [true,false,true]⟩ = some ⟨4,[true,true,true],[true] ++ rep [true,true,true,true,true,true] (n) ++ [true,false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (6*(n)) ⟨4,[true,true,true],[true] ++ rep [true,true,true,true,true,true] (n) ++ [true,false,true]⟩ = some ⟨4,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[true,true,false,true]⟩ := by
  have h := sweepR p 4 [true] [true] [true,true,true,true,true,true] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true,true]) ([true,false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (4) ⟨4,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[true,true,false,true]⟩ = some ⟨1,[true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (6*(n)) ⟨1,[true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩ = some ⟨1,[true,true,true,true,true,true,true],rep [true,true,true,true,true,true] (n)⟩ := by
  have h := sweepL p 1 [true,true,true,true,true] [] [true,true,true,true,true,true] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (10) ⟨1,[true,true,true,true,true,true,true],rep [true,true,true,true,true,true] (n)⟩ = some ⟨4,[true,true,true],[true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n)⟩ := by rfl

theorem s7 (n : Nat) : run0 p (6*(n)) ⟨4,[true,true,true],[true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n)⟩ = some ⟨4,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[true,true,true,true,true,true]⟩ := by
  have h := sweepR p 4 [true] [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (8) ⟨4,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[true,true,true,true,true,true]⟩ = some ⟨1,[false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩ := by rfl

def cost (n : Nat) : Nat := 3+6*(n)+5+6*(n)+4+6*(n)+10+6*(n)+8

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨1,[false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩
  skip
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 12 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case219

namespace Case220

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (0,true) (some ⟨true,true,4⟩)) (1,true) (some ⟨true,false,3⟩)) (4,true) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨1,rep [true,true,true,true] (n) ++ [true,true,true,true,true,true,true],[]⟩

theorem entry : run0 p 24 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (4*(n)) ⟨1,rep [true,true,true,true] (n) ++ [true,true,true,true,true,true,true],[]⟩ = some ⟨1,[true,true,true,true,true,true,true],rep [true,true,true,true] (n)⟩ := by
  have h := sweepL p 1 [] [] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([true,true,true,true,true,true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s1 (n : Nat) : run0 p (8) ⟨1,[true,true,true,true,true,true,true],rep [true,true,true,true] (n)⟩ = some ⟨4,[true,false],[true,true,true,true,true,true] ++ rep [true,true,true,true] (n)⟩ := by rfl

theorem s2 (n : Nat) : run0 p (4*(n)) ⟨4,[true,false],[true,true,true,true,true,true] ++ rep [true,true,true,true] (n)⟩ = some ⟨4,[true] ++ rep [true,true,true,true] (n) ++ [false],[true,true,true,true,true,true]⟩ := by
  have h := sweepR p 4 [true] [true,true,true,true,true,true] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([false]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s3 (n : Nat) : run0 p (10) ⟨4,[true] ++ rep [true,true,true,true] (n) ++ [false],[true,true,true,true,true,true]⟩ = some ⟨3,[true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [false],[false,true]⟩ := by rfl

theorem s4 (n : Nat) : run0 p (4*(n)) ⟨3,[true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [false],[false,true]⟩ = some ⟨3,[true,true,true,true,true,true,true,false],rep [true,true,true,true] (n) ++ [false,true]⟩ := by
  have h := sweepL p 3 [true,true,true,true,true,true,true] [] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([false]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s5 (n : Nat) : run0 p (10) ⟨3,[true,true,true,true,true,true,true,false],rep [true,true,true,true] (n) ++ [false,true]⟩ = some ⟨4,[true,true,true],[true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [false,true]⟩ := by rfl

theorem s6 (n : Nat) : run0 p (4*(n)) ⟨4,[true,true,true],[true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [false,true]⟩ = some ⟨4,[true] ++ rep [true,true,true,true] (n) ++ [true,true],[true,true,true,true,true,true,false,true]⟩ := by
  have h := sweepR p 4 [true] [true,true,true,true,true,true] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([true,true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s7 (n : Nat) : run0 p (8) ⟨4,[true] ++ rep [true,true,true,true] (n) ++ [true,true],[true,true,true,true,true,true,false,true]⟩ = some ⟨1,[true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true],[]⟩ := by rfl

theorem final_l (n : Nat) : [true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true] = [true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true,true,true,true] := by
  have h1 := expand [true,true,true,true,true,true,true,true,true] [true,true,true,true] [true,true] 1 0 n
  change [true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true,true] = [true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true] at h1
  have e1 : [true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true] = [true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,true,true] [true,true,true,true] [true,true,true,true,true,true,true] 1 0 n
  change [true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true,true,true,true,true,true,true] = [true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true] at h2
  have e2 : [true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true,true,true,true] = [true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,true,true] [true,true,true,true] [true,true,true,true] [true,true,true,true,true] [true,true] (by rfl) n

def cost (n : Nat) : Nat := 4*(n)+8+4*(n)+10+4*(n)+10+4*(n)+8

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n))
  change run0 p (cost n) (C n) = some ⟨1,[true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true,true,true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 24 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case220

namespace Case221

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (0,true) (some ⟨true,false,2⟩)) (1,true) (some ⟨true,false,5⟩)) (4,true) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨1,[false,true,true] ++ rep [true,true,true,true] (n) ++ [true,true],[]⟩

theorem entry : run0 p 12 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨1,[false,true,true] ++ rep [true,true,true,true] (n) ++ [true,true],[]⟩ = some ⟨2,[true,true] ++ rep [true,true,true,true] (n) ++ [true,true],[true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (12*(n)) ⟨2,[true,true] ++ rep [true,true,true,true] (n) ++ [true,true],[true]⟩ = some ⟨2,[true,true,true,true],rep [true,false,true,false] (n) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true] [] [true,true,true,true] [true,false,true,false] 12
    (by intro l r; rfl) (n) ([true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (10) ⟨2,[true,true,true,true],rep [true,false,true,false] (n) ++ [true]⟩ = some ⟨5,[true,true],[true,false,true,false] ++ rep [true,false,true,false] (n) ++ [true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (8*(n)) ⟨5,[true,true],[true,false,true,false] ++ rep [true,false,true,false] (n) ++ [true]⟩ = some ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[true,false,true,false,true]⟩ := by
  have h := sweepR p 5 [true] [true,false,true,false] [true,false,true,false] [true,true,true,true] 8
    (by intro l r; rfl) (n) ([true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (11) ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[true,false,true,false,true]⟩ = some ⟨1,[false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true] := by
  have h1 := expand [false,true,true,true,true,true,true,true] [true,true,true,true] [true] 1 0 n
  change [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true] = [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] at h1
  have e1 : [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true,true,true,true,true,true] [true,true,true,true] [true,true] 1 0 n
  change [false,true,true,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true,true] = [false,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true] at h2
  have e2 : [false,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true] = [false,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,true,true,true,true,true,true] [true,true,true,true] [true,true,true,true] [true] [true] (by rfl) n

def cost (n : Nat) : Nat := 1+12*(n)+10+8*(n)+11

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨1,[false,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 12 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case221

namespace Case222

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],[true,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,true,true,false]⟩

theorem entry : run0 p 28 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (3) ⟨2,[],[true,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,true,true,false]⟩ = some ⟨4,[false,true,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,true,true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (9*(n)) ⟨4,[false,true,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,true,true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[false,true,false,true,true,false]⟩ := by
  have h := sweepR p 4 [false] [] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([true,true,true]) ([false,true,false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (4) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[false,true,false,true,true,false]⟩ = some ⟨2,[true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([true,true,true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (12) ⟨2,[true,true,true,true,true,true,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false,true,true,true],[false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (9*(n)) ⟨4,[false,true,true,true],[false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[false,true,false,false,true,false,true,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([true,true,true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (7) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[false,true,false,false,true,false,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([true,true,true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (15) ⟨2,[true,true,true,true,true,true,true,true,true,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false,true,true,true],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ := by rfl

theorem s9 (n : Nat) : run0 p (9*(n)) ⟨4,[false,true,true,true],[false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false]⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[false,true,false,false,true,false,false,true,false,false]⟩ := by
  have h := sweepR p 4 [false] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,true,true,true,true,true,true,true] 9
    (by intro l r; rfl) (n) ([true,true,true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s10 (n : Nat) : run0 p (20) ⟨4,[false] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[false,true,false,false,true,false,false,true,false,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[true,true,false]⟩ := by rfl

theorem s11 (n : Nat) : run0 p (9*(n)) ⟨2,[true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true] (n) ++ [true,true,true],[true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true] [false,true,false,false,true,false,false,true,false] 9
    (by intro l r; rfl) (n) ([true,true,true]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s12 (n : Nat) : run0 p (15) ⟨2,[true,true,true,true,true,true,true,true,true,true,true,true,true,true],rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ = some ⟨2,[],[true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [true,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,true,true,false] := by
  have h1 := expand [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [true,true,false] 1 0 n
  change [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (1*n+0) ++ [true,true,false] = [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] at h1
  have e1 : [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [true,true,false] = [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [false,true,false,true,true,false] 1 0 n
  change [true,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (1*n+0) ++ [false,true,false,true,true,false] = [true,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [false,true,false,true,true,false] at h2
  have e2 : [true,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,true,true,false] = [true,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [false,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false] [false,true,false] [true,true,false] (by rfl) n

def cost (n : Nat) : Nat := 3+9*(n)+4+9*(n)+12+9*(n)+7+9*(n)+15+9*(n)+20+9*(n)+15

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n)) (s9 n)) (s10 n)) (s11 n)) (s12 n))
  change run0 p (cost n) (C n) = some ⟨2,[],[true,true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] (n) ++ [false,true,false,true,true,false]⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 28 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case222

namespace Case224

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,rep [true,true,true,true,true,true] (n) ++ [true,true,false],[]⟩

theorem entry : run0 p 5 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (6*(n)) ⟨2,rep [true,true,true,true,true,true] (n) ++ [true,true,false],[]⟩ = some ⟨2,[true,true,false],rep [false,true,false,false,true,false] (n)⟩ := by
  have h := sweepL p 2 [] [] [true,true,true,true,true,true] [false,true,false,false,true,false] 6
    (by intro l r; rfl) (n) ([true,true,false]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s1 (n : Nat) : run0 p (6) ⟨2,[true,true,false],rep [false,true,false,false,true,false] (n)⟩ = some ⟨4,[false,true,true,true],rep [false,true,false,false,true,false] (n)⟩ := by rfl

theorem s2 (n : Nat) : run0 p (6*(n)) ⟨4,[false,true,true,true],rep [false,true,false,false,true,false] (n)⟩ = some ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,true],[]⟩ := by
  have h := sweepR p 4 [false] [] [false,true,false,false,true,false] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true,true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s3 (n : Nat) : run0 p (5) ⟨4,[false] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,true],[]⟩ = some ⟨2,[true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,true],[true]⟩ := by rfl

theorem s4 (n : Nat) : run0 p (6*(n)) ⟨2,[true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,true],[true]⟩ = some ⟨2,[true,true,true,true,true,true,true],rep [false,true,false,false,true,false] (n) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,true,true] [] [true,true,true,true,true,true] [false,true,false,false,true,false] 6
    (by intro l r; rfl) (n) ([true,true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s5 (n : Nat) : run0 p (8) ⟨2,[true,true,true,true,true,true,true],rep [false,true,false,false,true,false] (n) ++ [true]⟩ = some ⟨4,[false,false],[false,true,false,false,true,false] ++ rep [false,true,false,false,true,false] (n) ++ [true]⟩ := by rfl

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

def cost (n : Nat) : Nat := 6*(n)+6+6*(n)+5+6*(n)+8+6*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n))
  change run0 p (cost n) (C n) = some ⟨2,[true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true,false],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 5 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case224

namespace Case225

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨true,false,1⟩)) (4,true) (some ⟨true,true,5⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],[true] ++ rep [true,true,true,true,true,true] (n) ++ [true,false]⟩

theorem entry : run0 p 8 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨2,[],[true] ++ rep [true,true,true,true,true,true] (n) ++ [true,false]⟩ = some ⟨5,[true,true],rep [true,true,true,true,true,true] (n) ++ [true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (6*(n)) ⟨5,[true,true],rep [true,true,true,true,true,true] (n) ++ [true,false]⟩ = some ⟨5,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [] [true,true,true,true,true,true] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (7) ⟨5,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,false]⟩ = some ⟨1,[true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (6*(n)) ⟨1,[true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,false,true]⟩ = some ⟨1,[true,true,true],rep [true,true,true,true,true,true] (n) ++ [true,false,true]⟩ := by
  have h := sweepL p 1 [true,true] [] [true,true,true,true,true,true] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true]) ([true,false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (5) ⟨1,[true,true,true],rep [true,true,true,true,true,true] (n) ++ [true,false,true]⟩ = some ⟨5,[true,true],[true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,false,true]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (6*(n)) ⟨5,[true,true],[true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,false,true]⟩ = some ⟨5,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,true,true,true,false,true]⟩ := by
  have h := sweepR p 5 [true] [true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true]) ([true,false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (8) ⟨5,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,true,true,true,false,true]⟩ = some ⟨1,[true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (6*(n)) ⟨1,[true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,false]⟩ = some ⟨1,[true,true,true,true,true,true],rep [true,true,true,true,true,true] (n) ++ [true,false]⟩ := by
  have h := sweepL p 1 [true,true,true,true,true] [] [true,true,true,true,true,true] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (7) ⟨1,[true,true,true,true,true,true],rep [true,true,true,true,true,true] (n) ++ [true,false]⟩ = some ⟨2,[],[true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,false]⟩ := by rfl

def cost (n : Nat) : Nat := 1+6*(n)+7+6*(n)+5+6*(n)+8+6*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨2,[],[true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,false]⟩
  skip
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 8 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case225

namespace Case226

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨true,false,3⟩)) (4,true) (some ⟨true,true,5⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨0,[false] ++ rep [true,true,true,true] (n) ++ [true,true,true,true],[]⟩

theorem entry : run0 p 12 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (3) ⟨0,[false] ++ rep [true,true,true,true] (n) ++ [true,true,true,true],[]⟩ = some ⟨3,rep [true,true,true,true] (n) ++ [true,true,true,true],[false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (4*(n)) ⟨3,rep [true,true,true,true] (n) ++ [true,true,true,true],[false,true]⟩ = some ⟨3,[true,true,true,true],rep [true,true,true,true] (n) ++ [false,true]⟩ := by
  have h := sweepL p 3 [] [] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([true,true,true,true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (5) ⟨3,[true,true,true,true],rep [true,true,true,true] (n) ++ [false,true]⟩ = some ⟨4,[true,false],[true,true,true] ++ rep [true,true,true,true] (n) ++ [false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (4*(n)) ⟨4,[true,false],[true,true,true] ++ rep [true,true,true,true] (n) ++ [false,true]⟩ = some ⟨4,[true] ++ rep [true,true,true,true] (n) ++ [false],[true,true,true,false,true]⟩ := by
  have h := sweepR p 4 [true] [true,true,true] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([false]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (6) ⟨4,[true] ++ rep [true,true,true,true] (n) ++ [false],[true,true,true,false,true]⟩ = some ⟨3,[true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [false],[false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (4*(n)) ⟨3,[true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [false],[false]⟩ = some ⟨3,[true,true,true,true,true,false],rep [true,true,true,true] (n) ++ [false]⟩ := by
  have h := sweepL p 3 [true,true,true,true,true] [] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([false]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (7) ⟨3,[true,true,true,true,true,false],rep [true,true,true,true] (n) ++ [false]⟩ = some ⟨5,[true,true],[true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (4*(n)) ⟨5,[true,true],[true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [false]⟩ = some ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[true,true,true,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [true,true,true,true,true] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (7) ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[true,true,true,true,true,false]⟩ = some ⟨0,[false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true] := by
  have h1 := expand [false,true,true,true,true,true,true,true] [true,true,true,true] [true] 1 0 n
  change [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true] = [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] at h1
  have e1 : [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true,true,true,true] [true,true,true,true] [true,true,true,true] 1 0 n
  change [false,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true,true,true,true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true] at h2
  have e2 : [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,true,true,true,true] [true,true,true,true] [true,true,true,true] [true,true,true] [true] (by rfl) n

def cost (n : Nat) : Nat := 3+4*(n)+5+4*(n)+6+4*(n)+7+4*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨0,[false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 12 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case226

end BB6.Agent26F412F1Auto
