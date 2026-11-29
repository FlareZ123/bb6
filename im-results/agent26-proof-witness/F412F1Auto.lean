import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Auto
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord
namespace Case2

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,false,4⟩) (0,true) (some ⟨false,false,5⟩)) (1,true) (some ⟨true,true,0⟩)) (4,true) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨1,[false] ++ rep [true,true] (2*n+2),[]⟩

theorem entry : run0 p 14 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (2) ⟨1,[false] ++ rep [true,true] (2*n+2),[]⟩ = some ⟨3,[true] ++ rep [true,true] (2*n+1),[false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (8*(2*n+1)) ⟨3,[true] ++ rep [true,true] (2*n+1),[false,true]⟩ = some ⟨3,[true],rep [false,true] (2*n+1) ++ [false,true]⟩ := by
  have h := sweepL p 3 [true] [] [true,true] [false,true] 8
    (by intro l r; rfl) (2*n+1) ([]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (5) ⟨3,[true],rep [false,true] (2*n+1) ++ [false,true]⟩ = some ⟨0,[false,true],[true] ++ rep [false,true] (2*n+1) ++ [false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (2*(2*n+1)) ⟨0,[false,true],[true] ++ rep [false,true] (2*n+1) ++ [false,true]⟩ = some ⟨0,[false] ++ rep [true,true] (2*n+1) ++ [true],[true,false,true]⟩ := by
  have h := sweepR p 0 [false] [true] [false,true] [true,true] 2
    (by intro l r; rfl) (2*n+1) ([true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (5) ⟨0,[false] ++ rep [true,true] (2*n+1) ++ [true],[true,false,true]⟩ = some ⟨1,[false,true,true,true,true,true] ++ rep [true,true] (2*n+1) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true,true] ++ rep [true,true] (2*n+1) ++ [true] = [false] ++ rep [true,true] (2*n+4) := by
  have h1 := expand [false,true,true,true,true,true] [true,true] [true] 2 1 n
  change [false,true,true,true,true,true] ++ rep [true,true] (2*n+1) ++ [true] = [false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true] at h1
  have e1 : [false,true,true,true,true,true] ++ rep [true,true] (2*n+1) ++ [true] = [false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false] [true,true] [] 2 4 n
  change [false] ++ rep [true,true] (2*n+4) ++ [] = [false] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true,true] at h2
  have e2 : [false] ++ rep [true,true] (2*n+4) = [false] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false] [true,true,true,true] [true,true,true,true] [true,true,true,true,true] [true,true,true] (by rfl) n

def cost (n : Nat) : Nat := 2+8*(2*n+1)+5+2*(2*n+1)+5

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨1,[false] ++ rep [true,true] (2*n+4),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 14 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case2

namespace Case3

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,1⟩) (1,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨5,[false] ++ rep [true] (4*n+3),[]⟩

theorem entry : run0 p 13 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (6) ⟨5,[false] ++ rep [true] (4*n+3),[]⟩ = some ⟨4,rep [true] (4*n+2),[false,true,false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (5*(4*n+2)) ⟨4,rep [true] (4*n+2),[false,true,false,true]⟩ = some ⟨4,[],[false,true] ++ rep [false] (4*n+2) ++ [false,true]⟩ := by
  have h := sweepL p 4 [] [false,true] [true] [false] 5
    (by intro l r; rfl) (4*n+2) ([]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (1) ⟨4,[],[false,true] ++ rep [false] (4*n+2) ++ [false,true]⟩ = some ⟨2,[false,true],[true] ++ rep [false] (4*n+2) ++ [false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (3*(4*n+2)) ⟨2,[false,true],[true] ++ rep [false] (4*n+2) ++ [false,true]⟩ = some ⟨2,[false] ++ rep [true] (4*n+2) ++ [true],[true,false,true]⟩ := by
  have h := sweepR p 2 [false] [true] [false] [true] 3
    (by intro l r; rfl) (4*n+2) ([true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (8) ⟨2,[false] ++ rep [true] (4*n+2) ++ [true],[true,false,true]⟩ = some ⟨5,[false,true,true,true,true] ++ rep [true] (4*n+2) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true] ++ rep [true] (4*n+2) ++ [true] = [false] ++ rep [true] (4*n+7) := by
  have h1 := expand [false,true,true,true,true] [true] [true] 4 2 n
  change [false,true,true,true,true] ++ rep [true] (4*n+2) ++ [true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true] at h1
  have e1 : [false,true,true,true,true] ++ rep [true] (4*n+2) ++ [true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false] [true] [] 4 7 n
  change [false] ++ rep [true] (4*n+7) ++ [] = [false] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true] at h2
  have e2 : [false] ++ rep [true] (4*n+7) = [false] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false] [true,true,true,true] [true,true,true,true] [true,true,true,true] [true,true,true] (by rfl) n

def cost (n : Nat) : Nat := 6+5*(4*n+2)+1+3*(4*n+2)+8

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨5,[false] ++ rep [true] (4*n+7),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 13 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case3

namespace Case4

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,1⟩) (1,true) (some ⟨true,false,3⟩)) (4,true) (some ⟨false,false,4⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨0,[false] ++ rep [true,true] (2*n+2),[]⟩

theorem entry : run0 p 16 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (3) ⟨0,[false] ++ rep [true,true] (2*n+2),[]⟩ = some ⟨3,rep [true,true] (2*n+2),[false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (2*(2*n+2)) ⟨3,rep [true,true] (2*n+2),[false,true]⟩ = some ⟨3,[],rep [true,true] (2*n+2) ++ [false,true]⟩ := by
  have h := sweepL p 3 [] [] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n+2) ([]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (1) ⟨3,[],rep [true,true] (2*n+2) ++ [false,true]⟩ = some ⟨4,[true,false],[true] ++ rep [true,true] (2*n+1) ++ [false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (6*(2*n+1)) ⟨4,[true,false],[true] ++ rep [true,true] (2*n+1) ++ [false,true]⟩ = some ⟨4,[true,false] ++ rep [true,true] (2*n+1),[true,false,true]⟩ := by
  have h := sweepR p 4 [true,false] [true] [true,true] [true,true] 6
    (by intro l r; rfl) (2*n+1) ([]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (13) ⟨4,[true,false] ++ rep [true,true] (2*n+1),[true,false,true]⟩ = some ⟨0,[false,true,true,true,true,true,true] ++ rep [true,true] (2*n+1),[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true,true,true] ++ rep [true,true] (2*n+1) = [false] ++ rep [true,true] (2*n+4) := by
  have h1 := expand [false,true,true,true,true,true,true] [true,true] [] 2 1 n
  change [false,true,true,true,true,true,true] ++ rep [true,true] (2*n+1) ++ [] = [false,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true] at h1
  have e1 : [false,true,true,true,true,true,true] ++ rep [true,true] (2*n+1) = [false,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false] [true,true] [] 2 4 n
  change [false] ++ rep [true,true] (2*n+4) ++ [] = [false] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true,true] at h2
  have e2 : [false] ++ rep [true,true] (2*n+4) = [false] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false] [true,true,true,true] [true,true,true,true] [true,true,true,true,true,true] [true,true] (by rfl) n

def cost (n : Nat) : Nat := 3+2*(2*n+2)+1+6*(2*n+1)+13

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨0,[false] ++ rep [true,true] (2*n+4),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 16 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case4

namespace Case7

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,1⟩) (1,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,true,4⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨3,[],[false,true] ++ rep [true,false,true,false,true,false] (n+1)⟩

theorem entry : run0 p 37 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (6) ⟨3,[],[false,true] ++ rep [true,false,true,false,true,false] (n+1)⟩ = some ⟨5,[true,true],[true,false] ++ rep [true,false,true,false,true,false] (n+1)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (12*(n+1)) ⟨5,[true,true],[true,false] ++ rep [true,false,true,false,true,false] (n+1)⟩ = some ⟨5,[true] ++ rep [true,true,true,false,true,false] (n+1) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false] [true,false,true,false,true,false] [true,true,true,false,true,false] 12
    (by intro l r; rfl) (n+1) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (17) ⟨5,[true] ++ rep [true,true,true,false,true,false] (n+1) ++ [true],[true,false]⟩ = some ⟨4,[false,false,true,false] ++ rep [true,true,true,false,true,false] (n+1) ++ [true],[true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (20*(n+1)) ⟨4,[false,false,true,false] ++ rep [true,true,true,false,true,false] (n+1) ++ [true],[true,true,false]⟩ = some ⟨4,[false,false,true,false,true],[true] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false]⟩ := by
  have h := sweepL p 4 [false,false,true,false] [true] [true,true,true,false,true,false] [true,false,true,false,true,false] 20
    (by intro l r; rfl) (n+1) ([true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (11) ⟨4,[false,false,true,false,true],[true] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false]⟩ = some ⟨3,[],[false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false]⟩ := by rfl

theorem final_r (n : Nat) : [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false] = [false,true] ++ rep [true,false,true,false,true,false] (n+2) := by
  have h1 := expand [false,true,true,false,true,false] [true,false,true,false,true,false] [true,false] 1 1 n
  change [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (1*n+1) ++ [true,false] = [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false] at h1
  have e1 : [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false] = [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true] [true,false,true,false,true,false] [] 1 2 n
  change [false,true] ++ rep [true,false,true,false,true,false] (1*n+2) ++ [] = [false,true] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false] at h2
  have e2 : [false,true] ++ rep [true,false,true,false,true,false] (n+2) = [false,true] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,true] [true,false,true,false,true,false] [true,false,true,false,true,false] [true,false,true,false] [true,false,true,false,true,false,true,false] (by rfl) n

def cost (n : Nat) : Nat := 6+12*(n+1)+17+20*(n+1)+11

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨3,[],[false,true] ++ rep [true,false,true,false,true,false] (n+2)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 37 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case7

namespace Case8

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,1⟩) (1,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,true,4⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨3,[],[false,true] ++ rep [true,false,true,false,true,false] (n+1)⟩

theorem entry : run0 p 39 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (6) ⟨3,[],[false,true] ++ rep [true,false,true,false,true,false] (n+1)⟩ = some ⟨5,[true,true],[true,false] ++ rep [true,false,true,false,true,false] (n+1)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (12*(n+1)) ⟨5,[true,true],[true,false] ++ rep [true,false,true,false,true,false] (n+1)⟩ = some ⟨5,[true] ++ rep [true,true,true,false,true,false] (n+1) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false] [true,false,true,false,true,false] [true,true,true,false,true,false] 12
    (by intro l r; rfl) (n+1) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (19) ⟨5,[true] ++ rep [true,true,true,false,true,false] (n+1) ++ [true],[true,false]⟩ = some ⟨4,[false,false,true,false] ++ rep [true,true,true,false,true,false] (n+1) ++ [true],[true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (20*(n+1)) ⟨4,[false,false,true,false] ++ rep [true,true,true,false,true,false] (n+1) ++ [true],[true,true,false]⟩ = some ⟨4,[false,false,true,false,true],[true] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false]⟩ := by
  have h := sweepL p 4 [false,false,true,false] [true] [true,true,true,false,true,false] [true,false,true,false,true,false] 20
    (by intro l r; rfl) (n+1) ([true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (11) ⟨4,[false,false,true,false,true],[true] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false]⟩ = some ⟨3,[],[false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false]⟩ := by rfl

theorem final_r (n : Nat) : [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false] = [false,true] ++ rep [true,false,true,false,true,false] (n+2) := by
  have h1 := expand [false,true,true,false,true,false] [true,false,true,false,true,false] [true,false] 1 1 n
  change [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (1*n+1) ++ [true,false] = [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false] at h1
  have e1 : [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false] = [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true] [true,false,true,false,true,false] [] 1 2 n
  change [false,true] ++ rep [true,false,true,false,true,false] (1*n+2) ++ [] = [false,true] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false] at h2
  have e2 : [false,true] ++ rep [true,false,true,false,true,false] (n+2) = [false,true] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,true] [true,false,true,false,true,false] [true,false,true,false,true,false] [true,false,true,false] [true,false,true,false,true,false,true,false] (by rfl) n

def cost (n : Nat) : Nat := 6+12*(n+1)+19+20*(n+1)+11

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨3,[],[false,true] ++ rep [true,false,true,false,true,false] (n+2)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 39 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case8

namespace Case16

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,5⟩) (0,true) (some ⟨true,false,4⟩)) (1,true) (some ⟨true,false,0⟩)) (5,false) (some ⟨false,false,3⟩)

def C (n : Nat) : Z0 := ⟨0,[],rep [true,true,false,true,true,false] (n+1)⟩

theorem entry : run0 p 25 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (8) ⟨0,[],rep [true,true,false,true,true,false] (n+1)⟩ = some ⟨5,[true,true],[true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] (n)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (24*(n)) ⟨5,[true,true],[true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] (n)⟩ = some ⟨5,[true] ++ rep [true,true,false,false,true,true] (n) ++ [true],[true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,false,true,true] 24
    (by intro l r; rfl) (n) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (37) ⟨5,[true] ++ rep [true,true,false,false,true,true] (n) ++ [true],[true,false,true,true,false,true,true,false]⟩ = some ⟨2,[true,true,true,true,false,false,true,true] ++ rep [true,true,false,false,true,true] (n) ++ [true],[true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (8*(n)) ⟨2,[true,true,true,true,false,false,true,true] ++ rep [true,true,false,false,true,true] (n) ++ [true],[true,true,false]⟩ = some ⟨2,[true,true,true,true,false,false,true,true,true],rep [true,true,false,true,true,false] (n) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,false,false,true,true] [] [true,true,false,false,true,true] [true,true,false,true,true,false] 8
    (by intro l r; rfl) (n) ([true]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (11) ⟨2,[true,true,true,true,false,false,true,true,true],rep [true,true,false,true,true,false] (n) ++ [true,true,false]⟩ = some ⟨0,[],[true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] (n) ++ [true,true,false]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] (n) ++ [true,true,false] = rep [true,true,false,true,true,false] (n+2) := by
  have h1 := expand [true,true,false,true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false] 1 0 n
  change [true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] (1*n+0) ++ [true,true,false] = [true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true,true,false] at h1
  have e1 : [true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] (n) ++ [true,true,false] = [true,true,false,true,true,false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,true,false,true,true,false] [] 1 2 n
  change [] ++ rep [true,true,false,true,true,false] (1*n+2) ++ [] = [] ++ rep [true,true,false,true,true,false] n ++ [true,true,false,true,true,false,true,true,false,true,true,false] at h2
  have e2 : rep [true,true,false,true,true,false] (n+2) = [] ++ rep [true,true,false,true,true,false] n ++ [true,true,false,true,true,false,true,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,true,false,true,true,false] [true,true,false,true,true,false] [true,true,false,true,true,false,true,true,false] [true,true,false] (by rfl) n

def cost (n : Nat) : Nat := 8+24*(n)+37+8*(n)+11

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨0,[],rep [true,true,false,true,true,false] (n+2)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 25 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case16

namespace Case17

def p : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨false,true,5⟩) (4,true) (some ⟨true,false,5⟩)) (5,false) (some ⟨true,false,3⟩)

def C (n : Nat) : Z0 := ⟨1,[],rep [true] (3*n+4)⟩

theorem entry : run0 p 19 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (2) ⟨1,[],rep [true] (3*n+4)⟩ = some ⟨5,[true,true],rep [true] (3*n+4)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (1*(3*n+4)) ⟨5,[true,true],rep [true] (3*n+4)⟩ = some ⟨5,[true] ++ rep [false] (3*n+4) ++ [true],[]⟩ := by
  have h := sweepR p 5 [true] [] [true] [false] 1
    (by intro l r; rfl) (3*n+4) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (1) ⟨5,[true] ++ rep [false] (3*n+4) ++ [true],[]⟩ = some ⟨5,[false,false] ++ rep [false] (3*n+4) ++ [true],[]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (3*(3*n+4)) ⟨5,[false,false] ++ rep [false] (3*n+4) ++ [true],[]⟩ = some ⟨5,[false,false,true],rep [true] (3*n+4)⟩ := by
  have h := sweepL p 5 [false,false] [] [false] [true] 3
    (by intro l r; rfl) (3*n+4) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (5) ⟨5,[false,false,true],rep [true] (3*n+4)⟩ = some ⟨1,[],[true,true,true] ++ rep [true] (3*n+4)⟩ := by rfl

theorem final_r (n : Nat) : [true,true,true] ++ rep [true] (3*n+4) = rep [true] (3*n+7) := by
  have h1 := expand [true,true,true] [true] [] 3 4 n
  change [true,true,true] ++ rep [true] (3*n+4) ++ [] = [true,true,true] ++ rep [true,true,true] n ++ [true,true,true,true] at h1
  have e1 : [true,true,true] ++ rep [true] (3*n+4) = [true,true,true] ++ rep [true,true,true] n ++ [true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true] [] 3 7 n
  change [] ++ rep [true] (3*n+7) ++ [] = [] ++ rep [true,true,true] n ++ [true,true,true,true,true,true,true] at h2
  have e2 : rep [true] (3*n+7) = [] ++ rep [true,true,true] n ++ [true,true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,true,true] [true,true,true] [true,true,true] [true,true,true,true] (by rfl) n

def cost (n : Nat) : Nat := 2+1*(3*n+4)+1+3*(3*n+4)+5

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨1,[],rep [true] (3*n+7)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 19 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case17

namespace Case19

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,false,4⟩) (0,true) (some ⟨true,true,4⟩)) (1,true) (some ⟨true,false,1⟩)) (4,true) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],rep [true,true] (3*n+4)⟩

theorem entry : run0 p 36 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (2) ⟨2,[],rep [true,true] (3*n+4)⟩ = some ⟨4,[true],[true,true] ++ rep [true,true] (3*n+3)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (2*(3*n+3)) ⟨4,[true],[true,true] ++ rep [true,true] (3*n+3)⟩ = some ⟨4,[true] ++ rep [true,true] (3*n+3),[true,true]⟩ := by
  have h := sweepR p 4 [true] [true,true] [true,true] [true,true] 2
    (by intro l r; rfl) (3*n+3) ([]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (7) ⟨4,[true] ++ rep [true,true] (3*n+3),[true,true]⟩ = some ⟨1,[true,true] ++ rep [true,true] (3*n+3),[true,false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (2*(3*n+3)) ⟨1,[true,true] ++ rep [true,true] (3*n+3),[true,false,true]⟩ = some ⟨1,[true,true],rep [true,true] (3*n+3) ++ [true,false,true]⟩ := by
  have h := sweepL p 1 [true,true] [] [true,true] [true,true] 2
    (by intro l r; rfl) (3*n+3) ([]) ([true,false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (5) ⟨1,[true,true],rep [true,true] (3*n+3) ++ [true,false,true]⟩ = some ⟨4,[true],[true,true,true] ++ rep [true,true] (3*n+3) ++ [true,false,true]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (2*(3*n+3)) ⟨4,[true],[true,true,true] ++ rep [true,true] (3*n+3) ++ [true,false,true]⟩ = some ⟨4,[true] ++ rep [true,true] (3*n+3),[true,true,true,true,false,true]⟩ := by
  have h := sweepR p 4 [true] [true,true,true] [true,true] [true,true] 2
    (by intro l r; rfl) (3*n+3) ([]) ([true,false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (6) ⟨4,[true] ++ rep [true,true] (3*n+3),[true,true,true,true,false,true]⟩ = some ⟨1,[true,true,true,true,true,true,true] ++ rep [true,true] (3*n+3),[]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (2*(3*n+3)) ⟨1,[true,true,true,true,true,true,true] ++ rep [true,true] (3*n+3),[]⟩ = some ⟨1,[true,true,true,true,true,true,true],rep [true,true] (3*n+3)⟩ := by
  have h := sweepL p 1 [true,true,true,true,true,true,true] [] [true,true] [true,true] 2
    (by intro l r; rfl) (3*n+3) ([]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (8) ⟨1,[true,true,true,true,true,true,true],rep [true,true] (3*n+3)⟩ = some ⟨2,[],[true,true,true,true,true,true,true,true] ++ rep [true,true] (3*n+3)⟩ := by rfl

theorem final_r (n : Nat) : [true,true,true,true,true,true,true,true] ++ rep [true,true] (3*n+3) = rep [true,true] (3*n+7) := by
  have h1 := expand [true,true,true,true,true,true,true,true] [true,true] [] 3 3 n
  change [true,true,true,true,true,true,true,true] ++ rep [true,true] (3*n+3) ++ [] = [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true,true,true] at h1
  have e1 : [true,true,true,true,true,true,true,true] ++ rep [true,true] (3*n+3) = [true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,true] [] 3 7 n
  change [] ++ rep [true,true] (3*n+7) ++ [] = [] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true,true,true,true,true,true,true,true,true,true,true] at h2
  have e2 : rep [true,true] (3*n+7) = [] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true,true,true,true,true,true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true,true,true] [true,true,true,true,true,true] (by rfl) n

def cost (n : Nat) : Nat := 2+2*(3*n+3)+7+2*(3*n+3)+5+2*(3*n+3)+6+2*(3*n+3)+8

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨2,[],rep [true,true] (3*n+7)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 36 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case19

namespace Case20

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,false,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨1,[],rep [true,false,false] (3*n+4)⟩

theorem entry : run0 p 77 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (5) ⟨1,[],rep [true,false,false] (3*n+4)⟩ = some ⟨4,[true,true,true],[false,false] ++ rep [true,false,false] (3*n+3)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (5*(3*n+3)) ⟨4,[true,true,true],[false,false] ++ rep [true,false,false] (3*n+3)⟩ = some ⟨4,[true] ++ rep [true,true,true] (3*n+3) ++ [true,true],[false,false]⟩ := by
  have h := sweepR p 4 [true] [false,false] [true,false,false] [true,true,true] 5
    (by intro l r; rfl) (3*n+3) ([true,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (12) ⟨4,[true] ++ rep [true,true,true] (3*n+3) ++ [true,true],[false,false]⟩ = some ⟨2,[true,true,true] ++ rep [true,true,true] (3*n+3) ++ [true,true],[true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (3*(3*n+3)) ⟨2,[true,true,true] ++ rep [true,true,true] (3*n+3) ++ [true,true],[true,true,false]⟩ = some ⟨2,[true,true,true,true,true],rep [false,true,false] (3*n+3) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [true,true,true] [] [true,true,true] [false,true,false] 3
    (by intro l r; rfl) (3*n+3) ([true,true]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (9) ⟨2,[true,true,true,true,true],rep [false,true,false] (3*n+3) ++ [true,true,false]⟩ = some ⟨4,[true,true],[true,false,false,true,false] ++ rep [false,true,false] (3*n+3) ++ [true,true,false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (5*(3*n+3)) ⟨4,[true,true],[true,false,false,true,false] ++ rep [false,true,false] (3*n+3) ++ [true,true,false]⟩ = some ⟨4,[true] ++ rep [true,true,true] (3*n+3) ++ [true],[true,false,false,true,false,true,true,false]⟩ := by
  have h := sweepR p 4 [true] [true,false,false,true,false] [false,true,false] [true,true,true] 5
    (by intro l r; rfl) (3*n+3) ([true]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (8) ⟨4,[true] ++ rep [true,true,true] (3*n+3) ++ [true],[true,false,false,true,false,true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true] ++ rep [true,true,true] (3*n+3) ++ [true],[true,false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (3*(3*n+3)) ⟨2,[true,true,true,true,true,true,true] ++ rep [true,true,true] (3*n+3) ++ [true],[true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true],rep [false,true,false] (3*n+3) ++ [true,false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true] [] [true,true,true] [false,true,false] 3
    (by intro l r; rfl) (3*n+3) ([true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (12) ⟨2,[true,true,true,true,true,true,true,true],rep [false,true,false] (3*n+3) ++ [true,false]⟩ = some ⟨4,[true,true],[true,false,false,true,false,false,true,false] ++ rep [false,true,false] (3*n+3) ++ [true,false]⟩ := by rfl

theorem s9 (n : Nat) : run0 p (5*(3*n+3)) ⟨4,[true,true],[true,false,false,true,false,false,true,false] ++ rep [false,true,false] (3*n+3) ++ [true,false]⟩ = some ⟨4,[true] ++ rep [true,true,true] (3*n+3) ++ [true],[true,false,false,true,false,false,true,false,true,false]⟩ := by
  have h := sweepR p 4 [true] [true,false,false,true,false,false,true,false] [false,true,false] [true,true,true] 5
    (by intro l r; rfl) (3*n+3) ([true]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s10 (n : Nat) : run0 p (13) ⟨4,[true] ++ rep [true,true,true] (3*n+3) ++ [true],[true,false,false,true,false,false,true,false,true,false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] (3*n+3) ++ [true],[false]⟩ := by rfl

theorem s11 (n : Nat) : run0 p (3*(3*n+3)) ⟨2,[true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] (3*n+3) ++ [true],[false]⟩ = some ⟨2,[true,true,true,true,true,true,true,true,true,true,true],rep [false,true,false] (3*n+3) ++ [false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true,true,true,true,true] [] [true,true,true] [false,true,false] 3
    (by intro l r; rfl) (3*n+3) ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s12 (n : Nat) : run0 p (11) ⟨2,[true,true,true,true,true,true,true,true,true,true,true],rep [false,true,false] (3*n+3) ++ [false]⟩ = some ⟨1,[],[true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false] (3*n+3) ++ [false]⟩ := by rfl

theorem final_r (n : Nat) : [true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false] (3*n+3) ++ [false] = rep [true,false,false] (3*n+7) := by
  have h1 := expand [true,false,false,true,false,false,true,false,false,true,false] [false,true,false] [false] 3 3 n
  change [true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false] (3*n+3) ++ [false] = [true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [false,true,false,false,true,false,false,true,false,false] at h1
  have e1 : [true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false] (3*n+3) ++ [false] = [true,false,false,true,false,false,true,false,false,true,false] ++ rep [false,true,false,false,true,false,false,true,false] n ++ [false,true,false,false,true,false,false,true,false,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,false,false] [] 3 7 n
  change [] ++ rep [true,false,false] (3*n+7) ++ [] = [] ++ rep [true,false,false,true,false,false,true,false,false] n ++ [true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] at h2
  have e2 : rep [true,false,false] (3*n+7) = [] ++ rep [true,false,false,true,false,false,true,false,false] n ++ [true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false] [true,false,false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false,false,true,false,false] (by rfl) n

def cost (n : Nat) : Nat := 5+5*(3*n+3)+12+3*(3*n+3)+9+5*(3*n+3)+8+3*(3*n+3)+12+5*(3*n+3)+13+3*(3*n+3)+11

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n)) (s9 n)) (s10 n)) (s11 n)) (s12 n))
  change run0 p (cost n) (C n) = some ⟨1,[],rep [true,false,false] (3*n+7)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 77 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case20

namespace Case21

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,false,4⟩) (1,true) (some ⟨false,false,2⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨4,[false] ++ rep [true,true,true] (2*n+1),[]⟩

theorem entry : run0 p 13 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (5) ⟨4,[false] ++ rep [true,true,true] (2*n+1),[]⟩ = some ⟨2,[true,true,true,true] ++ rep [true,true,true] (2*n+1),[true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (3*(2*n+1)) ⟨2,[true,true,true,true] ++ rep [true,true,true] (2*n+1),[true]⟩ = some ⟨2,[true,true,true,true],rep [false,true,false] (2*n+1) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,true,true] [] [true,true,true] [false,true,false] 3
    (by intro l r; rfl) (2*n+1) ([]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (5) ⟨2,[true,true,true,true],rep [false,true,false] (2*n+1) ++ [true]⟩ = some ⟨4,[false,false],[false,true,false] ++ rep [false,true,false] (2*n+1) ++ [true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (5*(2*n+1)) ⟨4,[false,false],[false,true,false] ++ rep [false,true,false] (2*n+1) ++ [true]⟩ = some ⟨4,[false] ++ rep [true,true,true] (2*n+1) ++ [false],[false,true,false,true]⟩ := by
  have h := sweepR p 4 [false] [false,true,false] [false,true,false] [true,true,true] 5
    (by intro l r; rfl) (2*n+1) ([false]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (6) ⟨4,[false] ++ rep [true,true,true] (2*n+1) ++ [false],[false,true,false,true]⟩ = some ⟨2,[true,true,true,true,true] ++ rep [true,true,true] (2*n+1) ++ [false],[]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (3*(2*n+1)) ⟨2,[true,true,true,true,true] ++ rep [true,true,true] (2*n+1) ++ [false],[]⟩ = some ⟨2,[true,true,true,true,true,false],rep [false,true,false] (2*n+1)⟩ := by
  have h := sweepL p 2 [true,true,true,true,true] [] [true,true,true] [false,true,false] 3
    (by intro l r; rfl) (2*n+1) ([false]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (9) ⟨2,[true,true,true,true,true,false],rep [false,true,false] (2*n+1)⟩ = some ⟨4,[true,true],[true,false,false,true,false] ++ rep [false,true,false] (2*n+1)⟩ := by rfl

theorem s7 (n : Nat) : run0 p (5*(2*n+1)) ⟨4,[true,true],[true,false,false,true,false] ++ rep [false,true,false] (2*n+1)⟩ = some ⟨4,[true] ++ rep [true,true,true] (2*n+1) ++ [true],[true,false,false,true,false]⟩ := by
  have h := sweepR p 4 [true] [true,false,false,true,false] [false,true,false] [true,true,true] 5
    (by intro l r; rfl) (2*n+1) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (7) ⟨4,[true] ++ rep [true,true,true] (2*n+1) ++ [true],[true,false,false,true,false]⟩ = some ⟨4,[false,true,true,true,true,true] ++ rep [true,true,true] (2*n+1) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true,true] ++ rep [true,true,true] (2*n+1) ++ [true] = [false] ++ rep [true,true,true] (2*n+3) := by
  have h1 := expand [false,true,true,true,true,true] [true,true,true] [true] 2 1 n
  change [false,true,true,true,true,true] ++ rep [true,true,true] (2*n+1) ++ [true] = [false,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true] at h1
  have e1 : [false,true,true,true,true,true] ++ rep [true,true,true] (2*n+1) ++ [true] = [false,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false] [true,true,true] [] 2 3 n
  change [false] ++ rep [true,true,true] (2*n+3) ++ [] = [false] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true,true,true,true,true,true] at h2
  have e2 : [false] ++ rep [true,true,true] (2*n+3) = [false] ++ rep [true,true,true,true,true,true] n ++ [true,true,true,true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false] [true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true] [true,true,true,true] (by rfl) n

def cost (n : Nat) : Nat := 5+3*(2*n+1)+5+5*(2*n+1)+6+3*(2*n+1)+9+5*(2*n+1)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨4,[false] ++ rep [true,true,true] (2*n+3),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 13 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case21

namespace Case22

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,2⟩) (1,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,false,2⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨5,[false] ++ rep [true,true,true,true] (n+1),[]⟩

theorem entry : run0 p 17 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (9) ⟨5,[false] ++ rep [true,true,true,true] (n+1),[]⟩ = some ⟨2,rep [true,true,true,true] (n+1),[true,true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (4*(n+1)) ⟨2,rep [true,true,true,true] (n+1),[true,true,false]⟩ = some ⟨2,[],rep [true,false,true,false] (n+1) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [] [] [true,true,true,true] [true,false,true,false] 4
    (by intro l r; rfl) (n+1) ([]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (1) ⟨2,[],rep [true,false,true,false] (n+1) ++ [true,true,false]⟩ = some ⟨5,[true,true],[false,true,false] ++ rep [true,false,true,false] (n) ++ [true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (4*(n)) ⟨5,[true,true],[false,true,false] ++ rep [true,false,true,false] (n) ++ [true,true,false]⟩ = some ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[false,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [false,true,false] [true,false,true,false] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([true]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (5) ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[false,true,false,true,true,false]⟩ = some ⟨2,[true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true],[false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (4*(n)) ⟨2,[true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true],[false]⟩ = some ⟨2,[true,true,true,true,true,true,true],rep [true,false,true,false] (n) ++ [false]⟩ := by
  have h := sweepL p 2 [true,true,true,true,true,true] [] [true,true,true,true] [true,false,true,false] 4
    (by intro l r; rfl) (n) ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (8) ⟨2,[true,true,true,true,true,true,true],rep [true,false,true,false] (n) ++ [false]⟩ = some ⟨2,[false,true],[true,false,true,false,true,false] ++ rep [true,false,true,false] (n) ++ [false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (4*(n)) ⟨2,[false,true],[true,false,true,false,true,false] ++ rep [true,false,true,false] (n) ++ [false]⟩ = some ⟨2,[false] ++ rep [true,true,true,true] (n) ++ [true],[true,false,true,false,true,false,false]⟩ := by
  have h := sweepR p 2 [false] [true,false,true,false,true,false] [true,false,true,false] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (7) ⟨2,[false] ++ rep [true,true,true,true] (n) ++ [true],[true,false,true,false,true,false,false]⟩ = some ⟨5,[false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false] ++ rep [true,true,true,true] (n+2) := by
  have h1 := expand [false,true,true,true,true,true,true,true] [true,true,true,true] [true] 1 0 n
  change [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true] = [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] at h1
  have e1 : [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false] [true,true,true,true] [] 1 2 n
  change [false] ++ rep [true,true,true,true] (1*n+2) ++ [] = [false] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true,true] at h2
  have e2 : [false] ++ rep [true,true,true,true] (n+2) = [false] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false] [true,true,true,true] [true,true,true,true] [true,true,true,true,true,true,true] [true] (by rfl) n

def cost (n : Nat) : Nat := 9+4*(n+1)+1+4*(n)+5+4*(n)+8+4*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨5,[false] ++ rep [true,true,true,true] (n+2),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 17 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case22

namespace Case27

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,3⟩) (1,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,false,2⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],rep [true,false,true,false] (2*n+1)⟩

theorem entry : run0 p 13 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨2,[],rep [true,false,true,false] (2*n+1)⟩ = some ⟨5,[true,true],[false,true,false] ++ rep [true,false,true,false] (2*n)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (8*(2*n)) ⟨5,[true,true],[false,true,false] ++ rep [true,false,true,false] (2*n)⟩ = some ⟨5,[true] ++ rep [true,true,true,true] (2*n) ++ [true],[false,true,false]⟩ := by
  have h := sweepR p 5 [true] [false,true,false] [true,false,true,false] [true,true,true,true] 8
    (by intro l r; rfl) (2*n) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (20) ⟨5,[true] ++ rep [true,true,true,true] (2*n) ++ [true],[false,true,false]⟩ = some ⟨2,[true,true,true] ++ rep [true,true,true,true] (2*n) ++ [true],[true,true,false,true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (4*(2*n)) ⟨2,[true,true,true] ++ rep [true,true,true,true] (2*n) ++ [true],[true,true,false,true,true,false]⟩ = some ⟨2,[true,true,true,true],rep [true,false,true,false] (2*n) ++ [true,true,false,true,true,false]⟩ := by
  have h := sweepL p 2 [true,true,true] [] [true,true,true,true] [true,false,true,false] 4
    (by intro l r; rfl) (2*n) ([true]) ([true,true,false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (5) ⟨2,[true,true,true,true],rep [true,false,true,false] (2*n) ++ [true,true,false,true,true,false]⟩ = some ⟨5,[true,true],[false,true,false] ++ rep [true,false,true,false] (2*n) ++ [true,true,false,true,true,false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (8*(2*n)) ⟨5,[true,true],[false,true,false] ++ rep [true,false,true,false] (2*n) ++ [true,true,false,true,true,false]⟩ = some ⟨5,[true] ++ rep [true,true,true,true] (2*n) ++ [true],[false,true,false,true,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [false,true,false] [true,false,true,false] [true,true,true,true] 8
    (by intro l r; rfl) (2*n) ([true]) ([true,true,false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (9) ⟨5,[true] ++ rep [true,true,true,true] (2*n) ++ [true],[false,true,false,true,true,false,true,true,false]⟩ = some ⟨3,[true,true,true,true,true,true] ++ rep [true,true,true,true] (2*n) ++ [true],[false,true,true,false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (4*(2*n)) ⟨3,[true,true,true,true,true,true] ++ rep [true,true,true,true] (2*n) ++ [true],[false,true,true,false]⟩ = some ⟨3,[true,true,true,true,true,true,true],rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ := by
  have h := sweepL p 3 [true,true,true,true,true,true] [] [true,true,true,true] [false,true,false,true] 4
    (by intro l r; rfl) (2*n) ([true]) ([false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (8) ⟨3,[true,true,true,true,true,true,true],rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ = some ⟨5,[true,true],[false,true,false,true,false,true] ++ rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ := by rfl

theorem s9 (n : Nat) : run0 p (8*(2*n)) ⟨5,[true,true],[false,true,false,true,false,true] ++ rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ = some ⟨5,[true] ++ rep [true,true,true,true] (2*n) ++ [true],[false,true,false,true,false,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [false,true,false,true,false,true] [false,true,false,true] [true,true,true,true] 8
    (by intro l r; rfl) (2*n) ([true]) ([false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s10 (n : Nat) : run0 p (17) ⟨5,[true] ++ rep [true,true,true,true] (2*n) ++ [true],[false,true,false,true,false,true,false,true,true,false]⟩ = some ⟨3,[true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (2*n) ++ [true],[false]⟩ := by rfl

theorem s11 (n : Nat) : run0 p (4*(2*n)) ⟨3,[true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (2*n) ++ [true],[false]⟩ = some ⟨3,[true,true,true,true,true,true,true,true,true,true,true],rep [false,true,false,true] (2*n) ++ [false]⟩ := by
  have h := sweepL p 3 [true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true] [false,true,false,true] 4
    (by intro l r; rfl) (2*n) ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s12 (n : Nat) : run0 p (11) ⟨3,[true,true,true,true,true,true,true,true,true,true,true],rep [false,true,false,true] (2*n) ++ [false]⟩ = some ⟨2,[],[true,false,true,false,true,false,true,false,true,false,true] ++ rep [false,true,false,true] (2*n) ++ [false]⟩ := by rfl

theorem final_r (n : Nat) : [true,false,true,false,true,false,true,false,true,false,true] ++ rep [false,true,false,true] (2*n) ++ [false] = rep [true,false,true,false] (2*n+3) := by
  have h1 := expand [true,false,true,false,true,false,true,false,true,false,true] [false,true,false,true] [false] 2 0 n
  change [true,false,true,false,true,false,true,false,true,false,true] ++ rep [false,true,false,true] (2*n+0) ++ [false] = [true,false,true,false,true,false,true,false,true,false,true] ++ rep [false,true,false,true,false,true,false,true] n ++ [false] at h1
  have e1 : [true,false,true,false,true,false,true,false,true,false,true] ++ rep [false,true,false,true] (2*n) ++ [false] = [true,false,true,false,true,false,true,false,true,false,true] ++ rep [false,true,false,true,false,true,false,true] n ++ [false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,false,true,false] [] 2 3 n
  change [] ++ rep [true,false,true,false] (2*n+3) ++ [] = [] ++ rep [true,false,true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false] at h2
  have e2 : rep [true,false,true,false] (2*n+3) = [] ++ rep [true,false,true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,false,true,false,true,false,true,false] [false,true,false,true,false,true,false,true] [true,false,true,false,true,false,true,false,true,false,true] [false] (by rfl) n

def cost (n : Nat) : Nat := 1+8*(2*n)+20+4*(2*n)+5+8*(2*n)+9+4*(2*n)+8+8*(2*n)+17+4*(2*n)+11

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n)) (s9 n)) (s10 n)) (s11 n)) (s12 n))
  change run0 p (cost n) (C n) = some ⟨2,[],rep [true,false,true,false] (2*n+3)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 13 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case27

namespace Case28

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,3⟩) (1,true) (some ⟨false,false,5⟩)) (4,true) (some ⟨false,false,3⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨5,[false] ++ rep [true,true,false,true] (2*n+1),[]⟩

theorem entry : run0 p 18 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (10) ⟨5,[false] ++ rep [true,true,false,true] (2*n+1),[]⟩ = some ⟨3,[true,false,true] ++ rep [true,true,false,true] (2*n),[false,true,true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (18*(2*n)) ⟨3,[true,false,true] ++ rep [true,true,false,true] (2*n),[false,true,true,false]⟩ = some ⟨3,[true,false,true],rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ := by
  have h := sweepL p 3 [true,false,true] [] [true,true,false,true] [false,true,false,true] 18
    (by intro l r; rfl) (2*n) ([]) ([false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (12) ⟨3,[true,false,true],rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ = some ⟨5,[true],[false,true,false,true] ++ rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (6*(2*n)) ⟨5,[true],[false,true,false,true] ++ rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ = some ⟨5,[true] ++ rep [true,true,false,true] (2*n),[false,true,false,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [false,true,false,true] [false,true,false,true] [true,true,false,true] 6
    (by intro l r; rfl) (2*n) ([]) ([false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (9) ⟨5,[true] ++ rep [true,true,false,true] (2*n),[false,true,false,true,false,true,true,false]⟩ = some ⟨3,[false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n),[false,true,false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (18*(2*n)) ⟨3,[false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n),[false,true,false]⟩ = some ⟨3,[false,true,true,true,false,true],[false,true] ++ rep [true,false,true,false] (2*n) ++ [false]⟩ := by
  have h := sweepL p 3 [false,true,true,true,false,true] [false,true] [true,true,false,true] [true,false,true,false] 18
    (by intro l r; rfl) (2*n) ([]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (33) ⟨3,[false,true,true,true,false,true],[false,true] ++ rep [true,false,true,false] (2*n) ++ [false]⟩ = some ⟨5,[true],[false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (2*n) ++ [false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (6*(2*n)) ⟨5,[true],[false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (2*n) ++ [false]⟩ = some ⟨5,[true] ++ rep [true,true,false,true] (2*n),[false,true,false,true,false,true,false,true,false,false]⟩ := by
  have h := sweepR p 5 [true] [false,true,false,true,false,true,false,true,false] [true,false,true,false] [true,true,false,true] 6
    (by intro l r; rfl) (2*n) ([]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (16) ⟨5,[true] ++ rep [true,true,false,true] (2*n),[false,true,false,true,false,true,false,true,false,false]⟩ = some ⟨5,[false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n),[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n) = [false] ++ rep [true,true,false,true] (2*n+3) := by
  have h1 := expand [false,true,true,false,true,true,true,false,true,true,true,false,true] [true,true,false,true] [] 2 0 n
  change [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n+0) ++ [] = [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true,true,true,false,true] n ++ [] at h1
  have e1 : [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n) = [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true,true,true,false,true] n ++ [] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false] [true,true,false,true] [] 2 3 n
  change [false] ++ rep [true,true,false,true] (2*n+3) ++ [] = [false] ++ rep [true,true,false,true,true,true,false,true] n ++ [true,true,false,true,true,true,false,true,true,true,false,true] at h2
  have e2 : [false] ++ rep [true,true,false,true] (2*n+3) = [false] ++ rep [true,true,false,true,true,true,false,true] n ++ [true,true,false,true,true,true,false,true,true,true,false,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false] [true,true,false,true,true,true,false,true] [true,true,false,true,true,true,false,true] [true,true,false,true,true,true,false,true,true,true,false,true] [] (by rfl) n

def cost (n : Nat) : Nat := 10+18*(2*n)+12+6*(2*n)+9+18*(2*n)+33+6*(2*n)+16

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨5,[false] ++ rep [true,true,false,true] (2*n+3),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 18 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case28

namespace Case29

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,3⟩) (1,true) (some ⟨false,false,5⟩)) (4,true) (some ⟨true,true,2⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨5,[false] ++ rep [true,true,false,true] (2*n+1),[]⟩

theorem entry : run0 p 16 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (10) ⟨5,[false] ++ rep [true,true,false,true] (2*n+1),[]⟩ = some ⟨3,[true,false,true] ++ rep [true,true,false,true] (2*n),[false,true,true,false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (18*(2*n)) ⟨3,[true,false,true] ++ rep [true,true,false,true] (2*n),[false,true,true,false]⟩ = some ⟨3,[true,false,true],rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ := by
  have h := sweepL p 3 [true,false,true] [] [true,true,false,true] [false,true,false,true] 18
    (by intro l r; rfl) (2*n) ([]) ([false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (12) ⟨3,[true,false,true],rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ = some ⟨5,[true],[false,true,false,true] ++ rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (4*(2*n)) ⟨5,[true],[false,true,false,true] ++ rep [false,true,false,true] (2*n) ++ [false,true,true,false]⟩ = some ⟨5,[true] ++ rep [true,true,false,true] (2*n),[false,true,false,true,false,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [false,true,false,true] [false,true,false,true] [true,true,false,true] 4
    (by intro l r; rfl) (2*n) ([]) ([false,true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (7) ⟨5,[true] ++ rep [true,true,false,true] (2*n),[false,true,false,true,false,true,true,false]⟩ = some ⟨2,[true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n),[false]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (18*(2*n)) ⟨2,[true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n),[false]⟩ = some ⟨2,[true,true,false,true,true,true,false,true],rep [true,false,true,false] (2*n) ++ [false]⟩ := by
  have h := sweepL p 2 [true,true,false,true,true,true,false,true] [] [true,true,false,true] [true,false,true,false] 18
    (by intro l r; rfl) (2*n) ([]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (31) ⟨2,[true,true,false,true,true,true,false,true],rep [true,false,true,false] (2*n) ++ [false]⟩ = some ⟨5,[true],[false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (2*n) ++ [false]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (4*(2*n)) ⟨5,[true],[false,true,false,true,false,true,false,true,false] ++ rep [true,false,true,false] (2*n) ++ [false]⟩ = some ⟨5,[true] ++ rep [true,true,false,true] (2*n),[false,true,false,true,false,true,false,true,false,false]⟩ := by
  have h := sweepR p 5 [true] [false,true,false,true,false,true,false,true,false] [true,false,true,false] [true,true,false,true] 4
    (by intro l r; rfl) (2*n) ([]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (12) ⟨5,[true] ++ rep [true,true,false,true] (2*n),[false,true,false,true,false,true,false,true,false,false]⟩ = some ⟨5,[false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n),[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n) = [false] ++ rep [true,true,false,true] (2*n+3) := by
  have h1 := expand [false,true,true,false,true,true,true,false,true,true,true,false,true] [true,true,false,true] [] 2 0 n
  change [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n+0) ++ [] = [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true,true,true,false,true] n ++ [] at h1
  have e1 : [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true] (2*n) = [false,true,true,false,true,true,true,false,true,true,true,false,true] ++ rep [true,true,false,true,true,true,false,true] n ++ [] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false] [true,true,false,true] [] 2 3 n
  change [false] ++ rep [true,true,false,true] (2*n+3) ++ [] = [false] ++ rep [true,true,false,true,true,true,false,true] n ++ [true,true,false,true,true,true,false,true,true,true,false,true] at h2
  have e2 : [false] ++ rep [true,true,false,true] (2*n+3) = [false] ++ rep [true,true,false,true,true,true,false,true] n ++ [true,true,false,true,true,true,false,true,true,true,false,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false] [true,true,false,true,true,true,false,true] [true,true,false,true,true,true,false,true] [true,true,false,true,true,true,false,true,true,true,false,true] [] (by rfl) n

def cost (n : Nat) : Nat := 10+18*(2*n)+12+4*(2*n)+7+18*(2*n)+31+4*(2*n)+12

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨5,[false] ++ rep [true,true,false,true] (2*n+3),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 16 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case29

namespace Case30

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,3⟩) (1,true) (some ⟨false,false,5⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨3,[],[false,true] ++ rep [true,false,true,false,true,false] (n+1)⟩

theorem entry : run0 p 45 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (9) ⟨3,[],[false,true] ++ rep [true,false,true,false,true,false] (n+1)⟩ = some ⟨5,[true],[false,true,false] ++ rep [true,false,true,false,true,false] (n+1)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (14*(n+1)) ⟨5,[true],[false,true,false] ++ rep [true,false,true,false,true,false] (n+1)⟩ = some ⟨5,[true] ++ rep [true,true,false,true,false,true] (n+1),[false,true,false]⟩ := by
  have h := sweepR p 5 [true] [false,true,false] [true,false,true,false,true,false] [true,true,false,true,false,true] 14
    (by intro l r; rfl) (n+1) ([]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (21) ⟨5,[true] ++ rep [true,true,false,true,false,true] (n+1),[false,true,false]⟩ = some ⟨3,[false,true,false,true] ++ rep [true,true,false,true,false,true] (n+1),[false,true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (24*(n+1)) ⟨3,[false,true,false,true] ++ rep [true,true,false,true,false,true] (n+1),[false,true,true,false]⟩ = some ⟨3,[false,true,false,true],[false,true] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false]⟩ := by
  have h := sweepL p 3 [false,true,false,true] [false,true] [true,true,false,true,false,true] [true,false,true,false,true,false] 24
    (by intro l r; rfl) (n+1) ([]) ([true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (12) ⟨3,[false,true,false,true],[false,true] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false]⟩ = some ⟨3,[],[false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false]⟩ := by rfl

theorem final_r (n : Nat) : [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false] = [false,true] ++ rep [true,false,true,false,true,false] (n+2) := by
  have h1 := expand [false,true,true,false,true,false] [true,false,true,false,true,false] [true,false] 1 1 n
  change [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (1*n+1) ++ [true,false] = [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false] at h1
  have e1 : [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] (n+1) ++ [true,false] = [false,true,true,false,true,false] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true] [true,false,true,false,true,false] [] 1 2 n
  change [false,true] ++ rep [true,false,true,false,true,false] (1*n+2) ++ [] = [false,true] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false] at h2
  have e2 : [false,true] ++ rep [true,false,true,false,true,false] (n+2) = [false,true] ++ rep [true,false,true,false,true,false] n ++ [true,false,true,false,true,false,true,false,true,false,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,true] [true,false,true,false,true,false] [true,false,true,false,true,false] [true,false,true,false] [true,false,true,false,true,false,true,false] (by rfl) n

def cost (n : Nat) : Nat := 9+14*(n+1)+21+24*(n+1)+12

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨3,[],[false,true] ++ rep [true,false,true,false,true,false] (n+2)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 45 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case30

namespace Case36

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (0,true) (some ⟨false,true,3⟩)) (1,true) (some ⟨false,true,3⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],rep [true,true,false] (n+1)⟩

theorem entry : run0 p 8 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨2,[],rep [true,true,false] (n+1)⟩ = some ⟨5,[true,true],[true,false] ++ rep [true,true,false] (n)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (7*(n)) ⟨5,[true,true],[true,false] ++ rep [true,true,false] (n)⟩ = some ⟨5,[true] ++ rep [true,true,true] (n) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false] [true,true,false] [true,true,true] 7
    (by intro l r; rfl) (n) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (9) ⟨5,[true] ++ rep [true,true,true] (n) ++ [true],[true,false]⟩ = some ⟨3,[true,false,true,true] ++ rep [true,true,true] (n) ++ [true],[false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (5*(n)) ⟨3,[true,false,true,true] ++ rep [true,true,true] (n) ++ [true],[false]⟩ = some ⟨3,[true,false,true,true,true],rep [false,true,true] (n) ++ [false]⟩ := by
  have h := sweepL p 3 [true,false,true,true] [] [true,true,true] [false,true,true] 5
    (by intro l r; rfl) (n) ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (7) ⟨3,[true,false,true,true,true],rep [false,true,true] (n) ++ [false]⟩ = some ⟨2,[],[true,true,false,true,true] ++ rep [false,true,true] (n) ++ [false]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,true,true] ++ rep [false,true,true] (n) ++ [false] = rep [true,true,false] (n+2) := by
  have h1 := expand [true,true,false,true,true] [false,true,true] [false] 1 0 n
  change [true,true,false,true,true] ++ rep [false,true,true] (1*n+0) ++ [false] = [true,true,false,true,true] ++ rep [false,true,true] n ++ [false] at h1
  have e1 : [true,true,false,true,true] ++ rep [false,true,true] (n) ++ [false] = [true,true,false,true,true] ++ rep [false,true,true] n ++ [false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,true,false] [] 1 2 n
  change [] ++ rep [true,true,false] (1*n+2) ++ [] = [] ++ rep [true,true,false] n ++ [true,true,false,true,true,false] at h2
  have e2 : rep [true,true,false] (n+2) = [] ++ rep [true,true,false] n ++ [true,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,true,false] [false,true,true] [true,true,false,true,true] [false] (by rfl) n

def cost (n : Nat) : Nat := 1+7*(n)+9+5*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨2,[],rep [true,true,false] (n+2)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 8 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case36

namespace Case37

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨false,true,3⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],rep [true,true,false] (n+1)⟩

theorem entry : run0 p 8 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨2,[],rep [true,true,false] (n+1)⟩ = some ⟨5,[true,true],[true,false] ++ rep [true,true,false] (n)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (9*(n)) ⟨5,[true,true],[true,false] ++ rep [true,true,false] (n)⟩ = some ⟨5,[true] ++ rep [true,true,true] (n) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false] [true,true,false] [true,true,true] 9
    (by intro l r; rfl) (n) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (9) ⟨5,[true] ++ rep [true,true,true] (n) ++ [true],[true,false]⟩ = some ⟨3,[true,false,true,true] ++ rep [true,true,true] (n) ++ [true],[false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (5*(n)) ⟨3,[true,false,true,true] ++ rep [true,true,true] (n) ++ [true],[false]⟩ = some ⟨3,[true,false,true,true,true],rep [false,true,true] (n) ++ [false]⟩ := by
  have h := sweepL p 3 [true,false,true,true] [] [true,true,true] [false,true,true] 5
    (by intro l r; rfl) (n) ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (7) ⟨3,[true,false,true,true,true],rep [false,true,true] (n) ++ [false]⟩ = some ⟨2,[],[true,true,false,true,true] ++ rep [false,true,true] (n) ++ [false]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,true,true] ++ rep [false,true,true] (n) ++ [false] = rep [true,true,false] (n+2) := by
  have h1 := expand [true,true,false,true,true] [false,true,true] [false] 1 0 n
  change [true,true,false,true,true] ++ rep [false,true,true] (1*n+0) ++ [false] = [true,true,false,true,true] ++ rep [false,true,true] n ++ [false] at h1
  have e1 : [true,true,false,true,true] ++ rep [false,true,true] (n) ++ [false] = [true,true,false,true,true] ++ rep [false,true,true] n ++ [false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,true,false] [] 1 2 n
  change [] ++ rep [true,true,false] (1*n+2) ++ [] = [] ++ rep [true,true,false] n ++ [true,true,false,true,true,false] at h2
  have e2 : rep [true,true,false] (n+2) = [] ++ rep [true,true,false] n ++ [true,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,true,false] [false,true,true] [true,true,false,true,true] [false] (by rfl) n

def cost (n : Nat) : Nat := 1+9*(n)+9+5*(n)+7

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨2,[],rep [true,true,false] (n+2)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 8 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case37

namespace Case38

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (0,true) (some ⟨false,true,3⟩)) (1,true) (some ⟨true,false,2⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],rep [true,true,false] (n+1)⟩

theorem entry : run0 p 8 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨2,[],rep [true,true,false] (n+1)⟩ = some ⟨5,[true,true],[true,false] ++ rep [true,true,false] (n)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (7*(n)) ⟨5,[true,true],[true,false] ++ rep [true,true,false] (n)⟩ = some ⟨5,[true] ++ rep [true,true,true] (n) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false] [true,true,false] [true,true,true] 7
    (by intro l r; rfl) (n) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (11) ⟨5,[true] ++ rep [true,true,true] (n) ++ [true],[true,false]⟩ = some ⟨2,[true,true] ++ rep [true,true,true] (n) ++ [true],[true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (3*(n)) ⟨2,[true,true] ++ rep [true,true,true] (n) ++ [true],[true,true,false]⟩ = some ⟨2,[true,true,true],rep [true,true,false] (n) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [true,true] [] [true,true,true] [true,true,false] 3
    (by intro l r; rfl) (n) ([true]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (3) ⟨2,[true,true,true],rep [true,true,false] (n) ++ [true,true,false]⟩ = some ⟨2,[],[true,true,false] ++ rep [true,true,false] (n) ++ [true,true,false]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false] ++ rep [true,true,false] (n) ++ [true,true,false] = rep [true,true,false] (n+2) := by
  have h1 := expand [true,true,false] [true,true,false] [true,true,false] 1 0 n
  change [true,true,false] ++ rep [true,true,false] (1*n+0) ++ [true,true,false] = [true,true,false] ++ rep [true,true,false] n ++ [true,true,false] at h1
  have e1 : [true,true,false] ++ rep [true,true,false] (n) ++ [true,true,false] = [true,true,false] ++ rep [true,true,false] n ++ [true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,true,false] [] 1 2 n
  change [] ++ rep [true,true,false] (1*n+2) ++ [] = [] ++ rep [true,true,false] n ++ [true,true,false,true,true,false] at h2
  have e2 : rep [true,true,false] (n+2) = [] ++ rep [true,true,false] n ++ [true,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,true,false] [true,true,false] [true,true,false] [true,true,false] (by rfl) n

def cost (n : Nat) : Nat := 1+7*(n)+11+3*(n)+3

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨2,[],rep [true,true,false] (n+2)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 8 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case38

namespace Case39

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (0,true) (some ⟨true,true,3⟩)) (1,true) (some ⟨true,false,2⟩)) (5,false) (some ⟨false,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],rep [true,true,false] (n+1)⟩

theorem entry : run0 p 8 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨2,[],rep [true,true,false] (n+1)⟩ = some ⟨5,[true,true],[true,false] ++ rep [true,true,false] (n)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (7*(n)) ⟨5,[true,true],[true,false] ++ rep [true,true,false] (n)⟩ = some ⟨5,[true] ++ rep [true,true,true] (n) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false] [true,true,false] [true,true,true] 7
    (by intro l r; rfl) (n) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (11) ⟨5,[true] ++ rep [true,true,true] (n) ++ [true],[true,false]⟩ = some ⟨2,[true,true] ++ rep [true,true,true] (n) ++ [true],[true,true,false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (3*(n)) ⟨2,[true,true] ++ rep [true,true,true] (n) ++ [true],[true,true,false]⟩ = some ⟨2,[true,true,true],rep [true,true,false] (n) ++ [true,true,false]⟩ := by
  have h := sweepL p 2 [true,true] [] [true,true,true] [true,true,false] 3
    (by intro l r; rfl) (n) ([true]) ([true,true,false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (3) ⟨2,[true,true,true],rep [true,true,false] (n) ++ [true,true,false]⟩ = some ⟨2,[],[true,true,false] ++ rep [true,true,false] (n) ++ [true,true,false]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false] ++ rep [true,true,false] (n) ++ [true,true,false] = rep [true,true,false] (n+2) := by
  have h1 := expand [true,true,false] [true,true,false] [true,true,false] 1 0 n
  change [true,true,false] ++ rep [true,true,false] (1*n+0) ++ [true,true,false] = [true,true,false] ++ rep [true,true,false] n ++ [true,true,false] at h1
  have e1 : [true,true,false] ++ rep [true,true,false] (n) ++ [true,true,false] = [true,true,false] ++ rep [true,true,false] n ++ [true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,true,false] [] 1 2 n
  change [] ++ rep [true,true,false] (1*n+2) ++ [] = [] ++ rep [true,true,false] n ++ [true,true,false,true,true,false] at h2
  have e2 : rep [true,true,false] (n+2) = [] ++ rep [true,true,false] n ++ [true,true,false,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,true,false] [true,true,false] [true,true,false] [true,true,false] (by rfl) n

def cost (n : Nat) : Nat := 1+7*(n)+11+3*(n)+3

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨2,[],rep [true,true,false] (n+2)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 8 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case39

namespace Case40

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (0,true) (some ⟨true,false,3⟩)) (1,true) (some ⟨true,false,0⟩)) (5,false) (some ⟨true,false,1⟩)

def C (n : Nat) : Z0 := ⟨5,rep [true,true,true] (n+2),[]⟩

theorem entry : run0 p 21 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (2) ⟨5,rep [true,true,true] (n+2),[]⟩ = some ⟨1,[true,true,true] ++ rep [true,true,true] (n+1),[true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (3*(n+1)) ⟨1,[true,true,true] ++ rep [true,true,true] (n+1),[true]⟩ = some ⟨1,[true,true,true],rep [true,true,true] (n+1) ++ [true]⟩ := by
  have h := sweepL p 1 [true,true,true] [] [true,true,true] [true,true,true] 3
    (by intro l r; rfl) (n+1) ([]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (5) ⟨1,[true,true,true],rep [true,true,true] (n+1) ++ [true]⟩ = some ⟨5,[true,true],[true,true,true] ++ rep [true,true,true] (n+1) ++ [true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (3*(n+1)) ⟨5,[true,true],[true,true,true] ++ rep [true,true,true] (n+1) ++ [true]⟩ = some ⟨5,[true] ++ rep [true,true,true] (n+1) ++ [true],[true,true,true,true]⟩ := by
  have h := sweepR p 5 [true] [true,true,true] [true,true,true] [true,true,true] 3
    (by intro l r; rfl) (n+1) ([true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (4) ⟨5,[true] ++ rep [true,true,true] (n+1) ++ [true],[true,true,true,true]⟩ = some ⟨5,[true,true,true,true,true] ++ rep [true,true,true] (n+1) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [true,true,true,true,true] ++ rep [true,true,true] (n+1) ++ [true] = rep [true,true,true] (n+3) := by
  have h1 := expand [true,true,true,true,true] [true,true,true] [true] 1 1 n
  change [true,true,true,true,true] ++ rep [true,true,true] (1*n+1) ++ [true] = [true,true,true,true,true] ++ rep [true,true,true] n ++ [true,true,true,true] at h1
  have e1 : [true,true,true,true,true] ++ rep [true,true,true] (n+1) ++ [true] = [true,true,true,true,true] ++ rep [true,true,true] n ++ [true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,true,true] [] 1 3 n
  change [] ++ rep [true,true,true] (1*n+3) ++ [] = [] ++ rep [true,true,true] n ++ [true,true,true,true,true,true,true,true,true] at h2
  have e2 : rep [true,true,true] (n+3) = [] ++ rep [true,true,true] n ++ [true,true,true,true,true,true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,true,true] [true,true,true] [true,true,true,true,true] [true,true,true,true] (by rfl) n

def cost (n : Nat) : Nat := 2+3*(n+1)+5+3*(n+1)+4

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨5,rep [true,true,true] (n+3),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 21 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case40

namespace Case41

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (1,true) (some ⟨true,false,3⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,rep [true,true] (2*n+1) ++ [false],[]⟩

theorem entry : run0 p 5 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (1) ⟨2,rep [true,true] (2*n+1) ++ [false],[]⟩ = some ⟨3,[true] ++ rep [true,true] (2*n) ++ [false],[false]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (2*(2*n)) ⟨3,[true] ++ rep [true,true] (2*n) ++ [false],[false]⟩ = some ⟨3,[true,false],rep [true,true] (2*n) ++ [false]⟩ := by
  have h := sweepL p 3 [true] [] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (3) ⟨3,[true,false],rep [true,true] (2*n) ++ [false]⟩ = some ⟨5,[true,true],[true] ++ rep [true,true] (2*n) ++ [false]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (2*(2*n)) ⟨5,[true,true],[true] ++ rep [true,true] (2*n) ++ [false]⟩ = some ⟨5,[true] ++ rep [true,true] (2*n) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (6) ⟨5,[true] ++ rep [true,true] (2*n) ++ [true],[true,false]⟩ = some ⟨3,[true,true,true] ++ rep [true,true] (2*n) ++ [true],[false,true]⟩ := by rfl

theorem s5 (n : Nat) : run0 p (2*(2*n)) ⟨3,[true,true,true] ++ rep [true,true] (2*n) ++ [true],[false,true]⟩ = some ⟨3,[true,true,true,true],rep [true,true] (2*n) ++ [false,true]⟩ := by
  have h := sweepL p 3 [true,true,true] [] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (5) ⟨3,[true,true,true,true],rep [true,true] (2*n) ++ [false,true]⟩ = some ⟨4,[true,false],[true,true,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (2*(2*n)) ⟨4,[true,false],[true,true,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ = some ⟨4,[true] ++ rep [true,true] (2*n) ++ [false],[true,true,true,false,true]⟩ := by
  have h := sweepR p 4 [true] [true,true,true] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (5) ⟨4,[true] ++ rep [true,true] (2*n) ++ [false],[true,true,true,false,true]⟩ = some ⟨2,[true,true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false],[]⟩ := by rfl

theorem final_l (n : Nat) : [true,true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false] = rep [true,true] (2*n+3) ++ [false] := by
  have h1 := expand [true,true,true,true,true,true] [true,true] [false] 2 0 n
  change [true,true,true,true,true,true] ++ rep [true,true] (2*n+0) ++ [false] = [true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [false] at h1
  have e1 : [true,true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false] = [true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [] [true,true] [false] 2 3 n
  change [] ++ rep [true,true] (2*n+3) ++ [false] = [] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,false] at h2
  have e2 : rep [true,true] (2*n+3) ++ [false] = [] ++ rep [true,true,true,true] n ++ [true,true,true,true,true,true,false] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [] [true,true,true,true] [true,true,true,true] [true,true,true,true,true,true] [false] (by rfl) n

def cost (n : Nat) : Nat := 1+2*(2*n)+3+2*(2*n)+6+2*(2*n)+5+2*(2*n)+5

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨2,rep [true,true] (2*n+3) ++ [false],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 5 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case41

end BB6.Agent26F412F1Auto
