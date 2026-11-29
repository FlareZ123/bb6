import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Auto
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord
namespace Case201

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨false,true,1⟩)) (1,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,false,4⟩)

def C (n : Nat) : Z0 := ⟨0,[false,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩

theorem entry : run0 p 14 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (5) ⟨0,[false,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩ = some ⟨4,rep [true,true,true,true,true,true] (n) ++ [true,true],[false,true,false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (6*(n)) ⟨4,rep [true,true,true,true,true,true] (n) ++ [true,true],[false,true,false,true]⟩ = some ⟨4,[true,true],rep [true,true,true,true,true,true] (n) ++ [false,true,false,true]⟩ := by
  have h := sweepL p 4 [] [] [true,true,true,true,true,true] [true,true,true,true,true,true] 6
    (by intro l r; rfl) (n) ([true,true]) ([false,true,false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (10) ⟨4,[true,true],rep [true,true,true,true,true,true] (n) ++ [false,true,false,true]⟩ = some ⟨2,[false,true,true],[true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (10*(n)) ⟨2,[false,true,true],[true,true] ++ rep [true,true,true,true,true,true] (n) ++ [false,true,false,true]⟩ = some ⟨2,[false] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[true,true,false,true,false,true]⟩ := by
  have h := sweepR p 2 [false] [true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] 10
    (by intro l r; rfl) (n) ([true,true]) ([false,true,false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (14) ⟨2,[false] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[true,true,false,true,false,true]⟩ = some ⟨0,[false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩ := by rfl

def cost (n : Nat) : Nat := 5+6*(n)+10+10*(n)+14

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨0,[false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩
  skip
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 14 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case201

namespace Case202

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨false,true,1⟩)) (1,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,false,0⟩)

def C (n : Nat) : Z0 := ⟨1,[false,true] ++ rep [true,true,true,true] (n),[]⟩

theorem entry : run0 p 1 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (20*(n)) ⟨1,[false,true] ++ rep [true,true,true,true] (n),[]⟩ = some ⟨1,[false,true],rep [true,false,true,false] (n)⟩ := by
  have h := sweepL p 1 [false,true] [] [true,true,true,true] [true,false,true,false] 20
    (by intro l r; rfl) (n) ([]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s1 (n : Nat) : run0 p (8) ⟨1,[false,true],rep [true,false,true,false] (n)⟩ = some ⟨5,[true,true],[true,false] ++ rep [true,false,true,false] (n)⟩ := by rfl

theorem s2 (n : Nat) : run0 p (8*(n)) ⟨5,[true,true],[true,false] ++ rep [true,false,true,false] (n)⟩ = some ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false] [true,false,true,false] [true,true,true,true] 8
    (by intro l r; rfl) (n) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s3 (n : Nat) : run0 p (6) ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[true,false]⟩ = some ⟨1,[false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false,true,true,true,true,true] ++ rep [true,true,true,true] (n) := by
  have h1 := expand [false,true,true,true,true] [true,true,true,true] [true] 1 0 n
  change [false,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] at h1
  have e1 : [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true,true,true,true,true] [true,true,true,true] [] 1 0 n
  change [false,true,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [] = [false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [] at h2
  have e2 : [false,true,true,true,true,true] ++ rep [true,true,true,true] (n) = [false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  exact extendPrefix [false,true,true,true,true] [true,true,true,true] [true,true,true,true] [true] [] (by rfl) n

def cost (n : Nat) : Nat := 20*(n)+8+8*(n)+6

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n))
  change run0 p (cost n) (C n) = some ⟨1,[false,true,true,true,true,true] ++ rep [true,true,true,true] (n),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 1 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case202

namespace Case203

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨false,true,1⟩)) (1,true) (some ⟨true,false,3⟩)) (4,true) (some ⟨false,true,2⟩)

def C (n : Nat) : Z0 := ⟨0,[false] ++ rep [true,true,true,true] (n) ++ [true,true,true,true],[]⟩

theorem entry : run0 p 14 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (3) ⟨0,[false] ++ rep [true,true,true,true] (n) ++ [true,true,true,true],[]⟩ = some ⟨3,rep [true,true,true,true] (n) ++ [true,true,true,true],[false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (4*(n)) ⟨3,rep [true,true,true,true] (n) ++ [true,true,true,true],[false,true]⟩ = some ⟨3,[true,true,true,true],rep [true,true,true,true] (n) ++ [false,true]⟩ := by
  have h := sweepL p 3 [] [] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([true,true,true,true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (5) ⟨3,[true,true,true,true],rep [true,true,true,true] (n) ++ [false,true]⟩ = some ⟨4,[true,false],[true,true,true] ++ rep [true,true,true,true] (n) ++ [false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (16*(n)) ⟨4,[true,false],[true,true,true] ++ rep [true,true,true,true] (n) ++ [false,true]⟩ = some ⟨4,[true,false] ++ rep [true,true,true,true] (n),[true,true,true,false,true]⟩ := by
  have h := sweepR p 4 [true,false] [true,true,true] [true,true,true,true] [true,true,true,true] 16
    (by intro l r; rfl) (n) ([]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (21) ⟨4,[true,false] ++ rep [true,true,true,true] (n),[true,true,true,false,true]⟩ = some ⟨0,[false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n),[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) = [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true] := by
  have h1 := expand [false,true,true,true,true,true,true,true,true] [true,true,true,true] [] 1 0 n
  change [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [] = [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [] at h1
  have e1 : [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) = [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true,true,true,true] [true,true,true,true] [true,true,true,true] 1 0 n
  change [false,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true,true,true,true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true] at h2
  have e2 : [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,true,true,true,true] [true,true,true,true] [true,true,true,true] [true,true,true,true] [] (by rfl) n

def cost (n : Nat) : Nat := 3+4*(n)+5+16*(n)+21

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨0,[false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 14 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case203

namespace Case204

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨false,true,1⟩)) (1,true) (some ⟨true,false,3⟩)) (4,true) (some ⟨false,true,3⟩)

def C (n : Nat) : Z0 := ⟨0,[false] ++ rep [true,true,true,true] (n) ++ [true,true,true,true],[]⟩

theorem entry : run0 p 14 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (3) ⟨0,[false] ++ rep [true,true,true,true] (n) ++ [true,true,true,true],[]⟩ = some ⟨3,rep [true,true,true,true] (n) ++ [true,true,true,true],[false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (4*(n)) ⟨3,rep [true,true,true,true] (n) ++ [true,true,true,true],[false,true]⟩ = some ⟨3,[true,true,true,true],rep [true,true,true,true] (n) ++ [false,true]⟩ := by
  have h := sweepL p 3 [] [] [true,true,true,true] [true,true,true,true] 4
    (by intro l r; rfl) (n) ([true,true,true,true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (5) ⟨3,[true,true,true,true],rep [true,true,true,true] (n) ++ [false,true]⟩ = some ⟨4,[true,false],[true,true,true] ++ rep [true,true,true,true] (n) ++ [false,true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (16*(n)) ⟨4,[true,false],[true,true,true] ++ rep [true,true,true,true] (n) ++ [false,true]⟩ = some ⟨4,[true,false] ++ rep [true,true,true,true] (n),[true,true,true,false,true]⟩ := by
  have h := sweepR p 4 [true,false] [true,true,true] [true,true,true,true] [true,true,true,true] 16
    (by intro l r; rfl) (n) ([]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (21) ⟨4,[true,false] ++ rep [true,true,true,true] (n),[true,true,true,false,true]⟩ = some ⟨0,[false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n),[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) = [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true] := by
  have h1 := expand [false,true,true,true,true,true,true,true,true] [true,true,true,true] [] 1 0 n
  change [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [] = [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [] at h1
  have e1 : [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] (n) = [false,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true,true,true,true] [true,true,true,true] [true,true,true,true] 1 0 n
  change [false,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true,true,true,true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true] at h2
  have e2 : [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,true,true,true,true] [true,true,true,true] [true,true,true,true] [true,true,true,true] [] (by rfl) n

def cost (n : Nat) : Nat := 3+4*(n)+5+16*(n)+21

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨0,[false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true,true,true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 14 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case204

namespace Case205

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨false,true,1⟩)) (1,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,false,5⟩)

def C (n : Nat) : Z0 := ⟨1,[false,false] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩

theorem entry : run0 p 11 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (5) ⟨1,[false,false] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩ = some ⟨2,[true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (24*(n)) ⟨2,[true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[true]⟩ = some ⟨2,[true,true,true,true,true],rep [true,false,true,false,true,false] (n) ++ [true]⟩ := by
  have h := sweepL p 2 [true,true,true] [] [true,true,true,true,true,true] [true,false,true,false,true,false] 24
    (by intro l r; rfl) (n) ([true,true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (16) ⟨2,[true,true,true,true,true],rep [true,false,true,false,true,false] (n) ++ [true]⟩ = some ⟨5,[true,true],[true,false,true,false,true,false] ++ rep [true,false,true,false,true,false] (n) ++ [true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (12*(n)) ⟨5,[true,true],[true,false,true,false,true,false] ++ rep [true,false,true,false,true,false] (n) ++ [true]⟩ = some ⟨5,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,false,true,false,true,false,true]⟩ := by
  have h := sweepR p 5 [true] [true,false,true,false,true,false] [true,false,true,false,true,false] [true,true,true,true,true,true] 12
    (by intro l r; rfl) (n) ([true]) ([true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (14) ⟨5,[true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[true,false,true,false,true,false,true]⟩ = some ⟨1,[false,false,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,false,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true] = [false,false,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true] := by
  have h1 := expand [false,false,true,true,true,true,true,true,true] [true,true,true,true,true,true] [true] 1 0 n
  change [false,false,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (1*n+0) ++ [true] = [false,false,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true] at h1
  have e1 : [false,false,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true] = [false,false,true,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,false,true,true,true,true,true,true] [true,true,true,true,true,true] [true,true] 1 0 n
  change [false,false,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (1*n+0) ++ [true,true] = [false,false,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true] at h2
  have e2 : [false,false,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true] = [false,false,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] n ++ [true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [false,false,true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] [true] [true] (by rfl) n

def cost (n : Nat) : Nat := 5+24*(n)+16+12*(n)+14

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨1,[false,false,true,true,true,true,true,true] ++ rep [true,true,true,true,true,true] (n) ++ [true,true],[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 11 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case205

namespace Case206

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨false,true,1⟩)) (1,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,true,4⟩)

def C (n : Nat) : Z0 := ⟨1,[false,true] ++ rep [true,true,true,true] (n),[]⟩

theorem entry : run0 p 1 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (16*(n)) ⟨1,[false,true] ++ rep [true,true,true,true] (n),[]⟩ = some ⟨1,[false,true],rep [true,false,true,false] (n)⟩ := by
  have h := sweepL p 1 [false,true] [] [true,true,true,true] [true,false,true,false] 16
    (by intro l r; rfl) (n) ([]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s1 (n : Nat) : run0 p (8) ⟨1,[false,true],rep [true,false,true,false] (n)⟩ = some ⟨5,[true,true],[true,false] ++ rep [true,false,true,false] (n)⟩ := by rfl

theorem s2 (n : Nat) : run0 p (8*(n)) ⟨5,[true,true],[true,false] ++ rep [true,false,true,false] (n)⟩ = some ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[true,false]⟩ := by
  have h := sweepR p 5 [true] [true,false] [true,false,true,false] [true,true,true,true] 8
    (by intro l r; rfl) (n) ([true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s3 (n : Nat) : run0 p (6) ⟨5,[true] ++ rep [true,true,true,true] (n) ++ [true],[true,false]⟩ = some ⟨1,[false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true],[]⟩ := by rfl

theorem final_l (n : Nat) : [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false,true,true,true,true,true] ++ rep [true,true,true,true] (n) := by
  have h1 := expand [false,true,true,true,true] [true,true,true,true] [true] 1 0 n
  change [false,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] at h1
  have e1 : [false,true,true,true,true] ++ rep [true,true,true,true] (n) ++ [true] = [false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [false,true,true,true,true,true] [true,true,true,true] [] 1 0 n
  change [false,true,true,true,true,true] ++ rep [true,true,true,true] (1*n+0) ++ [] = [false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [] at h2
  have e2 : [false,true,true,true,true,true] ++ rep [true,true,true,true] (n) = [false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  exact extendPrefix [false,true,true,true,true] [true,true,true,true] [true,true,true,true] [true] [] (by rfl) n

def cost (n : Nat) : Nat := 16*(n)+8+8*(n)+6

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n))
  change run0 p (cost n) (C n) = some ⟨1,[false,true,true,true,true,true] ++ rep [true,true,true,true] (n),[]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 1 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case206

namespace Case207

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,0⟩) (0,true) (some ⟨true,true,5⟩)) (1,true) (some ⟨true,false,3⟩)) (5,false) (some ⟨false,false,3⟩)

def C (n : Nat) : Z0 := ⟨3,rep [true,true] (n) ++ [true,true,true],[false]⟩

theorem entry : run0 p 12 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (2*(n)) ⟨3,rep [true,true] (n) ++ [true,true,true],[false]⟩ = some ⟨3,[true,true,true],rep [true,true] (n) ++ [false]⟩ := by
  have h := sweepL p 3 [] [] [true,true] [true,true] 2
    (by intro l r; rfl) (n) ([true,true,true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s1 (n : Nat) : run0 p (5) ⟨3,[true,true,true],rep [true,true] (n) ++ [false]⟩ = some ⟨5,[true,true],[true,true,true] ++ rep [true,true] (n) ++ [false]⟩ := by rfl

theorem s2 (n : Nat) : run0 p (2*(n)) ⟨5,[true,true],[true,true,true] ++ rep [true,true] (n) ++ [false]⟩ = some ⟨5,[true] ++ rep [true,true] (n) ++ [true],[true,true,true,false]⟩ := by
  have h := sweepR p 5 [true] [true,true,true] [true,true] [true,true] 2
    (by intro l r; rfl) (n) ([true]) ([false])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s3 (n : Nat) : run0 p (5) ⟨5,[true] ++ rep [true,true] (n) ++ [true],[true,true,true,false]⟩ = some ⟨3,[true,true,true,true] ++ rep [true,true] (n) ++ [true],[false]⟩ := by rfl

theorem final_l (n : Nat) : [true,true,true,true] ++ rep [true,true] (n) ++ [true] = [true,true] ++ rep [true,true] (n) ++ [true,true,true] := by
  have h1 := expand [true,true,true,true] [true,true] [true] 1 0 n
  change [true,true,true,true] ++ rep [true,true] (1*n+0) ++ [true] = [true,true,true,true] ++ rep [true,true] n ++ [true] at h1
  have e1 : [true,true,true,true] ++ rep [true,true] (n) ++ [true] = [true,true,true,true] ++ rep [true,true] n ++ [true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true] [true,true] [true,true,true] 1 0 n
  change [true,true] ++ rep [true,true] (1*n+0) ++ [true,true,true] = [true,true] ++ rep [true,true] n ++ [true,true,true] at h2
  have e2 : [true,true] ++ rep [true,true] (n) ++ [true,true,true] = [true,true] ++ rep [true,true] n ++ [true,true,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true] [true,true] [true,true] [true,true] [true] (by rfl) n

def cost (n : Nat) : Nat := 2*(n)+5+2*(n)+5

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n))
  change run0 p (cost n) (C n) = some ⟨3,[true,true] ++ rep [true,true] (n) ++ [true,true,true],[false]⟩
  rw [← final_l n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 12 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case207

end BB6.Agent26F412F1Auto
