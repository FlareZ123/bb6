import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Auto
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord
namespace Case0

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,false,0⟩) (0,true) (some ⟨false,false,4⟩)) (1,true) (some ⟨false,false,1⟩)) (5,false) (some ⟨true,true,2⟩)

def C (n : Nat) : Z0 := ⟨2,[],[true] ++ rep [false,false] (n+1) ++ [true] ++ rep [false] (n+2)⟩

theorem entry : run0 p 19 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (4) ⟨2,[],[true] ++ rep [false,false] (n+1) ++ [true] ++ rep [false] (n+2)⟩ = some ⟨2,[false,true],[false] ++ rep [false,false] (n+1) ++ [true] ++ rep [false] (n+2)⟩ := by rfl

theorem s1 (n : Nat) : run0 p (2*(n+1)) ⟨2,[false,true],[false] ++ rep [false,false] (n+1) ++ [true] ++ rep [false] (n+2)⟩ = some ⟨2,[false] ++ rep [true,true] (n+1) ++ [true],[false,true] ++ rep [false] (n+2)⟩ := by
  have h := sweepR p 2 [false] [false] [false,false] [true,true] 2
    (by intro l r; rfl) (n+1) ([true]) ([true] ++ rep [false] (n+2))
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (4) ⟨2,[false] ++ rep [true,true] (n+1) ++ [true],[false,true] ++ rep [false] (n+2)⟩ = some ⟨1,[true] ++ rep [true,true] (n+1) ++ [true],[true,false] ++ rep [false] (n+2)⟩ := by rfl

theorem s3 (n : Nat) : run0 p (2*(n+1)) ⟨1,[true] ++ rep [true,true] (n+1) ++ [true],[true,false] ++ rep [false] (n+2)⟩ = some ⟨1,[true,true],rep [false,false] (n+1) ++ [true,false] ++ rep [false] (n+2)⟩ := by
  have h := sweepL p 1 [true] [] [true,true] [false,false] 2
    (by intro l r; rfl) (n+1) ([true]) ([true,false] ++ rep [false] (n+2))
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (3) ⟨1,[true,true],rep [false,false] (n+1) ++ [true,false] ++ rep [false] (n+2)⟩ = some ⟨2,[],[true,false,false] ++ rep [false,false] (n+1) ++ [true,false] ++ rep [false] (n+2)⟩ := by rfl

theorem final_r (n : Nat) : [true,false,false] ++ rep [false,false] (n+1) ++ [true,false] ++ rep [false] (n+2) = [true] ++ rep [false,false] (n+2) ++ [true] ++ rep [false] (n+3) := by
  have ha : [true,false,false] ++ rep [false,false] (n+1) = [true] ++ rep [false,false] (n+2) := by
    have h1 := expand [true,false,false] [false,false] [] 1 1 n
    change [true,false,false] ++ rep [false,false] (1*n+1) ++ [] = [true,false,false] ++ rep [false,false] n ++ [false,false] at h1
    have e1 : [true,false,false] ++ rep [false,false] (n+1) = [true,false,false] ++ rep [false,false] n ++ [false,false] := by
      simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
    have h2 := expand [true] [false,false] [] 1 2 n
    change [true] ++ rep [false,false] (1*n+2) ++ [] = [true] ++ rep [false,false] n ++ [false,false,false,false] at h2
    have e2 : [true] ++ rep [false,false] (n+2) = [true] ++ rep [false,false] n ++ [false,false,false,false] := by
      simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
    rw [e1,e2]
    symm
    exact extendPrefix [true] [false,false] [false,false] [false,false] [false,false] (by rfl) n
  have hb : [true,false] ++ rep [false] (n+2) = [true] ++ rep [false] (n+3) := by
    have h1 := expand [true,false] [false] [] 1 2 n
    change [true,false] ++ rep [false] (1*n+2) ++ [] = [true,false] ++ rep [false] n ++ [false,false] at h1
    have e1 : [true,false] ++ rep [false] (n+2) = [true,false] ++ rep [false] n ++ [false,false] := by
      simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
    have h2 := expand [true] [false] [] 1 3 n
    change [true] ++ rep [false] (1*n+3) ++ [] = [true] ++ rep [false] n ++ [false,false,false] at h2
    have e2 : [true] ++ rep [false] (n+3) = [true] ++ rep [false] n ++ [false,false,false] := by
      simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
    rw [e1,e2]
    symm
    exact extendPrefix [true] [false] [false] [false] [false,false] (by rfl) n
  calc
    [true,false,false] ++ rep [false,false] (n+1) ++ [true,false] ++ rep [false] (n+2) = ([true,false,false] ++ rep [false,false] (n+1)) ++ ([true,false] ++ rep [false] (n+2)) := by simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append]
    _ = ([true] ++ rep [false,false] (n+2)) ++ ([true] ++ rep [false] (n+3)) := by rw [ha,hb]
    _ = [true] ++ rep [false,false] (n+2) ++ [true] ++ rep [false] (n+3) := by simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append]

def cost (n : Nat) : Nat := 4+2*(n+1)+4+2*(n+1)+3

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨2,[],[true] ++ rep [false,false] (n+2) ++ [true] ++ rep [false] (n+3)⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 19 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case0

namespace Case6

def p : PartialMachine := refine (refine (fChild (5 : Fin 9) ⟨false,true,1⟩) (1,true) (some ⟨true,true,2⟩)) (5,false) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],[true,true,false,true] ++ rep [false] (n+4) ++ [true,true] ++ rep [false] (n+3) ++ [true]⟩

theorem entry : run0 p 76 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (3) ⟨2,[],[true,true,false,true] ++ rep [false] (n+4) ++ [true,true] ++ rep [false] (n+3) ++ [true]⟩ = some ⟨2,[false,true,false,true],[true] ++ rep [false] (n+4) ++ [true,true] ++ rep [false] (n+3) ++ [true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (3*(n+4)) ⟨2,[false,true,false,true],[true] ++ rep [false] (n+4) ++ [true,true] ++ rep [false] (n+3) ++ [true]⟩ = some ⟨2,[false] ++ rep [true] (n+4) ++ [true,false,true],[true,true,true] ++ rep [false] (n+3) ++ [true]⟩ := by
  have h := sweepR p 2 [false] [true] [false] [true] 3
    (by intro l r; rfl) (n+4) ([true,false,true]) ([true,true] ++ rep [false] (n+3) ++ [true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (8) ⟨2,[false] ++ rep [true] (n+4) ++ [true,false,true],[true,true,true] ++ rep [false] (n+3) ++ [true]⟩ = some ⟨1,rep [true] (n+3) ++ [true,false,true],[true,false,true,true,false] ++ rep [false] (n+3) ++ [true]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (3*(n+3)) ⟨1,rep [true] (n+3) ++ [true,false,true],[true,false,true,true,false] ++ rep [false] (n+3) ++ [true]⟩ = some ⟨1,[true,false,true],[true] ++ rep [false] (n+3) ++ [false,true,true,false] ++ rep [false] (n+3) ++ [true]⟩ := by
  have h := sweepL p 1 [] [true] [true] [false] 3
    (by intro l r; rfl) (n+3) ([true,false,true]) ([false,true,true,false] ++ rep [false] (n+3) ++ [true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (10) ⟨1,[true,false,true],[true] ++ rep [false] (n+3) ++ [false,true,true,false] ++ rep [false] (n+3) ++ [true]⟩ = some ⟨2,[],[true,true,false,true,false] ++ rep [false] (n+3) ++ [false,true,true,false] ++ rep [false] (n+3) ++ [true]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,true,false] ++ rep [false] (n+3) ++ [false,true,true,false] ++ rep [false] (n+3) ++ [true] = [true,true,false,true] ++ rep [false] (n+5) ++ [true,true] ++ rep [false] (n+4) ++ [true] := by
  have ha : [true,true,false,true,false] ++ rep [false] (n+3) ++ [false] = [true,true,false,true] ++ rep [false] (n+5) := by
    have h1 := expand [true,true,false,true,false] [false] [false] 1 3 n
    change [true,true,false,true,false] ++ rep [false] (1*n+3) ++ [false] = [true,true,false,true,false] ++ rep [false] n ++ [false,false,false,false] at h1
    have e1 : [true,true,false,true,false] ++ rep [false] (n+3) ++ [false] = [true,true,false,true,false] ++ rep [false] n ++ [false,false,false,false] := by
      simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
    have h2 := expand [true,true,false,true] [false] [] 1 5 n
    change [true,true,false,true] ++ rep [false] (1*n+5) ++ [] = [true,true,false,true] ++ rep [false] n ++ [false,false,false,false,false] at h2
    have e2 : [true,true,false,true] ++ rep [false] (n+5) = [true,true,false,true] ++ rep [false] n ++ [false,false,false,false,false] := by
      simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
    rw [e1,e2]
    symm
    exact extendPrefix [true,true,false,true] [false] [false] [false] [false,false,false,false] (by rfl) n
  have hb : [true,true,false] ++ rep [false] (n+3) ++ [true] = [true,true] ++ rep [false] (n+4) ++ [true] := by
    have h1 := expand [true,true,false] [false] [true] 1 3 n
    change [true,true,false] ++ rep [false] (1*n+3) ++ [true] = [true,true,false] ++ rep [false] n ++ [false,false,false,true] at h1
    have e1 : [true,true,false] ++ rep [false] (n+3) ++ [true] = [true,true,false] ++ rep [false] n ++ [false,false,false,true] := by
      simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
    have h2 := expand [true,true] [false] [true] 1 4 n
    change [true,true] ++ rep [false] (1*n+4) ++ [true] = [true,true] ++ rep [false] n ++ [false,false,false,false,true] at h2
    have e2 : [true,true] ++ rep [false] (n+4) ++ [true] = [true,true] ++ rep [false] n ++ [false,false,false,false,true] := by
      simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
    rw [e1,e2]
    symm
    exact extendPrefix [true,true] [false] [false] [false] [false,false,false,true] (by rfl) n
  calc
    [true,true,false,true,false] ++ rep [false] (n+3) ++ [false,true,true,false] ++ rep [false] (n+3) ++ [true] = ([true,true,false,true,false] ++ rep [false] (n+3) ++ [false]) ++ ([true,true,false] ++ rep [false] (n+3) ++ [true]) := by simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append]
    _ = ([true,true,false,true] ++ rep [false] (n+5)) ++ ([true,true] ++ rep [false] (n+4) ++ [true]) := by rw [ha,hb]
    _ = [true,true,false,true] ++ rep [false] (n+5) ++ [true,true] ++ rep [false] (n+4) ++ [true] := by simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append]

def cost (n : Nat) : Nat := 3+3*(n+4)+8+3*(n+3)+10

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n))
  change run0 p (cost n) (C n) = some ⟨2,[],[true,true,false,true] ++ rep [false] (n+5) ++ [true,true] ++ rep [false] (n+4) ++ [true]⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 76 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case6

namespace Case5

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,1⟩) (0,true) (some ⟨true,true,4⟩)) (1,true) (some ⟨true,false,3⟩)) (4,true) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],[true,true,false,true] ++ rep [true,true] (2*n) ++ [false,true]⟩

theorem entry : run0 p 24 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (10) ⟨2,[],[true,true,false,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ = some ⟨4,[true,false,true],[true,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (2*(2*n)) ⟨4,[true,false,true],[true,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ = some ⟨4,[true] ++ rep [true,true] (2*n) ++ [false,true],[true,true,false,true]⟩ := by
  have h := sweepR p 4 [true] [true,true] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false,true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (4) ⟨4,[true] ++ rep [true,true] (2*n) ++ [false,true],[true,true,false,true]⟩ = some ⟨1,[true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true],[]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (2*(2*n)) ⟨1,[true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true],[]⟩ = some ⟨1,[true,true,true,true,true,false,true],rep [true,true] (2*n)⟩ := by
  have h := sweepL p 1 [true,true,true,true,true] [] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (6) ⟨1,[true,true,true,true,true,false,true],rep [true,true] (2*n)⟩ = some ⟨4,[true,false,true],[true,true,true,true] ++ rep [true,true] (2*n)⟩ := by rfl

theorem s5 (n : Nat) : run0 p (2*(2*n)) ⟨4,[true,false,true],[true,true,true,true] ++ rep [true,true] (2*n)⟩ = some ⟨4,[true] ++ rep [true,true] (2*n) ++ [false,true],[true,true,true,true]⟩ := by
  have h := sweepR p 4 [true] [true,true,true,true] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (8) ⟨4,[true] ++ rep [true,true] (2*n) ++ [false,true],[true,true,true,true]⟩ = some ⟨3,[true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true],[false,true]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (2*(2*n)) ⟨3,[true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true],[false,true]⟩ = some ⟨3,[true,true,true,true,true,false,true],rep [true,true] (2*n) ++ [false,true]⟩ := by
  have h := sweepL p 3 [true,true,true,true,true] [] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false,true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (12) ⟨3,[true,true,true,true,true,false,true],rep [true,true] (2*n) ++ [false,true]⟩ = some ⟨2,[],[true,true,false,true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true] = [true,true,false,true] ++ rep [true,true] (2*n+2) ++ [false,true] := by
  have h1 := expand [true,true,false,true,true,true,true,true] [true,true] [false,true] 2 0 n
  change [true,true,false,true,true,true,true,true] ++ rep [true,true] (2*n+0) ++ [false,true] = [true,true,false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [false,true] at h1
  have e1 : [true,true,false,true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true] = [true,true,false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [false,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,false,true] [true,true] [false,true] 2 2 n
  change [true,true,false,true] ++ rep [true,true] (2*n+2) ++ [false,true] = [true,true,false,true] ++ rep [true,true,true,true] n ++ [true,true,true,true,false,true] at h2
  have e2 : [true,true,false,true] ++ rep [true,true] (2*n+2) ++ [false,true] = [true,true,false,true] ++ rep [true,true,true,true] n ++ [true,true,true,true,false,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,false,true] [true,true,true,true] [true,true,true,true] [true,true,true,true] [false,true] (by rfl) n

def cost (n : Nat) : Nat := 10+2*(2*n)+4+2*(2*n)+6+2*(2*n)+8+2*(2*n)+12

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨2,[],[true,true,false,true] ++ rep [true,true] (2*n+2) ++ [false,true]⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 24 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case5

namespace Case12

def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,4⟩) (0,true) (some ⟨true,true,4⟩)) (1,true) (some ⟨true,false,3⟩)) (4,true) (some ⟨true,true,0⟩)

def C (n : Nat) : Z0 := ⟨2,[],[true,true,false,true] ++ rep [true,true] (2*n) ++ [false,true]⟩

theorem entry : run0 p 22 ⟨0,[],[]⟩ = some (C 0) := by decide

theorem s0 (n : Nat) : run0 p (8) ⟨2,[],[true,true,false,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ = some ⟨4,[true,false,true],[true,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ := by rfl

theorem s1 (n : Nat) : run0 p (2*(2*n)) ⟨4,[true,false,true],[true,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ = some ⟨4,[true] ++ rep [true,true] (2*n) ++ [false,true],[true,true,false,true]⟩ := by
  have h := sweepR p 4 [true] [true,true] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false,true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s2 (n : Nat) : run0 p (4) ⟨4,[true] ++ rep [true,true] (2*n) ++ [false,true],[true,true,false,true]⟩ = some ⟨1,[true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true],[]⟩ := by rfl

theorem s3 (n : Nat) : run0 p (2*(2*n)) ⟨1,[true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true],[]⟩ = some ⟨1,[true,true,true,true,true,false,true],rep [true,true] (2*n)⟩ := by
  have h := sweepL p 1 [true,true,true,true,true] [] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s4 (n : Nat) : run0 p (6) ⟨1,[true,true,true,true,true,false,true],rep [true,true] (2*n)⟩ = some ⟨4,[true,false,true],[true,true,true,true] ++ rep [true,true] (2*n)⟩ := by rfl

theorem s5 (n : Nat) : run0 p (2*(2*n)) ⟨4,[true,false,true],[true,true,true,true] ++ rep [true,true] (2*n)⟩ = some ⟨4,[true] ++ rep [true,true] (2*n) ++ [false,true],[true,true,true,true]⟩ := by
  have h := sweepR p 4 [true] [true,true,true,true] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false,true]) ([])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s6 (n : Nat) : run0 p (8) ⟨4,[true] ++ rep [true,true] (2*n) ++ [false,true],[true,true,true,true]⟩ = some ⟨3,[true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true],[false,true]⟩ := by rfl

theorem s7 (n : Nat) : run0 p (2*(2*n)) ⟨3,[true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true],[false,true]⟩ = some ⟨3,[true,true,true,true,true,false,true],rep [true,true] (2*n) ++ [false,true]⟩ := by
  have h := sweepL p 3 [true,true,true,true,true] [] [true,true] [true,true] 2
    (by intro l r; rfl) (2*n) ([false,true]) ([false,true])
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem s8 (n : Nat) : run0 p (12) ⟨3,[true,true,true,true,true,false,true],rep [true,true] (2*n) ++ [false,true]⟩ = some ⟨2,[],[true,true,false,true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true]⟩ := by rfl

theorem final_r (n : Nat) : [true,true,false,true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true] = [true,true,false,true] ++ rep [true,true] (2*n+2) ++ [false,true] := by
  have h1 := expand [true,true,false,true,true,true,true,true] [true,true] [false,true] 2 0 n
  change [true,true,false,true,true,true,true,true] ++ rep [true,true] (2*n+0) ++ [false,true] = [true,true,false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [false,true] at h1
  have e1 : [true,true,false,true,true,true,true,true] ++ rep [true,true] (2*n) ++ [false,true] = [true,true,false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [false,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h1
  have h2 := expand [true,true,false,true] [true,true] [false,true] 2 2 n
  change [true,true,false,true] ++ rep [true,true] (2*n+2) ++ [false,true] = [true,true,false,true] ++ rep [true,true,true,true] n ++ [true,true,true,true,false,true] at h2
  have e2 : [true,true,false,true] ++ rep [true,true] (2*n+2) ++ [false,true] = [true,true,false,true] ++ rep [true,true,true,true] n ++ [true,true,true,true,false,true] := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,Nat.add_zero,show 1*n=n by omega] using h2
  rw [e1,e2]
  symm
  exact extendPrefix [true,true,false,true] [true,true,true,true] [true,true,true,true] [true,true,true,true] [false,true] (by rfl) n

def cost (n : Nat) : Nat := 8+2*(2*n)+4+2*(2*n)+6+2*(2*n)+8+2*(2*n)+12

theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (s0 n) (s1 n)) (s2 n)) (s3 n)) (s4 n)) (s5 n)) (s6 n)) (s7 n)) (s8 n))
  change run0 p (cost n) (C n) = some ⟨2,[],[true,true,false,true] ++ rep [true,true] (2*n+2) ++ [false,true]⟩
  rw [← final_r n]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 22 cost entry (by intro n; unfold cost; omega) growth m hm
#print axioms never
end Case12

end BB6.Agent26F412F1Auto
