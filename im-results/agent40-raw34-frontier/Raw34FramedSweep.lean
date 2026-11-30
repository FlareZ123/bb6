import SweepPumping
import Lean.Elab.Tactic.Omega
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent40Raw34FramedSweep
open BB6Coverage BB6Coverage.Agent31Pump

def lab (s : Bool) (q : Fin 6) : Fin 6 :=
  if s then (if q == 4 then 5 else if q == 5 then 4 else q) else q

theorem rep_after (P R : List Bool) (n : Nat) : rep P n ++ (P++R) = rep P (n+1) ++ R := by
  rw [← List.append_assoc,rep_snoc]
  rfl
namespace Row00
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 0,true => some (some ⟨true,false,lab s 0⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨true,true,lab s 1⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨false,false,lab s 5⟩)
  | 5,false => some (some ⟨false,false,lab s 0⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 2, ([false] ++ rep [true,true] n ++ [true,true]), []⟩
theorem first (s : Bool) : run0 (p s) 2 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 5+2*n+4+2*n+2
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 5 ⟨lab s 2, ([false] ++ rep [true,true] n ++ [true,true]), []⟩ = some ⟨lab s 0, ([] ++ rep [true,true] n ++ [true,true]), [false,false]⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (2*n) ⟨lab s 0, ([] ++ rep [true,true] n ++ [true,true]), [false,false]⟩ = some ⟨lab s 0, [true,true], ([] ++ rep [true,true] n ++ [false,false])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 0) [] [] [true,true] [true,true] 2
      (by intro L R; cases s <;> rfl) n [true,true] [false,false])
  have h2 : run0 (p s) 4 ⟨lab s 0, [true,true], ([] ++ rep [true,true] n ++ [false,false])⟩ = some ⟨lab s 1, [true,true,true], ([] ++ rep [true,true] n ++ [false,false])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (2*n) ⟨lab s 1, [true,true,true], ([] ++ rep [true,true] n ++ [false,false])⟩ = some ⟨lab s 1, ([true] ++ rep [true,true] n ++ [true,true]), [false,false]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 1) [true] [] [true,true] [true,true] 2
      (by intro L R; cases s <;> rfl) n [true,true] [false,false])
  have h4 : run0 (p s) 2 ⟨lab s 1, ([true] ++ rep [true,true] n ++ [true,true]), [false,false]⟩ = some ⟨lab s 2, ([false,true,true] ++ rep [true,true] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 2 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row00


namespace Row03
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 0,true => some (some ⟨true,false,lab s 0⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨true,true,lab s 1⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨false,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 0⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 1, ([false] ++ rep [true,true,true] n ++ [true]), []⟩
theorem first (s : Bool) : run0 (p s) 1 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 6+3*n+3+3*n+3
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 6 ⟨lab s 1, ([false] ++ rep [true,true,true] n ++ [true]), []⟩ = some ⟨lab s 0, ([true] ++ rep [true,true,true] n ++ [true]), [true,false]⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (3*n) ⟨lab s 0, ([true] ++ rep [true,true,true] n ++ [true]), [true,false]⟩ = some ⟨lab s 0, [true,true], ([] ++ rep [true,true,true] n ++ [true,false])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 0) [true] [] [true,true,true] [true,true,true] 3
      (by intro L R; cases s <;> rfl) n [true] [true,false])
  have h2 : run0 (p s) 3 ⟨lab s 0, [true,true], ([] ++ rep [true,true,true] n ++ [true,false])⟩ = some ⟨lab s 1, [true,true], ([true] ++ rep [true,true,true] n ++ [true,false])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (3*n) ⟨lab s 1, [true,true], ([true] ++ rep [true,true,true] n ++ [true,false])⟩ = some ⟨lab s 1, ([true] ++ rep [true,true,true] n ++ [true]), [true,true,false]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 1) [true] [true] [true,true,true] [true,true,true] 3
      (by intro L R; cases s <;> rfl) n [true] [true,false])
  have h4 : run0 (p s) 3 ⟨lab s 1, ([true] ++ rep [true,true,true] n ++ [true]), [true,true,false]⟩ = some ⟨lab s 1, ([false,true,true,true] ++ rep [true,true,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 1 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row03


namespace Row04
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨false,false,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨false,true,lab s 1⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨false,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 1⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 3, [false,false], ([] ++ rep [true,false,true,false] n ++ [true,false,true,false])⟩
theorem first (s : Bool) : run0 (p s) 25 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 5+4*n+17+12*n+14
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 5 ⟨lab s 3, [false,false], ([] ++ rep [true,false,true,false] n ++ [true,false,true,false])⟩ = some ⟨lab s 2, [true,true], ([false] ++ rep [true,false,true,false] n ++ [true,false,true,false])⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (4*n) ⟨lab s 2, [true,true], ([false] ++ rep [true,false,true,false] n ++ [true,false,true,false])⟩ = some ⟨lab s 2, ([true] ++ rep [true,false,true,false] n ++ [true]), [false,true,false,true,false]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [true] [false] [true,false,true,false] [true,false,true,false] 4
      (by intro L R; cases s <;> rfl) n [true] [true,false,true,false])
  have h2 : run0 (p s) 17 ⟨lab s 2, ([true] ++ rep [true,false,true,false] n ++ [true]), [false,true,false,true,false]⟩ = some ⟨lab s 1, ([true,false,true,false] ++ rep [true,false,true,false] n ++ [true]), [true,false,true,false]⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (12*n) ⟨lab s 1, ([true,false,true,false] ++ rep [true,false,true,false] n ++ [true]), [true,false,true,false]⟩ = some ⟨lab s 1, [true,false,true,false,true], ([] ++ rep [true,false,true,false] n ++ [true,false,true,false])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 1) [true,false,true,false] [] [true,false,true,false] [true,false,true,false] 12
      (by intro L R; cases s <;> rfl) n [true] [true,false,true,false])
  have h4 : run0 (p s) 14 ⟨lab s 1, [true,false,true,false,true], ([] ++ rep [true,false,true,false] n ++ [true,false,true,false])⟩ = some ⟨lab s 3, [false,false], ([true,false,true,false] ++ rep [true,false,true,false] n ++ [true,false,true,false])⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 25 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row04


namespace Row05
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨false,false,lab s 3⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨false,true,lab s 0⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨false,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 1⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 1, [], ([true] ++ rep [false,false,true,false,false,true] n ++ [false,false,true,false])⟩
theorem first (s : Bool) : run0 (p s) 10 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 1+6*n+13+6*n+9
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 1 ⟨lab s 1, [], ([true] ++ rep [false,false,true,false,false,true] n ++ [false,false,true,false])⟩ = some ⟨lab s 2, [true,true], ([] ++ rep [false,false,true,false,false,true] n ++ [false,false,true,false])⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (6*n) ⟨lab s 2, [true,true], ([] ++ rep [false,false,true,false,false,true] n ++ [false,false,true,false])⟩ = some ⟨lab s 2, ([true] ++ rep [true,true,false,true,true,false] n ++ [true]), [false,false,true,false]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [true] [] [false,false,true,false,false,true] [true,true,false,true,true,false] 6
      (by intro L R; cases s <;> rfl) n [true] [false,false,true,false])
  have h2 : run0 (p s) 13 ⟨lab s 2, ([true] ++ rep [true,true,false,true,true,false] n ++ [true]), [false,false,true,false]⟩ = some ⟨lab s 5, ([false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true]), [false,false,true,false]⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (6*n) ⟨lab s 5, ([false,true,true,false] ++ rep [true,true,false,true,true,false] n ++ [true]), [false,false,true,false]⟩ = some ⟨lab s 5, [false,true,true,false,true], ([] ++ rep [false,false,true,false,false,true] n ++ [false,false,true,false])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 5) [false,true,true,false] [] [true,true,false,true,true,false] [false,false,true,false,false,true] 6
      (by intro L R; cases s <;> rfl) n [true] [false,false,true,false])
  have h4 : run0 (p s) 9 ⟨lab s 5, [false,true,true,false,true], ([] ++ rep [false,false,true,false,false,true] n ++ [false,false,true,false])⟩ = some ⟨lab s 1, [], ([true,false,false,true,false,false,true] ++ rep [false,false,true,false,false,true] n ++ [false,false,true,false])⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 10 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row05


namespace Row06
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨true,false,lab s 1⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨true,true,lab s 2⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨false,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 1⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 2, ([false] ++ rep [true,true] n ++ [true,true]), []⟩
theorem first (s : Bool) : run0 (p s) 2 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 5+2*n+4+2*n+2
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 5 ⟨lab s 2, ([false] ++ rep [true,true] n ++ [true,true]), []⟩ = some ⟨lab s 1, ([] ++ rep [true,true] n ++ [true,true]), [true,false]⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (2*n) ⟨lab s 1, ([] ++ rep [true,true] n ++ [true,true]), [true,false]⟩ = some ⟨lab s 1, [true,true], ([] ++ rep [true,true] n ++ [true,false])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 1) [] [] [true,true] [true,true] 2
      (by intro L R; cases s <;> rfl) n [true,true] [true,false])
  have h2 : run0 (p s) 4 ⟨lab s 1, [true,true], ([] ++ rep [true,true] n ++ [true,false])⟩ = some ⟨lab s 2, [true,true,true], ([] ++ rep [true,true] n ++ [true,false])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (2*n) ⟨lab s 2, [true,true,true], ([] ++ rep [true,true] n ++ [true,false])⟩ = some ⟨lab s 2, ([true] ++ rep [true,true] n ++ [true,true]), [true,false]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [true] [] [true,true] [true,true] 2
      (by intro L R; cases s <;> rfl) n [true,true] [true,false])
  have h4 : run0 (p s) 2 ⟨lab s 2, ([true] ++ rep [true,true] n ++ [true,true]), [true,false]⟩ = some ⟨lab s 2, ([false,true,true] ++ rep [true,true] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 2 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row06


namespace Row07
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨true,false,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨false,true,lab s 1⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨false,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 1⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 3, [true,false], ([] ++ rep [true,false,true,false] n ++ [true,false])⟩
theorem first (s : Bool) : run0 (p s) 11 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 3+4*n+9+8*n+10
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 3 ⟨lab s 3, [true,false], ([] ++ rep [true,false,true,false] n ++ [true,false])⟩ = some ⟨lab s 2, [true,true], ([false] ++ rep [true,false,true,false] n ++ [true,false])⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (4*n) ⟨lab s 2, [true,true], ([false] ++ rep [true,false,true,false] n ++ [true,false])⟩ = some ⟨lab s 2, ([true] ++ rep [true,false,true,false] n ++ [true]), [false,true,false]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [true] [false] [true,false,true,false] [true,false,true,false] 4
      (by intro L R; cases s <;> rfl) n [true] [true,false])
  have h2 : run0 (p s) 9 ⟨lab s 2, ([true] ++ rep [true,false,true,false] n ++ [true]), [false,true,false]⟩ = some ⟨lab s 1, ([true,false,true,false] ++ rep [true,false,true,false] n ++ [true]), [true,false]⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (8*n) ⟨lab s 1, ([true,false,true,false] ++ rep [true,false,true,false] n ++ [true]), [true,false]⟩ = some ⟨lab s 1, [true,false,true,false,true], ([] ++ rep [true,false,true,false] n ++ [true,false])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 1) [true,false,true,false] [] [true,false,true,false] [true,false,true,false] 8
      (by intro L R; cases s <;> rfl) n [true] [true,false])
  have h4 : run0 (p s) 10 ⟨lab s 1, [true,false,true,false,true], ([] ++ rep [true,false,true,false] n ++ [true,false])⟩ = some ⟨lab s 3, [true,false], ([true,false,true,false] ++ rep [true,false,true,false] n ++ [true,false])⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 11 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row07


namespace Row08
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨false,true,lab s 1⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨false,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 3⟩)
  | 5,true => some (some ⟨true,true,lab s 1⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 1, [false,true], ([] ++ rep [true,false] n ++ [])⟩
theorem first (s : Bool) : run0 (p s) 1 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 2*n+4+2*n+4
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) (2*n) ⟨lab s 1, [false,true], ([] ++ rep [true,false] n ++ [])⟩ = some ⟨lab s 1, ([false] ++ rep [false,true] n ++ [true]), []⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 1) [false] [] [true,false] [false,true] 2
      (by intro L R; cases s <;> rfl) n [true] [])
  have h1 : run0 (p s) 4 ⟨lab s 1, ([false] ++ rep [false,true] n ++ [true]), []⟩ = some ⟨lab s 3, ([true,false,true] ++ rep [false,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have h2 : run0 (p s) (2*n) ⟨lab s 3, ([true,false,true] ++ rep [false,true] n ++ [true]), []⟩ = some ⟨lab s 3, [true,false,true,true], ([] ++ rep [true,false] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 3) [true,false,true] [] [false,true] [true,false] 2
      (by intro L R; cases s <;> rfl) n [true] [])
  have h3 : run0 (p s) 4 ⟨lab s 3, [true,false,true,true], ([] ++ rep [true,false] n ++ [])⟩ = some ⟨lab s 1, [false,true], ([true,false] ++ rep [true,false] n ++ [])⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 h0 h1) h2) h3)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 1 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row08


namespace Row10
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 0,true => some (some ⟨false,false,lab s 2⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨false,true,lab s 1⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨false,false,lab s 0⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 1, ([false] ++ rep [false,true,false,true] n ++ [true]), []⟩
theorem first (s : Bool) : run0 (p s) 1 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 2+12*n+17+4*n+4
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 2 ⟨lab s 1, ([false] ++ rep [false,true,false,true] n ++ [true]), []⟩ = some ⟨lab s 3, ([false,false,true] ++ rep [false,true,false,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (12*n) ⟨lab s 3, ([false,false,true] ++ rep [false,true,false,true] n ++ [true]), []⟩ = some ⟨lab s 3, [false,false,true,true], ([] ++ rep [false,true,false,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 3) [false,false,true] [] [false,true,false,true] [false,true,false,true] 12
      (by intro L R; cases s <;> rfl) n [true] [])
  have h2 : run0 (p s) 17 ⟨lab s 3, [false,false,true,true], ([] ++ rep [false,true,false,true] n ++ [])⟩ = some ⟨lab s 1, [false,true], ([true,false,true] ++ rep [false,true,false,true] n ++ [])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (4*n) ⟨lab s 1, [false,true], ([true,false,true] ++ rep [false,true,false,true] n ++ [])⟩ = some ⟨lab s 1, ([false] ++ rep [false,true,false,true] n ++ [true]), [true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 1) [false] [true,false,true] [false,true,false,true] [false,true,false,true] 4
      (by intro L R; cases s <;> rfl) n [true] [])
  have h4 : run0 (p s) 4 ⟨lab s 1, ([false] ++ rep [false,true,false,true] n ++ [true]), [true,false,true]⟩ = some ⟨lab s 1, ([false,false,true,false,true] ++ rep [false,true,false,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 1 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row10


namespace Row11
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 0,true => some (some ⟨false,false,lab s 3⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨false,true,lab s 0⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨false,false,lab s 0⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 1, ([false] ++ rep [true,false,true,true,false,true] n ++ [true]), []⟩
theorem first (s : Bool) : run0 (p s) 1 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 4+6*n+6+6*n+6
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 4 ⟨lab s 1, ([false] ++ rep [true,false,true,true,false,true] n ++ [true]), []⟩ = some ⟨lab s 3, ([true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (6*n) ⟨lab s 3, ([true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true]), []⟩ = some ⟨lab s 3, [true,false,true,true], ([] ++ rep [false,false,true,false,false,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 3) [true,false,true] [] [true,false,true,true,false,true] [false,false,true,false,false,true] 6
      (by intro L R; cases s <;> rfl) n [true] [])
  have h2 : run0 (p s) 6 ⟨lab s 3, [true,false,true,true], ([] ++ rep [false,false,true,false,false,true] n ++ [])⟩ = some ⟨lab s 1, [false,true], ([true,false,false,true] ++ rep [false,false,true,false,false,true] n ++ [])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (6*n) ⟨lab s 1, [false,true], ([true,false,false,true] ++ rep [false,false,true,false,false,true] n ++ [])⟩ = some ⟨lab s 1, ([false] ++ rep [true,false,true,true,false,true] n ++ [true]), [true,false,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 1) [false] [true,false,false,true] [false,false,true,false,false,true] [true,false,true,true,false,true] 6
      (by intro L R; cases s <;> rfl) n [true] [])
  have h4 : run0 (p s) 6 ⟨lab s 1, ([false] ++ rep [true,false,true,true,false,true] n ++ [true]), [true,false,false,true]⟩ = some ⟨lab s 1, ([false,true,false,true,true,false,true] ++ rep [true,false,true,true,false,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 1 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row11


namespace Row12
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 0,true => some (some ⟨false,true,lab s 3⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨true,true,lab s 2⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨false,false,lab s 0⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 2, ([false] ++ rep [true,true,true] n ++ [true,true]), []⟩
theorem first (s : Bool) : run0 (p s) 2 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 1+15*n+16+3*n+3
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 1 ⟨lab s 2, ([false] ++ rep [true,true,true] n ++ [true,true]), []⟩ = some ⟨lab s 3, ([false,false] ++ rep [true,true,true] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (15*n) ⟨lab s 3, ([false,false] ++ rep [true,true,true] n ++ [true,true]), []⟩ = some ⟨lab s 3, [false,false,true,true], ([] ++ rep [true,true,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 3) [false,false] [] [true,true,true] [true,true,true] 15
      (by intro L R; cases s <;> rfl) n [true,true] [])
  have h2 : run0 (p s) 16 ⟨lab s 3, [false,false,true,true], ([] ++ rep [true,true,true] n ++ [])⟩ = some ⟨lab s 2, [true,true,true], ([true,true] ++ rep [true,true,true] n ++ [])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (3*n) ⟨lab s 2, [true,true,true], ([true,true] ++ rep [true,true,true] n ++ [])⟩ = some ⟨lab s 2, ([true] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [true] [true,true] [true,true,true] [true,true,true] 3
      (by intro L R; cases s <;> rfl) n [true,true] [])
  have h4 : run0 (p s) 3 ⟨lab s 2, ([true] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ = some ⟨lab s 2, ([false,true,true,true] ++ rep [true,true,true] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 2 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row12


namespace Row15
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨false,true,lab s 1⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨false,false,lab s 3⟩)
  | 5,true => some (some ⟨false,false,lab s 0⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 1, ([false] ++ rep [false,true,false,true] n ++ [true]), []⟩
theorem first (s : Bool) : run0 (p s) 1 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 4+4*n+5+4*n+4
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 4 ⟨lab s 1, ([false] ++ rep [false,true,false,true] n ++ [true]), []⟩ = some ⟨lab s 3, ([true,false,true] ++ rep [false,true,false,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (4*n) ⟨lab s 3, ([true,false,true] ++ rep [false,true,false,true] n ++ [true]), []⟩ = some ⟨lab s 3, [true,false,true,true], ([] ++ rep [false,true,false,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 3) [true,false,true] [] [false,true,false,true] [false,true,false,true] 4
      (by intro L R; cases s <;> rfl) n [true] [])
  have h2 : run0 (p s) 5 ⟨lab s 3, [true,false,true,true], ([] ++ rep [false,true,false,true] n ++ [])⟩ = some ⟨lab s 1, [false,true], ([true,false,true] ++ rep [false,true,false,true] n ++ [])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (4*n) ⟨lab s 1, [false,true], ([true,false,true] ++ rep [false,true,false,true] n ++ [])⟩ = some ⟨lab s 1, ([false] ++ rep [false,true,false,true] n ++ [true]), [true,false,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 1) [false] [true,false,true] [false,true,false,true] [false,true,false,true] 4
      (by intro L R; cases s <;> rfl) n [true] [])
  have h4 : run0 (p s) 4 ⟨lab s 1, ([false] ++ rep [false,true,false,true] n ++ [true]), [true,false,true]⟩ = some ⟨lab s 1, ([false,false,true,false,true] ++ rep [false,true,false,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 1 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row15


namespace Row16
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 0,true => some (some ⟨false,true,lab s 3⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨true,true,lab s 1⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 0⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 1, ([false] ++ rep [true,true,true,true] n ++ [true]), []⟩
theorem first (s : Bool) : run0 (p s) 1 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 4+12*n+9+4*n+4
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 4 ⟨lab s 1, ([false] ++ rep [true,true,true,true] n ++ [true]), []⟩ = some ⟨lab s 3, ([true,false,true] ++ rep [true,true,true,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (12*n) ⟨lab s 3, ([true,false,true] ++ rep [true,true,true,true] n ++ [true]), []⟩ = some ⟨lab s 3, [true,false,true,true], ([] ++ rep [true,true,true,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 3) [true,false,true] [] [true,true,true,true] [true,true,true,true] 12
      (by intro L R; cases s <;> rfl) n [true] [])
  have h2 : run0 (p s) 9 ⟨lab s 3, [true,false,true,true], ([] ++ rep [true,true,true,true] n ++ [])⟩ = some ⟨lab s 1, [true,true], ([true,true,true] ++ rep [true,true,true,true] n ++ [])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (4*n) ⟨lab s 1, [true,true], ([true,true,true] ++ rep [true,true,true,true] n ++ [])⟩ = some ⟨lab s 1, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 1) [true] [true,true,true] [true,true,true,true] [true,true,true,true] 4
      (by intro L R; cases s <;> rfl) n [true] [])
  have h4 : run0 (p s) 4 ⟨lab s 1, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true,true]⟩ = some ⟨lab s 1, ([false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 1 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row16


namespace Row17
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 0,true => some (some ⟨true,false,lab s 0⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨true,true,lab s 1⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 0⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 1, ([false] ++ rep [true,true,true,true] n ++ [true]), []⟩
theorem first (s : Bool) : run0 (p s) 1 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 6+4*n+3+4*n+4
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 6 ⟨lab s 1, ([false] ++ rep [true,true,true,true] n ++ [true]), []⟩ = some ⟨lab s 0, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true]⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (4*n) ⟨lab s 0, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true]⟩ = some ⟨lab s 0, [true,true], ([] ++ rep [true,true,true,true] n ++ [true,true])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 0) [true] [] [true,true,true,true] [true,true,true,true] 4
      (by intro L R; cases s <;> rfl) n [true] [true,true])
  have h2 : run0 (p s) 3 ⟨lab s 0, [true,true], ([] ++ rep [true,true,true,true] n ++ [true,true])⟩ = some ⟨lab s 1, [true,true], ([true] ++ rep [true,true,true,true] n ++ [true,true])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (4*n) ⟨lab s 1, [true,true], ([true] ++ rep [true,true,true,true] n ++ [true,true])⟩ = some ⟨lab s 1, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 1) [true] [true] [true,true,true,true] [true,true,true,true] 4
      (by intro L R; cases s <;> rfl) n [true] [true,true])
  have h4 : run0 (p s) 4 ⟨lab s 1, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true,true]⟩ = some ⟨lab s 1, ([false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 1 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row17


namespace Row18
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨false,false,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨true,true,lab s 2⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 1⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 2, ([false,true] ++ rep [true,true,true,true] n ++ [true]), []⟩
theorem first (s : Bool) : run0 (p s) 2 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 2+20*n+15+4*n+5
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 2 ⟨lab s 2, ([false,true] ++ rep [true,true,true,true] n ++ [true]), []⟩ = some ⟨lab s 2, ([false,true] ++ rep [true,true,true,true] n ++ [true]), [true]⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (20*n) ⟨lab s 2, ([false,true] ++ rep [true,true,true,true] n ++ [true]), [true]⟩ = some ⟨lab s 2, [false,true,true], ([true] ++ rep [true,true,true,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 2) [false,true] [true] [true,true,true,true] [true,true,true,true] 20
      (by intro L R; cases s <;> rfl) n [true] [])
  have h2 : run0 (p s) 15 ⟨lab s 2, [false,true,true], ([true] ++ rep [true,true,true,true] n ++ [])⟩ = some ⟨lab s 2, [true,true], ([true,true,true,true] ++ rep [true,true,true,true] n ++ [])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (4*n) ⟨lab s 2, [true,true], ([true,true,true,true] ++ rep [true,true,true,true] n ++ [])⟩ = some ⟨lab s 2, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true,true,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [true] [true,true,true,true] [true,true,true,true] [true,true,true,true] 4
      (by intro L R; cases s <;> rfl) n [true] [])
  have h4 : run0 (p s) 5 ⟨lab s 2, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true,true,true]⟩ = some ⟨lab s 2, ([false,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 2 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row18


namespace Row19
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨false,true,lab s 3⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨true,true,lab s 2⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 1⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 2, ([false] ++ rep [true,true,true] n ++ [true,true]), []⟩
theorem first (s : Bool) : run0 (p s) 2 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 3+9*n+10+3*n+3
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 3 ⟨lab s 2, ([false] ++ rep [true,true,true] n ++ [true,true]), []⟩ = some ⟨lab s 3, ([true,false] ++ rep [true,true,true] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (9*n) ⟨lab s 3, ([true,false] ++ rep [true,true,true] n ++ [true,true]), []⟩ = some ⟨lab s 3, [true,false,true,true], ([] ++ rep [true,true,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 3) [true,false] [] [true,true,true] [true,true,true] 9
      (by intro L R; cases s <;> rfl) n [true,true] [])
  have h2 : run0 (p s) 10 ⟨lab s 3, [true,false,true,true], ([] ++ rep [true,true,true] n ++ [])⟩ = some ⟨lab s 2, [true,true,true], ([true,true] ++ rep [true,true,true] n ++ [])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (3*n) ⟨lab s 2, [true,true,true], ([true,true] ++ rep [true,true,true] n ++ [])⟩ = some ⟨lab s 2, ([true] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [true] [true,true] [true,true,true] [true,true,true] 3
      (by intro L R; cases s <;> rfl) n [true,true] [])
  have h4 : run0 (p s) 3 ⟨lab s 2, ([true] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ = some ⟨lab s 2, ([false,true,true,true] ++ rep [true,true,true] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 2 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row19


namespace Row20
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨true,false,lab s 1⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨true,true,lab s 2⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 1⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 2, ([false] ++ rep [true,true,true] n ++ [true,true]), []⟩
theorem first (s : Bool) : run0 (p s) 2 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 5+3*n+4+3*n+3
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 5 ⟨lab s 2, ([false] ++ rep [true,true,true] n ++ [true,true]), []⟩ = some ⟨lab s 1, ([] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (3*n) ⟨lab s 1, ([] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ = some ⟨lab s 1, [true,true], ([] ++ rep [true,true,true] n ++ [true,true])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 1) [] [] [true,true,true] [true,true,true] 3
      (by intro L R; cases s <;> rfl) n [true,true] [true,true])
  have h2 : run0 (p s) 4 ⟨lab s 1, [true,true], ([] ++ rep [true,true,true] n ++ [true,true])⟩ = some ⟨lab s 2, [true,true,true], ([] ++ rep [true,true,true] n ++ [true,true])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (3*n) ⟨lab s 2, [true,true,true], ([] ++ rep [true,true,true] n ++ [true,true])⟩ = some ⟨lab s 2, ([true] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [true] [] [true,true,true] [true,true,true] 3
      (by intro L R; cases s <;> rfl) n [true,true] [true,true])
  have h4 : run0 (p s) 3 ⟨lab s 2, ([true] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ = some ⟨lab s 2, ([false,true,true,true] ++ rep [true,true,true] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 2 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row20


namespace Row23
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 0,true => some (some ⟨true,false,lab s 0⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨true,true,lab s 1⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨true,true,lab s 0⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 1, ([false] ++ rep [true,true,true,true] n ++ [true]), []⟩
theorem first (s : Bool) : run0 (p s) 1 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 6+4*n+5+4*n+4
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 6 ⟨lab s 1, ([false] ++ rep [true,true,true,true] n ++ [true]), []⟩ = some ⟨lab s 0, ([true,true,true] ++ rep [true,true,true,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (4*n) ⟨lab s 0, ([true,true,true] ++ rep [true,true,true,true] n ++ [true]), []⟩ = some ⟨lab s 0, [true,true,true,true], ([] ++ rep [true,true,true,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 0) [true,true,true] [] [true,true,true,true] [true,true,true,true] 4
      (by intro L R; cases s <;> rfl) n [true] [])
  have h2 : run0 (p s) 5 ⟨lab s 0, [true,true,true,true], ([] ++ rep [true,true,true,true] n ++ [])⟩ = some ⟨lab s 1, [true,true], ([true,true,true] ++ rep [true,true,true,true] n ++ [])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (4*n) ⟨lab s 1, [true,true], ([true,true,true] ++ rep [true,true,true,true] n ++ [])⟩ = some ⟨lab s 1, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 1) [true] [true,true,true] [true,true,true,true] [true,true,true,true] 4
      (by intro L R; cases s <;> rfl) n [true] [])
  have h4 : run0 (p s) 4 ⟨lab s 1, ([true] ++ rep [true,true,true,true] n ++ [true]), [true,true,true]⟩ = some ⟨lab s 1, ([false,true,true,true,true] ++ rep [true,true,true,true] n ++ [true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 1 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row23


namespace Row24
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 1,true => some (some ⟨true,false,lab s 1⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨true,true,lab s 2⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨true,false,lab s 5⟩)
  | 5,false => some (some ⟨true,true,lab s 1⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 2, ([false] ++ rep [true,true,true] n ++ [true,true]), []⟩
theorem first (s : Bool) : run0 (p s) 2 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 5+3*n+6+3*n+3
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 5 ⟨lab s 2, ([false] ++ rep [true,true,true] n ++ [true,true]), []⟩ = some ⟨lab s 1, ([true,true] ++ rep [true,true,true] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have h1 : run0 (p s) (3*n) ⟨lab s 1, ([true,true] ++ rep [true,true,true] n ++ [true,true]), []⟩ = some ⟨lab s 1, [true,true,true,true], ([] ++ rep [true,true,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 1) [true,true] [] [true,true,true] [true,true,true] 3
      (by intro L R; cases s <;> rfl) n [true,true] [])
  have h2 : run0 (p s) 6 ⟨lab s 1, [true,true,true,true], ([] ++ rep [true,true,true] n ++ [])⟩ = some ⟨lab s 2, [true,true,true], ([true,true] ++ rep [true,true,true] n ++ [])⟩ := by
    cases s <;> rfl
  have h3 : run0 (p s) (3*n) ⟨lab s 2, [true,true,true], ([true,true] ++ rep [true,true,true] n ++ [])⟩ = some ⟨lab s 2, ([true] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [true] [true,true] [true,true,true] [true,true,true] 3
      (by intro L R; cases s <;> rfl) n [true,true] [])
  have h4 : run0 (p s) 3 ⟨lab s 2, ([true] ++ rep [true,true,true] n ++ [true,true]), [true,true]⟩ = some ⟨lab s 2, ([false,true,true,true] ++ rep [true,true,true] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 2 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row24


namespace Row31
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨false,false,lab s 0⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨false,true,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 5⟩)
  | 5,true => some (some ⟨false,false,lab s 2⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 2, [false,true,true], ([true] ++ rep [true,true] n ++ [])⟩
theorem first (s : Bool) : run0 (p s) 4 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 10*n+2+2*n+7
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) (10*n) ⟨lab s 2, [false,true,true], ([true] ++ rep [true,true] n ++ [])⟩ = some ⟨lab s 2, ([false] ++ rep [false,false] n ++ [true,true]), [true]⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepR (p s) (lab s 2) [false] [true] [true,true] [false,false] 10
      (by intro L R; cases s <;> rfl) n [true,true] [])
  have h1 : run0 (p s) 2 ⟨lab s 2, ([false] ++ rep [false,false] n ++ [true,true]), [true]⟩ = some ⟨lab s 5, ([false,false,false] ++ rep [false,false] n ++ [true,true]), []⟩ := by
    cases s <;> rfl
  have h2 : run0 (p s) (2*n) ⟨lab s 5, ([false,false,false] ++ rep [false,false] n ++ [true,true]), []⟩ = some ⟨lab s 5, [false,false,false,true,true], ([] ++ rep [true,true] n ++ [])⟩ := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using (sweepL (p s) (lab s 5) [false,false,false] [] [false,false] [true,true] 2
      (by intro L R; cases s <;> rfl) n [true,true] [])
  have h3 : run0 (p s) 7 ⟨lab s 5, [false,false,false,true,true], ([] ++ rep [true,true] n ++ [])⟩ = some ⟨lab s 2, [false,true,true], ([true,true,true] ++ rep [true,true] n ++ [])⟩ := by
    cases s <;> rfl
  have H := (join0 (join0 (join0 h0 h1) h2) h3)
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 4 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row31


namespace Row32
def p (s : Bool) : PartialMachine := fun slot =>
  match (lab s slot.1).val, slot.2 with
  | 0,false => some (some ⟨true,true,lab s 1⟩)
  | 1,false => some (some ⟨true,true,lab s 2⟩)
  | 2,false => some (some ⟨false,true,lab s 3⟩)
  | 2,true => some (some ⟨false,false,lab s 1⟩)
  | 3,false => some (some ⟨true,false,lab s 2⟩)
  | 3,true => some (some ⟨false,true,lab s 5⟩)
  | 5,false => some (some ⟨true,false,lab s 5⟩)
  | 5,true => some (some ⟨false,false,lab s 2⟩)
  | _,_ => none
def family (s : Bool) (n : Nat) : Z0 := ⟨lab s 5, [], ([] ++ rep [true] n ++ [true,true,true,true,true,true,true,true,true])⟩
theorem first (s : Bool) : run0 (p s) 81 ⟨0,[],[]⟩ = some (family s 0) := by
  cases s <;> decide
def cost (n : Nat) : Nat := 1
theorem growth (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family s n) = some (family s (n+1)) := by
  have h0 : run0 (p s) 1 ⟨lab s 5, [], ([] ++ rep [true] n ++ [true,true,true,true,true,true,true,true,true])⟩ = some ⟨lab s 5, [], ([true] ++ rep [true] n ++ [true,true,true,true,true,true,true,true,true])⟩ := by
    cases s <;> rfl
  have H := h0
  simpa only [cost,family,rep,List.append_assoc,List.nil_append,List.cons_append,List.append_nil] using H
theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) (family s) 81 cost (first s) (by intro n; unfold cost; omega) (growth s) m hm
#print axioms never
end Row32

end BB6.Agent40Raw34FramedSweep
