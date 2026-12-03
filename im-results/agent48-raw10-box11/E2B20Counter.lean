import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B20Counter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

inductive Variant where
  | a | b | c
  deriving DecidableEq

def codes (v : Variant) : Array Nat := #[8,10,11,20,17,13,11,match v with | .a => 8 | .b => 16 | .c => 17,2,22,4,25]

def table (v : Variant) : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => match v with
    | .a => some (some ⟨true,true,1⟩)
    | .b => some (some ⟨true,true,3⟩)
    | .c => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev P : List Bool := [true,true,false,true,false]
abbrev Q : List Bool := [true,false,true,true,false]
abbrev Z : List Bool := [true,false,true,false]
abbrev O : List Bool := [false,true,true,false]
def C (p : Nat) (w : List Bool) : Z0 := ⟨0,[false,false,true,true,false,true,false] ++ rep P p ++ [true,false] ++ w,[]⟩
def H (p : Nat) (w : List Bool) : Z0 := ⟨0,[false,false,true,false,true,false] ++ w,[false] ++ rep Q p ++ [true]⟩
def K (p k : Nat) (w : List Bool) : Z0 := ⟨0,[false,false,true,false,true,true,false] ++ rep Q p ++ Z ++ w,[false] ++ rep Q k ++ [true]⟩
def G (p : Nat) (w : List Bool) : Z0 := ⟨0,[false,true,false,true,true,false] ++ rep Q p ++ w,[]⟩
def J (p : Nat) (w : List Bool) : Z0 := ⟨0,[false,false,true,false,true,true,false] ++ rep Q p ++ w,[]⟩
def Reach (v : Variant) (a b : Z0) : Prop := ∃ t, run0 (table v) t a = some b
def LiveReach (v : Variant) (a b : Z0) : Prop := ∃ t, 0<t ∧ run0 (table v) t a = some b


/-- Exact arbitrary-length block rewrite. -/
theorem decrement (v : Variant) (p h k : Nat) (T : List Bool) : LiveReach v (C p (rep Z h ++ O ++ T)) (C (p+1) (rep O h ++ Z ++ T)) := by
  cases v with
  | a =>
    have h0 : run0 (table .a) (2) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, []⟩ = some ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .a) (7*p) ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true]⟩ = some ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,true,false,true,false] [] [true,true,false,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T) ([true]))
    have h2 : run0 (table .a) (5) ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .a) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([false,true,true,false] ++ T) ([true,true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h4 : run0 (table .a) (9) ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .a) (6*h) ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 0 [true] [false,true,false,true,false] [true,false,true,false] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false] ++ T) ([true,true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h6 : run0 (table .a) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .a) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 0 [true] [false,true,true,false] [true,false,true,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true]))
    have h8 : run0 (table .a) (11) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true]⟩ = some ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .a) (7*p) ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ = some ⟨1, [false,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,false,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 1 [false,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,false,true,false,true] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([]))
    have h10 : run0 (table .a) (11) ⟨1, [false,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,false,true,false,true] p⟩ = some ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h11 : run0 (table .a) (7*p) ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 4 [true] [false,true,false,true,true,false,true,false,true] [true,false,true,false,true] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([]))
    have h12 : run0 (table .a) (15) ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true]⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    refine ⟨2+7*p+5+4*h+9+6*h+6+7*p+11+7*p+11+7*p+15,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j12
  | b =>
    have h0 : run0 (table .b) (2) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, []⟩ = some ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .b) (7*p) ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true]⟩ = some ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 2 [true,false,true,true,false,true,false] [] [true,true,false,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T) ([true]))
    have h2 : run0 (table .b) (4) ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .b) (4*h) ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨3, [false,true,false,true,false,true,false,false,true,true,false] ++ T, rep [false,true,false,true] h ++ [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 3 [false,true,false,true,false,true,false] [] [true,false,true,false] [false,true,false,true] 4
          (by intro L R; rfl) h ([false,true,true,false] ++ T) ([true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h4 : run0 (table .b) (10) ⟨3, [false,true,false,true,false,true,false,false,true,true,false] ++ T, rep [false,true,false,true] h ++ [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .b) (6*h) ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 0 [true] [false,true,false,true,false,true] [false,true,false,true] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false] ++ T) ([true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h6 : run0 (table .b) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .b) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 0 [true] [false,true,true,false] [true,false,true,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true]))
    have h8 : run0 (table .b) (12) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true]⟩ = some ⟨2, [true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .b) (7*p) ⟨2, [true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [true]⟩ = some ⟨2, [true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,true,false,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 2 [true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true]))
    have h10 : run0 (table .b) (10) ⟨2, [true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,true,false,true,false] p ++ [true]⟩ = some ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h11 : run0 (table .b) (7*p) ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ = some ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 4 [true] [false,true,false,true,true,false,true,false] [true,true,false,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true]))
    have h12 : run0 (table .b) (15) ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true]⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    refine ⟨2+7*p+4+4*h+10+6*h+6+7*p+12+7*p+10+7*p+15,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j12
  | c =>
    have h0 : run0 (table .c) (2) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, []⟩ = some ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .c) (9*p) ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true]⟩ = some ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,true,false,true,false] [] [true,true,false,true,false] [true,false,true,true,false] 9
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T) ([true]))
    have h2 : run0 (table .c) (7) ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .c) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([false,true,true,false] ++ T) ([true,true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h4 : run0 (table .c) (9) ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .c) (6*h) ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 0 [true] [false,true,false,true,false] [true,false,true,false] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false] ++ T) ([true,true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h6 : run0 (table .c) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .c) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 0 [true] [false,true,true,false] [true,false,true,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true]))
    have h8 : run0 (table .c) (11) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true]⟩ = some ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .c) (9*p) ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ = some ⟨1, [false,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,false,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 1 [false,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,false,true,false,true] 9
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([]))
    have h10 : run0 (table .c) (13) ⟨1, [false,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,false,true,false,true] p⟩ = some ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h11 : run0 (table .c) (7*p) ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 4 [true] [false,true,false,true,true,false,true,false,true] [true,false,true,false,true] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([]))
    have h12 : run0 (table .c) (15) ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true]⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    refine ⟨2+9*p+7+4*h+9+6*h+6+7*p+11+9*p+13+7*p+15,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j12

/-- Exact arbitrary-length block rewrite. -/
theorem overflowInit (v : Variant) (p h k : Nat) (T : List Bool) : LiveReach v (C p (rep Z h)) (H p (rep O (h+1))) := by
  cases v with
  | a =>
    have h0 : run0 (table .a) (2) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h, []⟩ = some ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h, [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .a) (7*p) ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h, [true]⟩ = some ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h, rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,true,false,true,false] [] [true,true,false,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h) ([true]))
    have h2 : run0 (table .a) (5) ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h, rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h, [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .a) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h, [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false], rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([]) ([true,true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h4 : run0 (table .a) (8) ⟨2, [true,false,true,false,true,false], rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,false], [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .a) (6*h) ⟨0, [false,false], [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [false,false,true,true] h ++ [false], [true,false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 0 [false] [true,false,true,false,true,false] [true,false,true,false] [false,false,true,true] 6
          (by intro L R; rfl) h ([false]) ([true,true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h6 : run0 (table .a) (18) ⟨0, [false] ++ rep [false,false,true,true] h ++ [false], [true,false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,false,true,false,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false], [false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .a) (0) ⟨0, [false,false,true,false,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false], [false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,false,true,false,true,false,false,true,true,false] ++ rep [false,true,true,false] h, [false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      have he : [false,false,true,false,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false] = [false,false,true,false,true,false,false,true,true,false] ++ rep [false,true,true,false] h := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,false,false,true,true]) ([]) [false,true,true] false h).symm
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    refine ⟨2+7*p+5+4*h+8+6*h+18+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j7
  | b =>
    have h0 : run0 (table .b) (2) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h, []⟩ = some ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h, [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .b) (7*p) ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h, [true]⟩ = some ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h, rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 2 [true,false,true,true,false,true,false] [] [true,true,false,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h) ([true]))
    have h2 : run0 (table .b) (4) ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h, rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h, [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .b) (4*h) ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h, [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨3, [false,true,false,true,false,true,false], rep [false,true,false,true] h ++ [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 3 [false,true,false,true,false,true,false] [] [true,false,true,false] [false,true,false,true] 4
          (by intro L R; rfl) h ([]) ([true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h4 : run0 (table .b) (9) ⟨3, [false,true,false,true,false,true,false], rep [false,true,false,true] h ++ [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,false], [true,false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .b) (6*h) ⟨0, [false,false], [true,false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [false,false,true,true] h ++ [false], [true,false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 0 [false] [true,false,true,false,true,false,true] [false,true,false,true] [false,false,true,true] 6
          (by intro L R; rfl) h ([false]) ([true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h6 : run0 (table .b) (18) ⟨0, [false] ++ rep [false,false,true,true] h ++ [false], [true,false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,false,true,false,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false], [false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .b) (0) ⟨0, [false,false,true,false,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false], [false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,false,true,false,true,false,false,true,true,false] ++ rep [false,true,true,false] h, [false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      have he : [false,false,true,false,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false] = [false,false,true,false,true,false,false,true,true,false] ++ rep [false,true,true,false] h := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,false,false,true,true]) ([]) [false,true,true] false h).symm
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    refine ⟨2+7*p+4+4*h+9+6*h+18+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j7
  | c =>
    have h0 : run0 (table .c) (2) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h, []⟩ = some ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h, [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .c) (9*p) ⟨2, [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h, [true]⟩ = some ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h, rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,true,false,true,false] [] [true,true,false,true,false] [true,false,true,true,false] 9
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h) ([true]))
    have h2 : run0 (table .c) (7) ⟨2, [true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h, rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h, [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .c) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h, [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false], rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([]) ([true,true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h4 : run0 (table .c) (8) ⟨2, [true,false,true,false,true,false], rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,false], [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .c) (6*h) ⟨0, [false,false], [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [false,false,true,true] h ++ [false], [true,false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 0 [false] [true,false,true,false,true,false] [true,false,true,false] [false,false,true,true] 6
          (by intro L R; rfl) h ([false]) ([true,true,false] ++ rep [true,false,true,true,false] p ++ [true]))
    have h6 : run0 (table .c) (18) ⟨0, [false] ++ rep [false,false,true,true] h ++ [false], [true,false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,false,true,false,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false], [false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .c) (0) ⟨0, [false,false,true,false,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false], [false] ++ rep [true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,false,true,false,true,false,false,true,true,false] ++ rep [false,true,true,false] h, [false] ++ rep [true,false,true,true,false] p ++ [true]⟩ := by
      have he : [false,false,true,false,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false] = [false,false,true,false,true,false,false,true,true,false] ++ rep [false,true,true,false] h := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,false,false,true,true]) ([]) [false,true,true] false h).symm
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    refine ⟨2+9*p+7+4*h+8+6*h+18+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j7

/-- Exact arbitrary-length block rewrite. -/
theorem overflowFirst (v : Variant) (p h k : Nat) (T : List Bool) : LiveReach v (H (k+1) (rep O (h+1))) (K 0 k (Z ++ rep O h)) := by
  cases v with
  | a =>
    have h0 : run0 (table .a) (47) ⟨0, [false,false,true,false,true,false,false,true,true,false] ++ rep [false,true,true,false] h, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,false,true,false,true,false] ++ rep [false,true,true,false] h, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    refine ⟨47,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h0
  | b =>
    have h0 : run0 (table .b) (47) ⟨0, [false,false,true,false,true,false,false,true,true,false] ++ rep [false,true,true,false] h, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,false,true,false,true,false] ++ rep [false,true,true,false] h, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    refine ⟨47,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h0
  | c =>
    have h0 : run0 (table .c) (49) ⟨0, [false,false,true,false,true,false,false,true,true,false] ++ rep [false,true,true,false] h, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,false,true,false,true,false] ++ rep [false,true,true,false] h, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    refine ⟨49,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h0

/-- Exact arbitrary-length block rewrite. -/
theorem Kstep (v : Variant) (p h k : Nat) (T : List Bool) : LiveReach v (K p (k+1) (rep Z h ++ O ++ T)) (K (p+1) k (rep O h ++ Z ++ T)) := by
  cases v with
  | a =>
    have h0 : run0 (table .a) (1) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .a) (7*p) ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨1, [false,true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 1 [false,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,false,true,false,true] 7
          (by intro L R; rfl) p ([true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T) ([true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h2 : run0 (table .a) (8) ⟨1, [false,true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .a) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([false,true,true,false] ++ T) ([true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h4 : run0 (table .a) (9) ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .a) (6*h) ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 0 [true] [false,true,false,true,false] [true,false,true,false] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false] ++ T) ([true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h6 : run0 (table .a) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .a) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 0 [true] [false,true,true,false,true,false,true] [true,false,true,false,true] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h8 : run0 (table .a) (15) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .a) (7*p) ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,false,true,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h10 : run0 (table .a) (17) ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h11 : run0 (table .a) (7*p) ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 4 [true] [false,true,false,true,true,false,true,false,true,true,false,true,false] [true,true,false,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h12 : run0 (table .a) (19) ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h13 : run0 (table .a) (0) ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      have he : [false,false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T = [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true,false,true,false,true,true,false,true]) ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) [true,true,false,true] false p)
      simp only [run0,he]
    have h14 : run0 (table .a) (0) ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      have he : [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T = [false,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true,false,true,false,true,true,false]) ([false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) [false,true,true,false] true p)
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    have j13 := join0 j12 h13
    have j14 := join0 j13 h14
    refine ⟨1+7*p+8+4*h+9+6*h+6+7*p+15+7*p+17+7*p+19+0+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j14
  | b =>
    have h0 : run0 (table .b) (2) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .b) (7*p) ⟨2, [true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 2 [true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T) ([true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h2 : run0 (table .b) (6) ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .b) (4*h) ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨3, [false,true,false,true,false,true,false,false,true,true,false] ++ T, rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 3 [false,true,false,true,false,true,false] [] [true,false,true,false] [false,true,false,true] 4
          (by intro L R; rfl) h ([false,true,true,false] ++ T) ([true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h4 : run0 (table .b) (10) ⟨3, [false,true,false,true,false,true,false,false,true,true,false] ++ T, rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .b) (6*h) ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 0 [true] [false,true,false,true,false,true] [false,true,false,true] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false] ++ T) ([true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h6 : run0 (table .b) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .b) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 0 [true] [false,true,true,false,true,false] [true,true,false,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h8 : run0 (table .b) (15) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .b) (7*p) ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 2 [true,false,true,false,true,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h10 : run0 (table .b) (17) ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h11 : run0 (table .b) (7*p) ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 4 [true] [false,true,false,true,true,false,true,false,true,true,false,true,false] [true,true,false,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h12 : run0 (table .b) (19) ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h13 : run0 (table .b) (0) ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      have he : [false,false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T = [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true,false,true,false,true,true,false,true]) ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) [true,true,false,true] false p)
      simp only [run0,he]
    have h14 : run0 (table .b) (0) ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      have he : [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T = [false,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true,false,true,false,true,true,false]) ([false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) [false,true,true,false] true p)
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    have j13 := join0 j12 h13
    have j14 := join0 j13 h14
    refine ⟨2+7*p+6+4*h+10+6*h+6+7*p+15+7*p+17+7*p+19+0+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j14
  | c =>
    have h0 : run0 (table .c) (1) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .c) (9*p) ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨1, [false,true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 1 [false,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,false,true,false,true] 9
          (by intro L R; rfl) p ([true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T) ([true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h2 : run0 (table .c) (10) ⟨1, [false,true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .c) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([false,true,true,false] ++ T) ([true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h4 : run0 (table .c) (9) ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .c) (6*h) ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 0 [true] [false,true,false,true,false] [true,false,true,false] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false] ++ T) ([true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h6 : run0 (table .c) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .c) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 0 [true] [false,true,true,false,true,false,true] [true,false,true,false,true] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h8 : run0 (table .c) (15) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true,false,true,true,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .c) (9*p) ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,false,true,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,true,false,true,false] 9
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h10 : run0 (table .c) (21) ⟨2, [true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h11 : run0 (table .c) (7*p) ⟨4, [true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 4 [true] [false,true,false,true,true,false,true,false,true,true,false,true,false] [true,true,false,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([false] ++ rep [true,false,true,true,false] k ++ [true]))
    have h12 : run0 (table .c) (19) ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,true,false,true,false,true,true,false,true,false,false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h13 : run0 (table .c) (0) ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      have he : [false,false,true,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T = [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true,false,true,false,true,true,false,true]) ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) [true,true,false,true] false p)
      simp only [run0,he]
    have h14 : run0 (table .c) (0) ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false] ++ rep [true,false,true,true,false] k ++ [true]⟩ := by
      have he : [false,false,true,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T = [false,false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true,false,true,false,true,true,false]) ([false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) [false,true,true,false] true p)
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    have j13 := join0 j12 h13
    have j14 := join0 j13 h14
    refine ⟨1+9*p+10+4*h+9+6*h+6+7*p+15+9*p+21+7*p+19+0+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j14

/-- Exact arbitrary-length block rewrite. -/
theorem Kend (v : Variant) (p h k : Nat) (T : List Bool) : LiveReach v (K p 0 (rep Z h ++ O ++ T)) (G (p+1) (O ++ rep O h ++ Z ++ T)) := by
  cases v with
  | a =>
    have h0 : run0 (table .a) (1) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [false,true]⟩ = some ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .a) (7*p) ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true]⟩ = some ⟨1, [false,true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,false,true] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 1 [false,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,false,true,false,true] 7
          (by intro L R; rfl) p ([true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T) ([true]))
    have h2 : run0 (table .a) (8) ⟨1, [false,true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .a) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([false,true,true,false] ++ T) ([true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]))
    have h4 : run0 (table .a) (9) ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .a) (6*h) ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 0 [true] [false,true,false,true,false] [true,false,true,false] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false] ++ T) ([true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]))
    have h6 : run0 (table .a) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .a) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 0 [true] [false,true,true,false,true,false,true] [true,false,true,false,true] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true]))
    have h8 : run0 (table .a) (14) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true]⟩ = some ⟨0, [false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    refine ⟨1+7*p+8+4*h+9+6*h+6+7*p+14,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j8
  | b =>
    have h0 : run0 (table .b) (2) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [false,true]⟩ = some ⟨2, [true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .b) (7*p) ⟨2, [true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,true,false,true,false] p ++ [true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 2 [true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T) ([true,true]))
    have h2 : run0 (table .b) (6) ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, rep [true,true,false,true,false] p ++ [true,true]⟩ = some ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .b) (4*h) ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ = some ⟨3, [false,true,false,true,false,true,false,false,true,true,false] ++ T, rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 3 [false,true,false,true,false,true,false] [] [true,false,true,false] [false,true,false,true] 4
          (by intro L R; rfl) h ([false,true,true,false] ++ T) ([true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]))
    have h4 : run0 (table .b) (10) ⟨3, [false,true,false,true,false,true,false,false,true,true,false] ++ T, rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ = some ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .b) (6*h) ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 0 [true] [false,true,false,true,false,true] [false,true,false,true] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false] ++ T) ([true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]))
    have h6 : run0 (table .b) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .b) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true]⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 0 [true] [false,true,true,false,true,false] [true,true,false,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true,true]))
    have h8 : run0 (table .b) (14) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true]⟩ = some ⟨0, [false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    refine ⟨2+7*p+6+4*h+10+6*h+6+7*p+14,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j8
  | c =>
    have h0 : run0 (table .c) (9*p) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [false,true]⟩ = some ⟨0, [false,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [false] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 0 [false,false,true,false,true,true,false] [false] [true,false,true,true,false] [true,false,true,false,true] 9
          (by intro L R; rfl) p ([true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T) ([true]))
    have h1 : run0 (table .c) (11) ⟨0, [false,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [false] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h2 : run0 (table .c) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false] ++ T, [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([false,true,true,false] ++ T) ([true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]))
    have h3 : run0 (table .c) (9) ⟨2, [true,false,true,false,true,false,false,true,true,false] ++ T, rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h4 : run0 (table .c) (6*h) ⟨0, [true,true,false,true,false] ++ T, [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 0 [true] [false,true,false,true,false] [true,false,true,false] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false] ++ T) ([true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]))
    have h5 : run0 (table .c) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h6 : run0 (table .c) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true]⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 0 [true] [false,true,true,false,true,false,true] [true,false,true,false,true] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T) ([true]))
    have h7 : run0 (table .c) (14) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, [false,true,true,false,true,false,true,true]⟩ = some ⟨0, [false,true,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] ++ T, []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    refine ⟨9*p+11+4*h+9+6*h+6+7*p+14,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j7

/-- Exact arbitrary-length block rewrite. -/
theorem postG (v : Variant) (p h k : Nat) (T : List Bool) : LiveReach v (G p (O ++ rep Z h ++ O)) (J p (rep O (h+1) ++ Z)) := by
  cases v with
  | a =>
    have h0 : run0 (table .a) (5) ⟨0, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], []⟩ = some ⟨2, [true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .a) (7*p) ⟨2, [true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,true]⟩ = some ⟨2, [true,false,true,true,false,false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,false,true,true,false] p ++ [true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,true,false] [] [true,false,true,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false]) ([true,true]))
    have h2 : run0 (table .a) (8) ⟨2, [true,false,true,true,false,false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,false,true,true,false] p ++ [true,true]⟩ = some ⟨4, [true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .a) (7*p) ⟨4, [true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,true]⟩ = some ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false,true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 4 [true] [false,true,false,true,true,false] [true,false,true,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false]) ([true,true]))
    have h4 : run0 (table .a) (10) ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false,true,true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .a) (7*p) ⟨2, [true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], []⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,true,false,true,false] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,false,true,true,false,true,false] [] [true,true,false,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false]) ([]))
    have h6 : run0 (table .a) (7) ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,true,false,true,false] p⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .a) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨2, [true,false,true,false,true,false,false,true,true,false], rep [true,false,true,false] h ++ [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([false,true,true,false]) ([true,true,false,true,false] ++ rep [true,true,false,true,false] p))
    have h8 : run0 (table .a) (9) ⟨2, [true,false,true,false,true,false,false,true,true,false], rep [true,false,true,false] h ++ [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true,true,false,true,false], [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .a) (6*h) ⟨0, [true,true,false,true,false], [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 0 [true] [false,true,false,true,false] [true,false,true,false] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false]) ([true,true,false,true,false] ++ rep [true,true,false,true,false] p))
    have h10 : run0 (table .a) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h11 : run0 (table .a) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 0 [true] [false,true,true,false,true,false] [true,true,false,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) ([]))
    have h12 : run0 (table .a) (10) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false]⟩ = some ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h13 : run0 (table .a) (0) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true]) ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h14 : run0 (table .a) (0) ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true]) ([false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,false,true] true p)
      simp only [run0,he]
    have h15 : run0 (table .a) (0) ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false]) ([true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,false] true p)
      simp only [run0,he]
    have h16 : run0 (table .a) (0) ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p)
      simp only [run0,he]
    have h17 : run0 (table .a) (0) ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,true,false] true p)
      simp only [run0,he]
    have h18 : run0 (table .a) (0) ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h19 : run0 (table .a) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true]) ([true,false,true,false]) [false,true,true] false h)
      simp only [run0,he]
    have h20 : run0 (table .a) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true]) ([false,true,false,true,false]) [false,false,true] true h)
      simp only [run0,he]
    have h21 : run0 (table .a) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false]) ([true,false,true,false,true,false]) [true,false,false] true h)
      simp only [run0,he]
    have h22 : run0 (table .a) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false]) ([true,true,false,true,false,true,false]) [true,true,false] false h)
      simp only [run0,he]
    have h23 : run0 (table .a) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have h24 : run0 (table .a) (0) ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [false,true,true,false] true p).symm
      simp only [run0,he]
    have h25 : run0 (table .a) (0) ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have h26 : run0 (table .a) (0) ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false]) ([true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,false,true,false] true p).symm
      simp only [run0,he]
    have h27 : run0 (table .a) (0) ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true]) ([false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [false,true,false,true] true p).symm
      simp only [run0,he]
    have h28 : run0 (table .a) (0) ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true]) (rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    have j13 := join0 j12 h13
    have j14 := join0 j13 h14
    have j15 := join0 j14 h15
    have j16 := join0 j15 h16
    have j17 := join0 j16 h17
    have j18 := join0 j17 h18
    have j19 := join0 j18 h19
    have j20 := join0 j19 h20
    have j21 := join0 j20 h21
    have j22 := join0 j21 h22
    have j23 := join0 j22 h23
    have j24 := join0 j23 h24
    have j25 := join0 j24 h25
    have j26 := join0 j25 h26
    have j27 := join0 j26 h27
    have j28 := join0 j27 h28
    refine ⟨5+7*p+8+7*p+10+7*p+7+4*h+9+6*h+6+7*p+10+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j28
  | b =>
    have h0 : run0 (table .b) (4) ⟨0, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], []⟩ = some ⟨3, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .b) (7*p) ⟨3, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true]⟩ = some ⟨3, [false,true,false,true,true,false,false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [false,true,true,false,true] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 3 [false,true,false,true,true,false] [] [true,false,true,true,false] [false,true,true,false,true] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false]) ([true]))
    have h2 : run0 (table .b) (9) ⟨3, [false,true,false,true,true,false,false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [false,true,true,false,true] p ++ [true]⟩ = some ⟨4, [true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .b) (7*p) ⟨4, [true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [true]⟩ = some ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false,true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 4 [true] [false,true,false,true,true,false,true] [false,true,true,false,true] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false]) ([true]))
    have h4 : run0 (table .b) (10) ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false,true,true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .b) (7*p) ⟨2, [true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], []⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,true,false,true,false] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 2 [true,false,true,false,true,true,false,true,false] [] [true,true,false,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false]) ([]))
    have h6 : run0 (table .b) (6) ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,true,false,true,false] p⟩ = some ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .b) (4*h) ⟨3, [false,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨3, [false,true,false,true,false,true,false,false,true,true,false], rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 3 [false,true,false,true,false,true,false] [] [true,false,true,false] [false,true,false,true] 4
          (by intro L R; rfl) h ([false,true,true,false]) ([true,false,true,false] ++ rep [true,true,false,true,false] p))
    have h8 : run0 (table .b) (10) ⟨3, [false,true,false,true,false,true,false,false,true,true,false], rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true,true,false,true,false], [false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .b) (6*h) ⟨0, [true,true,false,true,false], [false,true,false,true,false,true] ++ rep [false,true,false,true] h ++ [true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 0 [true] [false,true,false,true,false,true] [false,true,false,true] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false]) ([true,false,true,false] ++ rep [true,true,false,true,false] p))
    have h10 : run0 (table .b) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h11 : run0 (table .b) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 0 [true] [false,true,true,false,true,false] [true,true,false,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) ([]))
    have h12 : run0 (table .b) (10) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false]⟩ = some ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h13 : run0 (table .b) (0) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true]) ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h14 : run0 (table .b) (0) ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true]) ([false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,false,true] true p)
      simp only [run0,he]
    have h15 : run0 (table .b) (0) ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false]) ([true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,false] true p)
      simp only [run0,he]
    have h16 : run0 (table .b) (0) ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p)
      simp only [run0,he]
    have h17 : run0 (table .b) (0) ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,true,false] true p)
      simp only [run0,he]
    have h18 : run0 (table .b) (0) ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h19 : run0 (table .b) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true]) ([true,false,true,false]) [false,true,true] false h)
      simp only [run0,he]
    have h20 : run0 (table .b) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true]) ([false,true,false,true,false]) [false,false,true] true h)
      simp only [run0,he]
    have h21 : run0 (table .b) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false]) ([true,false,true,false,true,false]) [true,false,false] true h)
      simp only [run0,he]
    have h22 : run0 (table .b) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false]) ([true,true,false,true,false,true,false]) [true,true,false] false h)
      simp only [run0,he]
    have h23 : run0 (table .b) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have h24 : run0 (table .b) (0) ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [false,true,true,false] true p).symm
      simp only [run0,he]
    have h25 : run0 (table .b) (0) ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have h26 : run0 (table .b) (0) ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false]) ([true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,false,true,false] true p).symm
      simp only [run0,he]
    have h27 : run0 (table .b) (0) ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true]) ([false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [false,true,false,true] true p).symm
      simp only [run0,he]
    have h28 : run0 (table .b) (0) ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true]) (rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    have j13 := join0 j12 h13
    have j14 := join0 j13 h14
    have j15 := join0 j14 h15
    have j16 := join0 j15 h16
    have j17 := join0 j16 h17
    have j18 := join0 j17 h18
    have j19 := join0 j18 h19
    have j20 := join0 j19 h20
    have j21 := join0 j20 h21
    have j22 := join0 j21 h22
    have j23 := join0 j22 h23
    have j24 := join0 j23 h24
    have j25 := join0 j24 h25
    have j26 := join0 j25 h26
    have j27 := join0 j26 h27
    have j28 := join0 j27 h28
    refine ⟨4+7*p+9+7*p+10+7*p+6+4*h+10+6*h+6+7*p+10+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j28
  | c =>
    have h0 : run0 (table .c) (7) ⟨0, [false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], []⟩ = some ⟨2, [true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .c) (9*p) ⟨2, [true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,true]⟩ = some ⟨2, [true,false,true,true,false,false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,false,true,true,false] p ++ [true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,true,false] [] [true,false,true,true,false] [true,false,true,true,false] 9
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false]) ([true,true]))
    have h2 : run0 (table .c) (10) ⟨2, [true,false,true,true,false,false,true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,false,true,true,false] p ++ [true,true]⟩ = some ⟨4, [true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .c) (7*p) ⟨4, [true,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,true]⟩ = some ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false,true,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 4 [true] [false,true,false,true,true,false] [true,false,true,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false]) ([true,true]))
    have h4 : run0 (table .c) (10) ⟨4, [true] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [false,true,false,true,true,false,true,true]⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .c) (9*p) ⟨2, [true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], []⟩ = some ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,true,false,true,false] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,false,true,true,false,true,false] [] [true,true,false,true,false] [true,true,false,true,false] 9
          (by intro L R; rfl) p ([true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false]) ([]))
    have h6 : run0 (table .c) (9) ⟨2, [true,false,true,false,true,true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], rep [true,true,false,true,false] p⟩ = some ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .c) (4*h) ⟨2, [true,false,true,false,true,false] ++ rep [true,false,true,false] h ++ [false,true,true,false], [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨2, [true,false,true,false,true,false,false,true,true,false], rep [true,false,true,false] h ++ [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 2 [true,false,true,false,true,false] [] [true,false,true,false] [true,false,true,false] 4
          (by intro L R; rfl) h ([false,true,true,false]) ([true,true,false,true,false] ++ rep [true,true,false,true,false] p))
    have h8 : run0 (table .c) (9) ⟨2, [true,false,true,false,true,false,false,true,true,false], rep [true,false,true,false] h ++ [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true,true,false,true,false], [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .c) (6*h) ⟨0, [true,true,false,true,false], [false,true,false,true,false] ++ rep [true,false,true,false] h ++ [true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 0 [true] [false,true,false,true,false] [true,false,true,false] [false,true,true,false] 6
          (by intro L R; rfl) h ([true,false,true,false]) ([true,true,false,true,false] ++ rep [true,true,false,true,false] p))
    have h10 : run0 (table .c) (6) ⟨0, [true] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h11 : run0 (table .c) (7*p) ⟨0, [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false] ++ rep [true,true,false,true,false] p⟩ = some ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 0 [true] [false,true,true,false,true,false] [true,true,false,true,false] [true,false,true,true,false] 7
          (by intro L R; rfl) p ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) ([]))
    have h12 : run0 (table .c) (10) ⟨0, [true] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], [false,true,true,false,true,false]⟩ = some ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h13 : run0 (table .c) (0) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true]) ([false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h14 : run0 (table .c) (0) ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true]) ([false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,false,true] true p)
      simp only [run0,he]
    have h15 : run0 (table .c) (0) ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false]) ([true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,false] true p)
      simp only [run0,he]
    have h16 : run0 (table .c) (0) ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p)
      simp only [run0,he]
    have h17 : run0 (table .c) (0) ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,true,false] true p)
      simp only [run0,he]
    have h18 : run0 (table .c) (0) ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h19 : run0 (table .c) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true]) ([true,false,true,false]) [false,true,true] false h)
      simp only [run0,he]
    have h20 : run0 (table .c) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true]) ([false,true,false,true,false]) [false,false,true] true h)
      simp only [run0,he]
    have h21 : run0 (table .c) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false,true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false]) ([true,false,true,false,true,false]) [true,false,false] true h)
      simp only [run0,he]
    have h22 : run0 (table .c) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] = [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false]) ([true,true,false,true,false,true,false]) [true,true,false] false h)
      simp only [run0,he]
    have h23 : run0 (table .c) (0) ⟨0, [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have h24 : run0 (table .c) (0) ⟨0, [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [false,true,true,false] true p).symm
      simp only [run0,he]
    have h25 : run0 (table .c) (0) ⟨0, [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have h26 : run0 (table .c) (0) ⟨0, [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false]) ([true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,false,true,false] true p).symm
      simp only [run0,he]
    have h27 : run0 (table .c) (0) ⟨0, [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true]) ([false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [false,true,false,true] true p).symm
      simp only [run0,he]
    have h28 : run0 (table .c) (0) ⟨0, [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,false,true,true]) (rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    have j13 := join0 j12 h13
    have j14 := join0 j13 h14
    have j15 := join0 j14 h15
    have j16 := join0 j15 h16
    have j17 := join0 j16 h17
    have j18 := join0 j17 h18
    have j19 := join0 j18 h19
    have j20 := join0 j19 h20
    have j21 := join0 j20 h21
    have j22 := join0 j21 h22
    have j23 := join0 j22 h23
    have j24 := join0 j23 h24
    have j25 := join0 j24 h25
    have j26 := join0 j25 h26
    have j27 := join0 j26 h27
    have j28 := join0 j27 h28
    refine ⟨7+9*p+10+7*p+10+9*p+9+4*h+9+6*h+6+7*p+10+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j28

/-- Exact arbitrary-length block rewrite. -/
theorem postJ (v : Variant) (p h k : Nat) (T : List Bool) : LiveReach v (J p (rep O (h+1) ++ Z)) (C (p+1) (rep O h ++ Z)) := by
  cases v with
  | a =>
    have h0 : run0 (table .a) (1) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .a) (7*p) ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨1, [false,true,false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], rep [true,false,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .a) 1 [false,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,false,true,false,true] 7
          (by intro L R; rfl) p (rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) ([]))
    have h2 : run0 (table .a) (10) ⟨1, [false,true,false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], rep [true,false,true,false,true] p⟩ = some ⟨2, rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .a) (0) ⟨2, rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨2, [false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      have he : rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([]) ([true,true,false,true,false,true,false]) [true,true,false] false h).symm
      simp only [run0,he]
    have h4 : run0 (table .a) (1) ⟨2, [false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨4, rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .a) (0) ⟨4, rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨4, [true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      have he : rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] = [true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([]) ([true,false,true,false,true,false]) [true,false,false] true h).symm
      simp only [run0,he]
    have h6 : run0 (table .a) (1) ⟨4, [true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨5, [false,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .a) (7*p) ⟨5, [false,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨5, [false] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .a) 5 [false] [true,false,true,true,false,true,false,true] [true,false,true,false,true] [false,true,true,false,true] 7
          (by intro L R; rfl) p ([false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) ([]))
    have h8 : run0 (table .a) (14) ⟨5, [false] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true]⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true,false]) ([false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,true,false] true p)
      simp only [run0,he]
    have h10 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true]) ([true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h11 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true]) ([false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,false,true] true p)
      simp only [run0,he]
    have h12 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false]) ([true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,false] true p)
      simp only [run0,he]
    have h13 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true]) ([true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,true,false,true] false p)
      simp only [run0,he]
    have h14 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false]) ([false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,true,false] true p)
      simp only [run0,he]
    have h15 : run0 (table .a) (0) ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true]) ([true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h16 : run0 (table .a) (0) ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,false,true] true p)
      simp only [run0,he]
    have h17 : run0 (table .a) (0) ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,false] true p)
      simp only [run0,he]
    have h18 : run0 (table .a) (0) ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,true,false,true] false p)
      simp only [run0,he]
    have h19 : run0 (table .a) (0) ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false]) ([false,true,false,true,false]) [false,false,true] true h).symm
      simp only [run0,he]
    have h20 : run0 (table .a) (0) ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] = [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true]) ([true,false,true,false]) [false,true,true] false h).symm
      simp only [run0,he]
    have h21 : run0 (table .a) (0) ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have h22 : run0 (table .a) (0) ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,false] true p).symm
      simp only [run0,he]
    have h23 : run0 (table .a) (0) ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,false,true] true p).symm
      simp only [run0,he]
    have h24 : run0 (table .a) (0) ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true]) ([true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have h25 : run0 (table .a) (0) ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false]) ([false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,true,false] true p).symm
      simp only [run0,he]
    have h26 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true]) ([true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have h27 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false]) ([true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,false] true p).symm
      simp only [run0,he]
    have h28 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true]) ([false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,false,true] true p).symm
      simp only [run0,he]
    have h29 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true]) ([true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have h30 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true,false]) ([false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,true,false] true p).symm
      simp only [run0,he]
    have h31 : run0 (table .a) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true,false,true]) ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    have j13 := join0 j12 h13
    have j14 := join0 j13 h14
    have j15 := join0 j14 h15
    have j16 := join0 j15 h16
    have j17 := join0 j16 h17
    have j18 := join0 j17 h18
    have j19 := join0 j18 h19
    have j20 := join0 j19 h20
    have j21 := join0 j20 h21
    have j22 := join0 j21 h22
    have j23 := join0 j22 h23
    have j24 := join0 j23 h24
    have j25 := join0 j24 h25
    have j26 := join0 j25 h26
    have j27 := join0 j26 h27
    have j28 := join0 j27 h28
    have j29 := join0 j28 h29
    have j30 := join0 j29 h30
    have j31 := join0 j30 h31
    refine ⟨1+7*p+10+0+1+0+1+7*p+14+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j31
  | b =>
    have h0 : run0 (table .b) (2) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨2, [true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .b) (7*p) ⟨2, [true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], [true]⟩ = some ⟨2, [true,false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], rep [true,true,false,true,false] p ++ [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .b) 2 [true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,true,false,true,false] 7
          (by intro L R; rfl) p (rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) ([true]))
    have h2 : run0 (table .b) (9) ⟨2, [true,false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], rep [true,true,false,true,false] p ++ [true]⟩ = some ⟨2, rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .b) (0) ⟨2, rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ = some ⟨2, [false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ := by
      have he : rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([]) ([true,true,false,true,false,true,false]) [true,true,false] false h).symm
      simp only [run0,he]
    have h4 : run0 (table .b) (1) ⟨2, [false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ = some ⟨4, rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .b) (0) ⟨4, rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ = some ⟨4, [true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ := by
      have he : rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] = [true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([]) ([true,false,true,false,true,false]) [true,false,false] true h).symm
      simp only [run0,he]
    have h6 : run0 (table .b) (1) ⟨4, [true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ = some ⟨5, [false,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .b) (7*p) ⟨5, [false,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true]⟩ = some ⟨5, [false] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .b) 5 [false] [true,false,true,true,false,true,false] [true,true,false,true,false] [false,true,true,false,true] 7
          (by intro L R; rfl) p ([false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) ([true]))
    have h8 : run0 (table .b) (14) ⟨5, [false] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true]⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true,false]) ([false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,true,false] true p)
      simp only [run0,he]
    have h10 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true]) ([true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h11 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true]) ([false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,false,true] true p)
      simp only [run0,he]
    have h12 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false]) ([true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,false] true p)
      simp only [run0,he]
    have h13 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true]) ([true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,true,false,true] false p)
      simp only [run0,he]
    have h14 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false]) ([false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,true,false] true p)
      simp only [run0,he]
    have h15 : run0 (table .b) (0) ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true]) ([true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h16 : run0 (table .b) (0) ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,false,true] true p)
      simp only [run0,he]
    have h17 : run0 (table .b) (0) ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,false] true p)
      simp only [run0,he]
    have h18 : run0 (table .b) (0) ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,true,false,true] false p)
      simp only [run0,he]
    have h19 : run0 (table .b) (0) ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false]) ([false,true,false,true,false]) [false,false,true] true h).symm
      simp only [run0,he]
    have h20 : run0 (table .b) (0) ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] = [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true]) ([true,false,true,false]) [false,true,true] false h).symm
      simp only [run0,he]
    have h21 : run0 (table .b) (0) ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have h22 : run0 (table .b) (0) ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,false] true p).symm
      simp only [run0,he]
    have h23 : run0 (table .b) (0) ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,false,true] true p).symm
      simp only [run0,he]
    have h24 : run0 (table .b) (0) ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true]) ([true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have h25 : run0 (table .b) (0) ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false]) ([false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,true,false] true p).symm
      simp only [run0,he]
    have h26 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true]) ([true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have h27 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false]) ([true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,false] true p).symm
      simp only [run0,he]
    have h28 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true]) ([false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,false,true] true p).symm
      simp only [run0,he]
    have h29 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true]) ([true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have h30 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true,false]) ([false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,true,false] true p).symm
      simp only [run0,he]
    have h31 : run0 (table .b) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true,false,true]) ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    have j13 := join0 j12 h13
    have j14 := join0 j13 h14
    have j15 := join0 j14 h15
    have j16 := join0 j15 h16
    have j17 := join0 j16 h17
    have j18 := join0 j17 h18
    have j19 := join0 j18 h19
    have j20 := join0 j19 h20
    have j21 := join0 j20 h21
    have j22 := join0 j21 h22
    have j23 := join0 j22 h23
    have j24 := join0 j23 h24
    have j25 := join0 j24 h25
    have j26 := join0 j25 h26
    have j27 := join0 j26 h27
    have j28 := join0 j27 h28
    have j29 := join0 j28 h29
    have j30 := join0 j29 h30
    have j31 := join0 j30 h31
    refine ⟨2+7*p+9+0+1+0+1+7*p+14+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j31
  | c =>
    have h0 : run0 (table .c) (1) ⟨0, [false,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h1 : run0 (table .c) (9*p) ⟨1, [false,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], []⟩ = some ⟨1, [false,true,false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], rep [true,false,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepL (table .c) 1 [false,true,false,true,false,true,true,false] [] [true,false,true,true,false] [true,false,true,false,true] 9
          (by intro L R; rfl) p (rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false]) ([]))
    have h2 : run0 (table .c) (12) ⟨1, [false,true,false,true,false,true,true,false] ++ rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], rep [true,false,true,false,true] p⟩ = some ⟨2, rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h3 : run0 (table .c) (0) ⟨2, rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨2, [false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      have he : rep [false,true,true,false] h ++ [false,true,true,false,true,false,true,false] = [false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([]) ([true,true,false,true,false,true,false]) [true,true,false] false h).symm
      simp only [run0,he]
    have h4 : run0 (table .c) (1) ⟨2, [false] ++ rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨4, rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h5 : run0 (table .c) (0) ⟨4, rep [true,true,false,false] h ++ [true,true,false,true,false,true,false], [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨4, [true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      have he : rep [true,true,false,false] h ++ [true,true,false,true,false,true,false] = [true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([]) ([true,false,true,false,true,false]) [true,false,false] true h).symm
      simp only [run0,he]
    have h6 : run0 (table .c) (1) ⟨4, [true] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [false,true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨5, [false,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h7 : run0 (table .c) (7*p) ⟨5, [false,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p⟩ = some ⟨5, [false] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (sweepR (table .c) 5 [false] [true,false,true,true,false,true,false,true] [true,false,true,false,true] [false,true,true,false,true] 7
          (by intro L R; rfl) p ([false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) ([]))
    have h8 : run0 (table .c) (14) ⟨5, [false] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], [true,false,true,true,false,true,false,true]⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl
    have h9 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true,false]) ([false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,true,false] true p)
      simp only [run0,he]
    have h10 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true]) ([true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h11 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true]) ([false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,false,true] true p)
      simp only [run0,he]
    have h12 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false]) ([true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,false] true p)
      simp only [run0,he]
    have h13 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true]) ([true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,true,false,true] false p)
      simp only [run0,he]
    have h14 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false]) ([false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,true,false] true p)
      simp only [run0,he]
    have h15 : run0 (table .c) (0) ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true]) ([true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,true] false p)
      simp only [run0,he]
    have h16 : run0 (table .c) (0) ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [false,true,false,true] true p)
      simp only [run0,he]
    have h17 : run0 (table .c) (0) ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,false,true,false] true p)
      simp only [run0,he]
    have h18 : run0 (table .c) (0) ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false]) [true,true,false,true] false p)
      simp only [run0,he]
    have h19 : run0 (table .c) (0) ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,false,false,true] h ++ [true,false,true,false,true,false] = [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false]) ([false,true,false,true,false]) [false,false,true] true h).symm
      simp only [run0,he]
    have h20 : run0 (table .c) (0) ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false], []⟩ = some ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true] ++ rep [false,false,true,true] h ++ [false,true,false,true,false] = [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true]) ([true,false,true,false]) [false,true,true] false h).symm
      simp only [run0,he]
    have h21 : run0 (table .c) (0) ⟨0, [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false]) ([true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have h22 : run0 (table .c) (0) ⟨0, [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false]) ([true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,false] true p).symm
      simp only [run0,he]
    have h23 : run0 (table .c) (0) ⟨0, [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true]) ([false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,false,true] true p).symm
      simp only [run0,he]
    have h24 : run0 (table .c) (0) ⟨0, [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true]) ([true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have h25 : run0 (table .c) (0) ⟨0, [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false]) ([false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,true,false] true p).symm
      simp only [run0,he]
    have h26 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true]) ([true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have h27 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false]) ([true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,false] true p).symm
      simp only [run0,he]
    have h28 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true] ++ rep [true,false,true,false,true] p ++ [true,false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true]) ([false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,false,true] true p).symm
      simp only [run0,he]
    have h29 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true] ++ rep [false,true,false,true,true] p ++ [false,true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true]) ([true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,false,true,true] false p).symm
      simp only [run0,he]
    have h30 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false] ++ rep [true,false,true,true,false] p ++ [true,false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true,false]) ([false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [false,true,true,false] true p).symm
      simp only [run0,he]
    have h31 : run0 (table .c) (0) ⟨0, [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ = some ⟨0, [false,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false], []⟩ := by
      have he : [false,false,true,true,false,true,false,true,true,false,true] ++ rep [false,true,true,false,true] p ++ [false,true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] = [false,false,true,true,false,true,false,true,true,false,true,false] ++ rep [true,true,false,true,false] p ++ [true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using (moveCut ([false,false,true,true,false,true,false,true,true,false,true]) ([true,false] ++ rep [false,true,true,false] h ++ [true,false,true,false]) [true,true,false,true] false p).symm
      simp only [run0,he]
    have j1 := join0 h0 h1
    have j2 := join0 j1 h2
    have j3 := join0 j2 h3
    have j4 := join0 j3 h4
    have j5 := join0 j4 h5
    have j6 := join0 j5 h6
    have j7 := join0 j6 h7
    have j8 := join0 j7 h8
    have j9 := join0 j8 h9
    have j10 := join0 j9 h10
    have j11 := join0 j10 h11
    have j12 := join0 j11 h12
    have j13 := join0 j12 h13
    have j14 := join0 j13 h14
    have j15 := join0 j14 h15
    have j16 := join0 j15 h16
    have j17 := join0 j16 h17
    have j18 := join0 j17 h18
    have j19 := join0 j18 h19
    have j20 := join0 j19 h20
    have j21 := join0 j20 h21
    have j22 := join0 j21 h22
    have j23 := join0 j22 h23
    have j24 := join0 j23 h24
    have j25 := join0 j24 h25
    have j26 := join0 j25 h26
    have j27 := join0 j26 h27
    have j28 := join0 j27 h28
    have j29 := join0 j28 h29
    have j30 := join0 j29 h30
    have j31 := join0 j30 h31
    refine ⟨1+9*p+12+0+1+0+1+7*p+14+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0,by omega,?_⟩
    simpa only [C,H,K,G,J,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using j31

theorem seed (v : Variant) : LiveReach v ⟨0,[],[]⟩ (C 1 (O ++ Z)) := by
  cases v with
  | a => exact ⟨264,by decide,by rfl⟩
  | b => exact ⟨264,by decide,by rfl⟩
  | c => exact ⟨280,by decide,by rfl⟩

theorem table_eq (v : Variant) : table v = fromCodes (codes v) := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> cases v <;> rfl

#print axioms decrement
#print axioms overflowInit
#print axioms overflowFirst
#print axioms Kstep
#print axioms Kend
#print axioms postG
#print axioms postJ
#print axioms seed
#print axioms table_eq
end BB6.Agent48E2B20Counter
