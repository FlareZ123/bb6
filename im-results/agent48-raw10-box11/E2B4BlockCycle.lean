import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B4BlockCycle
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

def table (alt : Bool) : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,3⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,false,if alt then 3 else 1⟩)
  | _,_ => none

abbrev X : List Bool := [false,true,true,true,true,true,true,true]
abbrev Bword : List Bool := [false,true,true,true,false,true,true,true,true,true,true,true]
abbrev Cword : List Bool := [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]
abbrev Mword : List Bool := [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true]
def base (w : List Bool) : Z0 := ⟨0,[false,true,true,true,true,true,true] ++ w,[]⟩
def S (p : Nat) : Z0 := base (rep X p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false])
def T1 (p : Nat) : Z0 := base (rep X p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false])
def T2 (p : Nat) : Z0 := base (rep X p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false])
def T3 (p : Nat) : Z0 := base (rep X p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false])
def G (p k : Nat) : Z0 := base (rep X p ++ Mword ++ rep Bword k ++ Cword)
def H (k : Nat) : Z0 := base ([false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep Bword k ++ Cword)
def Q (p k : Nat) : Z0 := base (rep X p ++ rep Bword k ++ Cword)

/-- Exact arbitrary-length block rewrite. -/
theorem r1 (alt : Bool) (p k : Nat) :
    run0 (table alt) (48*p+98) (S p) = some (T1 (p+1)) := by
  cases alt with
  | false =>
    change run0 (table false) (48*p+98) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h7 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h8 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h9 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h10 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h11 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h12 : run0 (table false) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h13 : run0 (table false) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h14 : run0 (table false) (40) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h15 : run0 (table false) (24*p) ⟨0, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,false,true,true,false,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 0 [false] [true,false,true,true,false,true,true,false,true,false,true,true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h16 : run0 (table false) (52) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,false,true,true,false,true,false,true,true,false,true]⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h17 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h18 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h19 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h20 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h21 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h22 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h23 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h24 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h25 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h26 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h27 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h28 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h29 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h30 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h31 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h32 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h33 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h34 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h35 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h36 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h37 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h38 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h39 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h40 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h41 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h42 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h43 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h44 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h45 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h46 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h47 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h48 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+40+24*p+52+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 48*p+98 by omega] using j48
  | true =>
    change run0 (table true) (48*p+98) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h7 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h8 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h9 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h10 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h11 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h12 : run0 (table true) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h13 : run0 (table true) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h14 : run0 (table true) (40) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h15 : run0 (table true) (24*p) ⟨0, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,false,true,true,false,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 0 [false] [true,false,true,true,false,true,true,false,true,false,true,true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h16 : run0 (table true) (52) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,false,true,true,false,true,false,true,true,false,true]⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h17 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h18 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h19 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h20 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h21 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h22 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h23 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h24 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h25 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h26 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h27 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h28 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h29 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h30 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h31 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h32 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h33 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h34 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h35 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h36 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h37 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h38 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h39 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h40 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h41 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h42 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h43 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h44 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h45 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h46 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h47 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h48 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+40+24*p+52+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 48*p+98 by omega] using j48

/-- Exact arbitrary-length block rewrite. -/
theorem r2 (alt : Bool) (p k : Nat) :
    run0 (table alt) (96*p+172) (T1 p) = some (T2 p) := by
  cases alt with
  | false =>
    change run0 (table false) (96*p+172) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩
    have h0 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h7 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h8 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h9 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h10 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h11 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h12 : run0 (table false) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h13 : run0 (table false) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h14 : run0 (table false) (147) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h15 : run0 (table false) (22*p) ⟨0, [true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 0 [true] [true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,false,true] 22
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([]))
    have h16 : run0 (table false) (7) ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true]⟩ := by
      rfl
    have h17 : run0 (table false) (26*p) ⟨2, [false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 2 [false,true] [] [true,true,true,true,true,true,false,true] [true,false,true,false,true,true,false,true] 26
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,false,true]))
    have h18 : run0 (table false) (8) ⟨2, [false,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      rfl
    have h19 : run0 (table false) (0) ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,false,true,false,true,true,false,true] p ++ [true,false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([false,true]) [false,true,false,true,true,false,true] true p).symm
      simp only [run0,he]
    have h20 : run0 (table false) (1) ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true] ++ rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h21 : run0 (table false) (0) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,false,true,true,false,true,true] p ++ [false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true]) [true,false,true,true,false,true,true] false p).symm
      simp only [run0,he]
    have h22 : run0 (table false) (1) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [false] ++ rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ := by
      rfl
    have h23 : run0 (table false) (24*p) ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 0 [false] [] [true,false,true,true,false,true,true,false] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true]))
    have h24 : run0 (table false) (2) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true]⟩ = some ⟨0, [false,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ := by
      rfl
    have h25 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h26 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h27 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h28 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h29 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h30 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h31 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h32 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+147+22*p+7+26*p+8+0+1+0+1+24*p+2+0+0+0+0+0+0+0+0 = 96*p+172 by omega] using j32
  | true =>
    change run0 (table true) (96*p+172) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩
    have h0 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h7 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h8 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h9 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h10 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h11 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h12 : run0 (table true) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h13 : run0 (table true) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h14 : run0 (table true) (147) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h15 : run0 (table true) (22*p) ⟨0, [true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 0 [true] [true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,false,true] 22
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([]))
    have h16 : run0 (table true) (6) ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨3, [false,false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [false,true]⟩ := by
      rfl
    have h17 : run0 (table true) (26*p) ⟨3, [false,false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [false,true]⟩ = some ⟨3, [false,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,false,true] [] [true,true,true,true,true,true,false,true] [false,true,false,true,true,false,true,true] 26
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([false,true]))
    have h18 : run0 (table true) (10) ⟨3, [false,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h19 : run0 (table true) (0) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,false,true,true,false,true,true] p ++ [false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true]) [true,false,true,true,false,true,true] false p).symm
      simp only [run0,he]
    have h20 : run0 (table true) (1) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [false] ++ rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ := by
      rfl
    have h21 : run0 (table true) (24*p) ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 0 [false] [] [true,false,true,true,false,true,true,false] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true]))
    have h22 : run0 (table true) (2) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], [true]⟩ = some ⟨0, [false,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ := by
      rfl
    have h23 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h24 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h25 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h26 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h27 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h28 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h29 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h30 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+147+22*p+6+26*p+10+0+1+24*p+2+0+0+0+0+0+0+0+0 = 96*p+172 by omega] using j30

/-- Exact arbitrary-length block rewrite. -/
theorem r3 (alt : Bool) (p k : Nat) :
    run0 (table alt) (96*p+186) (T2 p) = some (T3 p) := by
  cases alt with
  | false =>
    change run0 (table false) (96*p+186) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h7 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h8 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h9 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h10 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h11 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h12 : run0 (table false) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ := by
      rfl
    have h13 : run0 (table false) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([]))
    have h14 : run0 (table false) (161) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h15 : run0 (table false) (22*p) ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 0 [true] [true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,false,true] 22
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) ([]))
    have h16 : run0 (table false) (7) ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      rfl
    have h17 : run0 (table false) (26*p) ⟨2, [false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 2 [false,true] [] [true,true,true,true,true,true,false,true] [true,false,true,false,true,true,false,true] 26
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) ([true,false,true]))
    have h18 : run0 (table false) (8) ⟨2, [false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      rfl
    have h19 : run0 (table false) (0) ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,false,true,false,true,true,false,true] p ++ [true,false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([false,true]) [false,true,false,true,true,false,true] true p).symm
      simp only [run0,he]
    have h20 : run0 (table false) (1) ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true] ++ rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h21 : run0 (table false) (0) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,false,true,true,false,true,true] p ++ [false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true]) [true,false,true,true,false,true,true] false p).symm
      simp only [run0,he]
    have h22 : run0 (table false) (1) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [false] ++ rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ := by
      rfl
    have h23 : run0 (table false) (24*p) ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 0 [false] [] [true,false,true,true,false,true,true,false] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) ([true]))
    have h24 : run0 (table false) (2) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true]⟩ = some ⟨0, [false,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h25 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h26 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h27 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h28 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h29 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h30 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h31 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h32 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+161+22*p+7+26*p+8+0+1+0+1+24*p+2+0+0+0+0+0+0+0+0 = 96*p+186 by omega] using j32
  | true =>
    change run0 (table true) (96*p+186) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h7 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h8 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h9 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h10 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h11 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h12 : run0 (table true) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ := by
      rfl
    have h13 : run0 (table true) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([]))
    have h14 : run0 (table true) (161) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h15 : run0 (table true) (22*p) ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 0 [true] [true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,false,true] 22
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) ([]))
    have h16 : run0 (table true) (6) ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨3, [false,false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [false,true]⟩ := by
      rfl
    have h17 : run0 (table true) (26*p) ⟨3, [false,false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [false,true]⟩ = some ⟨3, [false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,false,true] [] [true,true,true,true,true,true,false,true] [false,true,false,true,true,false,true,true] 26
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) ([false,true]))
    have h18 : run0 (table true) (10) ⟨3, [false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h19 : run0 (table true) (0) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,false,true,true,false,true,true] p ++ [false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true]) [true,false,true,true,false,true,true] false p).symm
      simp only [run0,he]
    have h20 : run0 (table true) (1) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [false] ++ rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ := by
      rfl
    have h21 : run0 (table true) (24*p) ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 0 [false] [] [true,false,true,true,false,true,true,false] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) ([true]))
    have h22 : run0 (table true) (2) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], [true]⟩ = some ⟨0, [false,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h23 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h24 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h25 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h26 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h27 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h28 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h29 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h30 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+161+22*p+6+26*p+10+0+1+24*p+2+0+0+0+0+0+0+0+0 = 96*p+186 by omega] using j30

/-- Exact arbitrary-length block rewrite. -/
theorem r4 (alt : Bool) (p k : Nat) :
    run0 (table alt) (96*p+210) (T3 (p+1)) = some (G p 0) := by
  cases alt with
  | false =>
    change run0 (table false) (96*p+210) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h7 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h8 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h9 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h10 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h11 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h12 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h13 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h14 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h15 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h16 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h17 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h18 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h19 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h20 : run0 (table false) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h21 : run0 (table false) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) ([]))
    have h22 : run0 (table false) (185) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h23 : run0 (table false) (22*p) ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 0 [true] [true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,false,true] 22
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h24 : run0 (table false) (7) ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      rfl
    have h25 : run0 (table false) (26*p) ⟨2, [false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 2 [false,true] [] [true,true,true,true,true,true,false,true] [true,false,true,false,true,true,false,true] 26
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,false,true]))
    have h26 : run0 (table false) (8) ⟨2, [false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      rfl
    have h27 : run0 (table false) (0) ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,false,true,false,true,true,false,true] p ++ [true,false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([false,true]) [false,true,false,true,true,false,true] true p).symm
      simp only [run0,he]
    have h28 : run0 (table false) (1) ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true] ++ rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h29 : run0 (table false) (0) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,false,true,true,false,true,true] p ++ [false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true]) [true,false,true,true,false,true,true] false p).symm
      simp only [run0,he]
    have h30 : run0 (table false) (1) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false] ++ rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ := by
      rfl
    have h31 : run0 (table false) (24*p) ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 0 [false] [] [true,false,true,true,false,true,true,false] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true]))
    have h32 : run0 (table false) (2) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true]⟩ = some ⟨0, [false,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h33 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h34 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h35 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h36 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h37 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h38 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h39 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h40 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+185+22*p+7+26*p+8+0+1+0+1+24*p+2+0+0+0+0+0+0+0+0 = 96*p+210 by omega] using j40
  | true =>
    change run0 (table true) (96*p+210) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h7 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h8 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h9 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h10 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h11 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h12 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h13 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h14 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h15 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h16 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h17 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h18 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h19 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h20 : run0 (table true) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h21 : run0 (table true) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false]) ([]))
    have h22 : run0 (table true) (185) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h23 : run0 (table true) (22*p) ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 0 [true] [true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,false,true] 22
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h24 : run0 (table true) (6) ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨3, [false,false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true]⟩ := by
      rfl
    have h25 : run0 (table true) (26*p) ⟨3, [false,false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true]⟩ = some ⟨3, [false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,false,true] [] [true,true,true,true,true,true,false,true] [false,true,false,true,true,false,true,true] 26
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([false,true]))
    have h26 : run0 (table true) (10) ⟨3, [false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h27 : run0 (table true) (0) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,false,true,true,false,true,true] p ++ [false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true]) [true,false,true,true,false,true,true] false p).symm
      simp only [run0,he]
    have h28 : run0 (table true) (1) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false] ++ rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ := by
      rfl
    have h29 : run0 (table true) (24*p) ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 0 [false] [] [true,false,true,true,false,true,true,false] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true]))
    have h30 : run0 (table true) (2) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true]⟩ = some ⟨0, [false,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h31 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h32 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h33 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h34 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h35 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h36 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h37 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h38 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+185+22*p+6+26*p+10+0+1+24*p+2+0+0+0+0+0+0+0+0 = 96*p+210 by omega] using j38

/-- Exact arbitrary-length block rewrite. -/
theorem r5 (alt : Bool) (p k : Nat) :
    run0 (table alt) (96*p+190) (G (p+1) k) = some (G p (k+1)) := by
  cases alt with
  | false =>
    change run0 (table false) (96*p+190) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h7 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h8 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h9 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h10 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h11 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h12 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h13 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h14 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h15 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h16 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h17 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h18 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h19 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h20 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h21 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h22 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h23 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h24 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h25 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h26 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h27 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h28 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h29 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h30 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h31 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h32 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h33 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h34 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h35 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h36 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h37 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h38 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h39 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h40 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h41 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h42 : run0 (table false) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h43 : run0 (table false) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h44 : run0 (table false) (165) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h45 : run0 (table false) (22*p) ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 0 [true] [true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,false,true] 22
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h46 : run0 (table false) (7) ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      rfl
    have h47 : run0 (table false) (26*p) ⟨2, [false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 2 [false,true] [] [true,true,true,true,true,true,false,true] [true,false,true,false,true,true,false,true] 26
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,false,true]))
    have h48 : run0 (table false) (8) ⟨2, [false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      rfl
    have h49 : run0 (table false) (0) ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,false,true,false,true,true,false,true] p ++ [true,false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([false,true]) [false,true,false,true,true,false,true] true p).symm
      simp only [run0,he]
    have h50 : run0 (table false) (1) ⟨0, [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true] ++ rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h51 : run0 (table false) (0) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,false,true,true,false,true,true] p ++ [false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true]) [true,false,true,true,false,true,true] false p).symm
      simp only [run0,he]
    have h52 : run0 (table false) (1) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false] ++ rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ := by
      rfl
    have h53 : run0 (table false) (24*p) ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 0 [false] [] [true,false,true,true,false,true,true,false] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true]))
    have h54 : run0 (table false) (2) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true]⟩ = some ⟨0, [false,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h55 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h56 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h57 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h58 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h59 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h60 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h61 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h62 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h63 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h64 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h65 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h66 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h67 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h68 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h69 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h70 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h71 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h72 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h73 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h74 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h75 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h76 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h77 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h78 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h79 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h80 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h81 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h82 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h83 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h84 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h85 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h86 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h87 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h88 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h89 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h90 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h91 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h92 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h93 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h94 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h95 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h96 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h97 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h98 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h99 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h100 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h101 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h102 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h103 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h104 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h105 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h106 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h107 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h108 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    have j69 := join0 j68 h69
    have j70 := join0 j69 h70
    have j71 := join0 j70 h71
    have j72 := join0 j71 h72
    have j73 := join0 j72 h73
    have j74 := join0 j73 h74
    have j75 := join0 j74 h75
    have j76 := join0 j75 h76
    have j77 := join0 j76 h77
    have j78 := join0 j77 h78
    have j79 := join0 j78 h79
    have j80 := join0 j79 h80
    have j81 := join0 j80 h81
    have j82 := join0 j81 h82
    have j83 := join0 j82 h83
    have j84 := join0 j83 h84
    have j85 := join0 j84 h85
    have j86 := join0 j85 h86
    have j87 := join0 j86 h87
    have j88 := join0 j87 h88
    have j89 := join0 j88 h89
    have j90 := join0 j89 h90
    have j91 := join0 j90 h91
    have j92 := join0 j91 h92
    have j93 := join0 j92 h93
    have j94 := join0 j93 h94
    have j95 := join0 j94 h95
    have j96 := join0 j95 h96
    have j97 := join0 j96 h97
    have j98 := join0 j97 h98
    have j99 := join0 j98 h99
    have j100 := join0 j99 h100
    have j101 := join0 j100 h101
    have j102 := join0 j101 h102
    have j103 := join0 j102 h103
    have j104 := join0 j103 h104
    have j105 := join0 j104 h105
    have j106 := join0 j105 h106
    have j107 := join0 j106 h107
    have j108 := join0 j107 h108
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+165+22*p+7+26*p+8+0+1+0+1+24*p+2+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 96*p+190 by omega] using j108
  | true =>
    change run0 (table true) (96*p+190) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h7 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h8 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h9 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h10 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h11 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h12 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h13 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h14 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h15 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h16 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h17 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h18 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h19 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h20 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h21 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h22 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h23 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h24 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h25 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h26 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h27 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h28 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h29 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h30 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h31 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h32 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h33 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h34 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h35 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h36 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h37 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h38 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h39 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h40 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h41 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h42 : run0 (table true) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h43 : run0 (table true) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h44 : run0 (table true) (165) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h45 : run0 (table true) (22*p) ⟨0, [true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 0 [true] [true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,false,true] 22
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h46 : run0 (table true) (6) ⟨0, [true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨3, [false,false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true]⟩ := by
      rfl
    have h47 : run0 (table true) (26*p) ⟨3, [false,false,true] ++ rep [true,true,true,true,true,true,false,true] p ++ [false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true]⟩ = some ⟨3, [false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,false,true] [] [true,true,true,true,true,true,false,true] [false,true,false,true,true,false,true,true] 26
          (by intro L R; rfl) p ([false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([false,true]))
    have h48 : run0 (table true) (10) ⟨3, [false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h49 : run0 (table true) (0) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,false,true,true,false,true,true] p ++ [false,true] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true]) [true,false,true,true,false,true,true] false p).symm
      simp only [run0,he]
    have h50 : run0 (table true) (1) ⟨1, [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false] ++ rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ := by
      rfl
    have h51 : run0 (table true) (24*p) ⟨0, [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,true,false,true,true,false] p ++ [true]⟩ = some ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 0 [false] [] [true,false,true,true,false,true,true,false] [true,true,true,true,false,true,true,true] 24
          (by intro L R; rfl) p ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true]))
    have h52 : run0 (table true) (2) ⟨0, [false] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true]⟩ = some ⟨0, [false,true,true] ++ rep [true,true,true,true,false,true,true,true] p ++ [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h53 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h54 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h55 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h56 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h57 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h58 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h59 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h60 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h61 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h62 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h63 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h64 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h65 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h66 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h67 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h68 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h69 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h70 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h71 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h72 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h73 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h74 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h75 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h76 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h77 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h78 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h79 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h80 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h81 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h82 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h83 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h84 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h85 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h86 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h87 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h88 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h89 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h90 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h91 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h92 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h93 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h94 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h95 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h96 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h97 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h98 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h99 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h100 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h101 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h102 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h103 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h104 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h105 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h106 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    have j69 := join0 j68 h69
    have j70 := join0 j69 h70
    have j71 := join0 j70 h71
    have j72 := join0 j71 h72
    have j73 := join0 j72 h73
    have j74 := join0 j73 h74
    have j75 := join0 j74 h75
    have j76 := join0 j75 h76
    have j77 := join0 j76 h77
    have j78 := join0 j77 h78
    have j79 := join0 j78 h79
    have j80 := join0 j79 h80
    have j81 := join0 j80 h81
    have j82 := join0 j81 h82
    have j83 := join0 j82 h83
    have j84 := join0 j83 h84
    have j85 := join0 j84 h85
    have j86 := join0 j85 h86
    have j87 := join0 j86 h87
    have j88 := join0 j87 h88
    have j89 := join0 j88 h89
    have j90 := join0 j89 h90
    have j91 := join0 j90 h91
    have j92 := join0 j91 h92
    have j93 := join0 j92 h93
    have j94 := join0 j93 h94
    have j95 := join0 j94 h95
    have j96 := join0 j95 h96
    have j97 := join0 j96 h97
    have j98 := join0 j97 h98
    have j99 := join0 j98 h99
    have j100 := join0 j99 h100
    have j101 := join0 j100 h101
    have j102 := join0 j101 h102
    have j103 := join0 j102 h103
    have j104 := join0 j103 h104
    have j105 := join0 j104 h105
    have j106 := join0 j105 h106
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+165+22*p+6+26*p+10+0+1+24*p+2+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 96*p+190 by omega] using j106

/-- Exact arbitrary-length block rewrite. -/
theorem r6 (alt : Bool) (p k : Nat) :
    run0 (table alt) (139) (G 0 k) = some (H (k+1)) := by
  cases alt with
  | false =>
    change run0 (table false) (139) ⟨0, [false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h1 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h2 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h3 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h4 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h5 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h6 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h7 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h8 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h9 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h10 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h11 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h12 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h13 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h14 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h15 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h16 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h17 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h18 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h19 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h20 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h21 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h22 : run0 (table false) (139) ⟨0, [false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h23 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h24 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h25 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h26 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h27 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h28 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h29 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h30 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h31 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h32 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h33 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h34 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h35 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h36 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h37 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h38 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h39 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h40 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h41 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h42 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h43 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h44 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h45 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h46 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h47 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h48 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h49 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h50 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h51 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h52 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h53 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h54 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h55 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h56 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h57 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h58 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h59 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h60 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h61 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h62 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h63 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h64 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h65 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h66 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h67 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h68 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+139+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 139 by omega] using j68
  | true =>
    change run0 (table true) (139) ⟨0, [false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h1 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h2 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h3 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h4 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h5 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h6 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h7 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h8 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h9 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h10 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h11 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h12 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h13 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h14 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h15 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h16 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h17 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h18 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h19 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h20 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h21 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h22 : run0 (table true) (139) ⟨0, [false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h23 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h24 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h25 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h26 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h27 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h28 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h29 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h30 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h31 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h32 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h33 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h34 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h35 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h36 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h37 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h38 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h39 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h40 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h41 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h42 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h43 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h44 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h45 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h46 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h47 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h48 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h49 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h50 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h51 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h52 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h53 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h54 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h55 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h56 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h57 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h58 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h59 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h60 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h61 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h62 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h63 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h64 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h65 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h66 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h67 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h68 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+139+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 139 by omega] using j68

/-- Exact arbitrary-length block rewrite. -/
theorem r7 (alt : Bool) (p k : Nat) :
    run0 (table alt) (98) (H k) = some (Q 1 (k+1)) := by
  cases alt with
  | false =>
    change run0 (table false) (98) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h1 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h2 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h3 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h4 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h5 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h6 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h7 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h8 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h9 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h10 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h11 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h12 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h13 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h14 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h15 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h16 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h17 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h18 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h19 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h20 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h21 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h22 : run0 (table false) (98) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h23 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h24 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h25 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h26 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h27 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h28 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h29 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h30 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h31 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h32 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h33 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h34 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h35 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h36 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h37 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h38 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h39 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h40 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h41 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h42 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h43 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h44 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h45 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h46 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h47 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h48 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h49 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h50 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h51 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h52 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h53 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h54 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h55 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h56 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h57 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h58 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h59 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h60 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h61 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h62 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h63 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h64 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h65 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h66 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h67 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h68 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+98+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 98 by omega] using j68
  | true =>
    change run0 (table true) (98) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h1 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h2 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h3 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h4 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h5 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h6 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h7 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h8 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h9 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h10 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h11 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h12 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h13 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h14 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h15 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h16 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h17 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h18 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h19 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h20 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h21 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h22 : run0 (table true) (98) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h23 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h24 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h25 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h26 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h27 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h28 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h29 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h30 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h31 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h32 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h33 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h34 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h35 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h36 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h37 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h38 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h39 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h40 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h41 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h42 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h43 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h44 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h45 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h46 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h47 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h48 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h49 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h50 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h51 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h52 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h53 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h54 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h55 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h56 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h57 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h58 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h59 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h60 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h61 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h62 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h63 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h64 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h65 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h66 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h67 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h68 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+98+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 98 by omega] using j68

/-- Exact arbitrary-length block rewrite. -/
theorem r8 (alt : Bool) (p k : Nat) :
    run0 (table alt) (96*p+394) (Q (p+1) (k+2)) = some (Q (p+3) (k+1)) := by
  cases alt with
  | false =>
    change run0 (table false) (96*p+394) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h7 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h8 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h9 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h10 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h11 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h12 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h13 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h14 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h15 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h16 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h17 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h18 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h19 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h20 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h21 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h22 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h23 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h24 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h25 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h26 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h27 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h28 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h29 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h30 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h31 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h32 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h33 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h34 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h35 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h36 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h37 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h38 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h39 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h40 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h41 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h42 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h43 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h44 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h45 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h46 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h47 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h48 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h49 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h50 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h51 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h52 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h53 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h54 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h55 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h56 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h57 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h58 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h59 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h60 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h61 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h62 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h63 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h64 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h65 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h66 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h67 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h68 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h69 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h70 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h71 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h72 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h73 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h74 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h75 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h76 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h77 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h78 : run0 (table false) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h79 : run0 (table false) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h80 : run0 (table false) (81) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨2, rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h81 : run0 (table false) (0) ⟨2, rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h82 : run0 (table false) (1) ⟨2, [false] ++ rep [true,true,true,false,true,true,true,true,true,true,true,false] k ++ [true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨4, rep [true,true,true,false,true,true,true,true,true,true,true,false] k ++ [true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h83 : run0 (table false) (0) ⟨4, rep [true,true,true,false,true,true,true,true,true,true,true,false] k ++ [true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,true,true,false,true,true,true,true,true,true,true,false] k ++ [true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h84 : run0 (table false) (3) ⟨4, [true] ++ rep [true,true,false,true,true,true,true,true,true,true,false,true] k ++ [true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨2, rep [true,true,false,true,true,true,true,true,true,true,false,true] k ++ [true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h85 : run0 (table false) (0) ⟨2, rep [true,true,false,true,true,true,true,true,true,true,false,true] k ++ [true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,true,false,true,true,true,true,true,true,true,false,true] k ++ [true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h86 : run0 (table false) (1) ⟨2, [true] ++ rep [true,false,true,true,true,true,true,true,true,false,true,true] k ++ [true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨3, rep [true,false,true,true,true,true,true,true,true,false,true,true] k ++ [true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h87 : run0 (table false) (0) ⟨3, rep [true,false,true,true,true,true,true,true,true,false,true,true] k ++ [true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,false,true,true,true,true,true,true,true,false,true,true] k ++ [true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h88 : run0 (table false) (7) ⟨3, [true] ++ rep [false,true,true,true,true,true,true,true,false,true,true,true] k ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨4, rep [false,true,true,true,true,true,true,true,false,true,true,true] k ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h89 : run0 (table false) (0) ⟨4, rep [false,true,true,true,true,true,true,true,false,true,true,true] k ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,true,true,true,true,true,true,false,true,true,true] k ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h90 : run0 (table false) (92) ⟨4, [false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨2, [false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h91 : run0 (table false) (22*p) ⟨2, [false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨2, [false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 2 [false,true,false,false] [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,true,false] 22
          (by intro L R; rfl) p ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h92 : run0 (table false) (41) ⟨2, [false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true]⟩ = some ⟨2, [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      rfl
    have h93 : run0 (table false) (26*p) ⟨2, [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 2 [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] [] [true,true,true,true,true,true,true,false] [true,false,true,false,true,true,false,true] 26
          (by intro L R; rfl) p ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,false,true]))
    have h94 : run0 (table false) (75) ⟨2, [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      rfl
    have h95 : run0 (table false) (24*p) ⟨4, [true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨4, [true,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 4 [true,false,true,false,false] [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,true,false] 24
          (by intro L R; rfl) p ([true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,false,true]))
    have h96 : run0 (table false) (87) ⟨4, [true,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true]⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h97 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h98 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h99 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h100 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h101 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h102 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h103 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h104 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h105 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h106 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h107 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h108 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h109 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h110 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h111 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h112 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h113 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h114 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h115 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h116 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h117 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h118 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h119 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h120 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h121 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h122 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h123 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h124 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h125 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h126 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h127 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h128 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h129 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h130 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h131 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h132 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h133 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h134 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h135 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h136 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h137 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h138 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h139 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h140 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h141 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h142 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h143 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h144 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h145 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h146 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h147 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h148 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h149 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h150 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h151 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h152 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h153 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h154 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h155 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h156 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h157 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h158 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h159 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h160 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h161 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h162 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h163 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h164 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h165 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h166 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h167 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h168 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h169 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h170 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h171 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h172 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h173 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h174 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h175 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h176 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h177 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h178 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h179 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h180 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h181 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h182 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h183 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h184 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h185 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h186 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h187 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h188 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h189 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h190 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h191 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h192 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h193 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h194 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h195 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h196 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    have j69 := join0 j68 h69
    have j70 := join0 j69 h70
    have j71 := join0 j70 h71
    have j72 := join0 j71 h72
    have j73 := join0 j72 h73
    have j74 := join0 j73 h74
    have j75 := join0 j74 h75
    have j76 := join0 j75 h76
    have j77 := join0 j76 h77
    have j78 := join0 j77 h78
    have j79 := join0 j78 h79
    have j80 := join0 j79 h80
    have j81 := join0 j80 h81
    have j82 := join0 j81 h82
    have j83 := join0 j82 h83
    have j84 := join0 j83 h84
    have j85 := join0 j84 h85
    have j86 := join0 j85 h86
    have j87 := join0 j86 h87
    have j88 := join0 j87 h88
    have j89 := join0 j88 h89
    have j90 := join0 j89 h90
    have j91 := join0 j90 h91
    have j92 := join0 j91 h92
    have j93 := join0 j92 h93
    have j94 := join0 j93 h94
    have j95 := join0 j94 h95
    have j96 := join0 j95 h96
    have j97 := join0 j96 h97
    have j98 := join0 j97 h98
    have j99 := join0 j98 h99
    have j100 := join0 j99 h100
    have j101 := join0 j100 h101
    have j102 := join0 j101 h102
    have j103 := join0 j102 h103
    have j104 := join0 j103 h104
    have j105 := join0 j104 h105
    have j106 := join0 j105 h106
    have j107 := join0 j106 h107
    have j108 := join0 j107 h108
    have j109 := join0 j108 h109
    have j110 := join0 j109 h110
    have j111 := join0 j110 h111
    have j112 := join0 j111 h112
    have j113 := join0 j112 h113
    have j114 := join0 j113 h114
    have j115 := join0 j114 h115
    have j116 := join0 j115 h116
    have j117 := join0 j116 h117
    have j118 := join0 j117 h118
    have j119 := join0 j118 h119
    have j120 := join0 j119 h120
    have j121 := join0 j120 h121
    have j122 := join0 j121 h122
    have j123 := join0 j122 h123
    have j124 := join0 j123 h124
    have j125 := join0 j124 h125
    have j126 := join0 j125 h126
    have j127 := join0 j126 h127
    have j128 := join0 j127 h128
    have j129 := join0 j128 h129
    have j130 := join0 j129 h130
    have j131 := join0 j130 h131
    have j132 := join0 j131 h132
    have j133 := join0 j132 h133
    have j134 := join0 j133 h134
    have j135 := join0 j134 h135
    have j136 := join0 j135 h136
    have j137 := join0 j136 h137
    have j138 := join0 j137 h138
    have j139 := join0 j138 h139
    have j140 := join0 j139 h140
    have j141 := join0 j140 h141
    have j142 := join0 j141 h142
    have j143 := join0 j142 h143
    have j144 := join0 j143 h144
    have j145 := join0 j144 h145
    have j146 := join0 j145 h146
    have j147 := join0 j146 h147
    have j148 := join0 j147 h148
    have j149 := join0 j148 h149
    have j150 := join0 j149 h150
    have j151 := join0 j150 h151
    have j152 := join0 j151 h152
    have j153 := join0 j152 h153
    have j154 := join0 j153 h154
    have j155 := join0 j154 h155
    have j156 := join0 j155 h156
    have j157 := join0 j156 h157
    have j158 := join0 j157 h158
    have j159 := join0 j158 h159
    have j160 := join0 j159 h160
    have j161 := join0 j160 h161
    have j162 := join0 j161 h162
    have j163 := join0 j162 h163
    have j164 := join0 j163 h164
    have j165 := join0 j164 h165
    have j166 := join0 j165 h166
    have j167 := join0 j166 h167
    have j168 := join0 j167 h168
    have j169 := join0 j168 h169
    have j170 := join0 j169 h170
    have j171 := join0 j170 h171
    have j172 := join0 j171 h172
    have j173 := join0 j172 h173
    have j174 := join0 j173 h174
    have j175 := join0 j174 h175
    have j176 := join0 j175 h176
    have j177 := join0 j176 h177
    have j178 := join0 j177 h178
    have j179 := join0 j178 h179
    have j180 := join0 j179 h180
    have j181 := join0 j180 h181
    have j182 := join0 j181 h182
    have j183 := join0 j182 h183
    have j184 := join0 j183 h184
    have j185 := join0 j184 h185
    have j186 := join0 j185 h186
    have j187 := join0 j186 h187
    have j188 := join0 j187 h188
    have j189 := join0 j188 h189
    have j190 := join0 j189 h190
    have j191 := join0 j190 h191
    have j192 := join0 j191 h192
    have j193 := join0 j192 h193
    have j194 := join0 j193 h194
    have j195 := join0 j194 h195
    have j196 := join0 j195 h196
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+81+0+1+0+3+0+1+0+7+0+92+22*p+41+26*p+75+24*p+87+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 96*p+394 by omega] using j196
  | true =>
    change run0 (table true) (96*p+394) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h7 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h8 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h9 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h10 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h11 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h12 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h13 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h14 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h15 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h16 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h17 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h18 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h19 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h20 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h21 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h22 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h23 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h24 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h25 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h26 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h27 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h28 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h29 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h30 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h31 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h32 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h33 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h34 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h35 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h36 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h37 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h38 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h39 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h40 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h41 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h42 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h43 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h44 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h45 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h46 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h47 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h48 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h49 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h50 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h51 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h52 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h53 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h54 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h55 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h56 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h57 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h58 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h59 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h60 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h61 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h62 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h63 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h64 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h65 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h66 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h67 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h68 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h69 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h70 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h71 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h72 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h73 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h74 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h75 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h76 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h77 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h78 : run0 (table true) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h79 : run0 (table true) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h80 : run0 (table true) (81) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨2, rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h81 : run0 (table true) (0) ⟨2, rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h82 : run0 (table true) (1) ⟨2, [false] ++ rep [true,true,true,false,true,true,true,true,true,true,true,false] k ++ [true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨4, rep [true,true,true,false,true,true,true,true,true,true,true,false] k ++ [true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h83 : run0 (table true) (0) ⟨4, rep [true,true,true,false,true,true,true,true,true,true,true,false] k ++ [true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,true,true,false,true,true,true,true,true,true,true,false] k ++ [true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h84 : run0 (table true) (3) ⟨4, [true] ++ rep [true,true,false,true,true,true,true,true,true,true,false,true] k ++ [true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨2, rep [true,true,false,true,true,true,true,true,true,true,false,true] k ++ [true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h85 : run0 (table true) (0) ⟨2, rep [true,true,false,true,true,true,true,true,true,true,false,true] k ++ [true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,true,false,true,true,true,true,true,true,true,false,true] k ++ [true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h86 : run0 (table true) (1) ⟨2, [true] ++ rep [true,false,true,true,true,true,true,true,true,false,true,true] k ++ [true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨3, rep [true,false,true,true,true,true,true,true,true,false,true,true] k ++ [true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h87 : run0 (table true) (0) ⟨3, rep [true,false,true,true,true,true,true,true,true,false,true,true] k ++ [true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [true,false,true,true,true,true,true,true,true,false,true,true] k ++ [true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h88 : run0 (table true) (7) ⟨3, [true] ++ rep [false,true,true,true,true,true,true,true,false,true,true,true] k ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨4, rep [false,true,true,true,true,true,true,true,false,true,true,true] k ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h89 : run0 (table true) (0) ⟨4, rep [false,true,true,true,true,true,true,true,false,true,true,true] k ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨[object Object], [], []⟩ := by
      have he : rep [false,true,true,true,true,true,true,true,false,true,true,true] k ++ [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h90 : run0 (table true) (91) ⟨4, [false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨3, [false,false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h91 : run0 (table true) (22*p) ⟨3, [false,false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨3, [false,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,true,true,false,true,true,false,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 3 [false,false,true,false,false] [false,true,true,true,false,true,true,false,true,false,true,true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,true,false] 22
          (by intro L R; rfl) p ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h92 : run0 (table true) (41) ⟨3, [false,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,true,true,false,true,true,false,true,false,true,true,false,true]⟩ = some ⟨3, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true]⟩ := by
      rfl
    have h93 : run0 (table true) (26*p) ⟨3, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true]⟩ = some ⟨3, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] [] [true,true,true,true,true,true,true,false] [false,true,false,true,true,false,true,true] 26
          (by intro L R; rfl) p ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([false,true]))
    have h94 : run0 (table true) (76) ⟨3, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true] ++ rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h95 : run0 (table true) (24*p) ⟨4, [true,false,true,false,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true] ++ rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨4, [true,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 4 [true,false,true,false,false] [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true] [false,true,false,true,true,false,true,true] [true,true,true,true,true,true,true,false] 24
          (by intro L R; rfl) p ([true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([false,true]))
    have h96 : run0 (table true) (87) ⟨4, [true,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true]⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h97 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h98 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h99 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h100 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h101 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h102 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h103 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h104 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h105 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h106 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h107 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h108 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h109 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h110 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h111 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h112 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h113 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h114 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h115 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h116 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h117 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h118 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h119 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h120 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h121 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h122 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h123 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h124 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h125 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h126 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h127 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false,true,true,true,false] k ++ [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h128 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h129 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h130 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h131 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h132 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k)
      simp only [run0,he]
    have h133 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k)
      simp only [run0,he]
    have h134 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k)
      simp only [run0,he]
    have h135 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k)
      simp only [run0,he]
    have h136 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k)
      simp only [run0,he]
    have h137 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h138 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k)
      simp only [run0,he]
    have h139 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k)
      simp only [run0,he]
    have h140 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k)
      simp only [run0,he]
    have h141 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k)
      simp only [run0,he]
    have h142 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k)
      simp only [run0,he]
    have h143 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k)
      simp only [run0,he]
    have h144 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h145 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h146 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h147 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h148 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h149 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h150 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h151 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h152 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h153 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h154 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h155 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,true,true,true,true] false k).symm
      simp only [run0,he]
    have h156 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true,true,true,true,false] true k).symm
      simp only [run0,he]
    have h157 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h158 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h159 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true,false,true,true,true] false k).symm
      simp only [run0,he]
    have h160 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false,true,true,true,false] true k).symm
      simp only [run0,he]
    have h161 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true,true,true,false,true] true k).symm
      simp only [run0,he]
    have h162 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true,true,false,true,true] true k).symm
      simp only [run0,he]
    have h163 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true,false,true,true,true] true k).symm
      simp only [run0,he]
    have h164 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,false,true,true,true,true] true k).symm
      simp only [run0,he]
    have h165 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,false,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h166 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false] ++ rep [true,true,true,true,true,true,false,true] p ++ [true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,false,true,true,true,true,true,true] true k).symm
      simp only [run0,he]
    have h167 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h168 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h169 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h170 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h171 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h172 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h173 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h174 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h175 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h176 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h177 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h178 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h179 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h180 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h181 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h182 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h183 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h184 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h185 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h186 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h187 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h188 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h189 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h190 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h191 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h192 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h193 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h194 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h195 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h196 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,false,true,true,true,true,true,true,true] k ++ [false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    have j69 := join0 j68 h69
    have j70 := join0 j69 h70
    have j71 := join0 j70 h71
    have j72 := join0 j71 h72
    have j73 := join0 j72 h73
    have j74 := join0 j73 h74
    have j75 := join0 j74 h75
    have j76 := join0 j75 h76
    have j77 := join0 j76 h77
    have j78 := join0 j77 h78
    have j79 := join0 j78 h79
    have j80 := join0 j79 h80
    have j81 := join0 j80 h81
    have j82 := join0 j81 h82
    have j83 := join0 j82 h83
    have j84 := join0 j83 h84
    have j85 := join0 j84 h85
    have j86 := join0 j85 h86
    have j87 := join0 j86 h87
    have j88 := join0 j87 h88
    have j89 := join0 j88 h89
    have j90 := join0 j89 h90
    have j91 := join0 j90 h91
    have j92 := join0 j91 h92
    have j93 := join0 j92 h93
    have j94 := join0 j93 h94
    have j95 := join0 j94 h95
    have j96 := join0 j95 h96
    have j97 := join0 j96 h97
    have j98 := join0 j97 h98
    have j99 := join0 j98 h99
    have j100 := join0 j99 h100
    have j101 := join0 j100 h101
    have j102 := join0 j101 h102
    have j103 := join0 j102 h103
    have j104 := join0 j103 h104
    have j105 := join0 j104 h105
    have j106 := join0 j105 h106
    have j107 := join0 j106 h107
    have j108 := join0 j107 h108
    have j109 := join0 j108 h109
    have j110 := join0 j109 h110
    have j111 := join0 j110 h111
    have j112 := join0 j111 h112
    have j113 := join0 j112 h113
    have j114 := join0 j113 h114
    have j115 := join0 j114 h115
    have j116 := join0 j115 h116
    have j117 := join0 j116 h117
    have j118 := join0 j117 h118
    have j119 := join0 j118 h119
    have j120 := join0 j119 h120
    have j121 := join0 j120 h121
    have j122 := join0 j121 h122
    have j123 := join0 j122 h123
    have j124 := join0 j123 h124
    have j125 := join0 j124 h125
    have j126 := join0 j125 h126
    have j127 := join0 j126 h127
    have j128 := join0 j127 h128
    have j129 := join0 j128 h129
    have j130 := join0 j129 h130
    have j131 := join0 j130 h131
    have j132 := join0 j131 h132
    have j133 := join0 j132 h133
    have j134 := join0 j133 h134
    have j135 := join0 j134 h135
    have j136 := join0 j135 h136
    have j137 := join0 j136 h137
    have j138 := join0 j137 h138
    have j139 := join0 j138 h139
    have j140 := join0 j139 h140
    have j141 := join0 j140 h141
    have j142 := join0 j141 h142
    have j143 := join0 j142 h143
    have j144 := join0 j143 h144
    have j145 := join0 j144 h145
    have j146 := join0 j145 h146
    have j147 := join0 j146 h147
    have j148 := join0 j147 h148
    have j149 := join0 j148 h149
    have j150 := join0 j149 h150
    have j151 := join0 j150 h151
    have j152 := join0 j151 h152
    have j153 := join0 j152 h153
    have j154 := join0 j153 h154
    have j155 := join0 j154 h155
    have j156 := join0 j155 h156
    have j157 := join0 j156 h157
    have j158 := join0 j157 h158
    have j159 := join0 j158 h159
    have j160 := join0 j159 h160
    have j161 := join0 j160 h161
    have j162 := join0 j161 h162
    have j163 := join0 j162 h163
    have j164 := join0 j163 h164
    have j165 := join0 j164 h165
    have j166 := join0 j165 h166
    have j167 := join0 j166 h167
    have j168 := join0 j167 h168
    have j169 := join0 j168 h169
    have j170 := join0 j169 h170
    have j171 := join0 j170 h171
    have j172 := join0 j171 h172
    have j173 := join0 j172 h173
    have j174 := join0 j173 h174
    have j175 := join0 j174 h175
    have j176 := join0 j175 h176
    have j177 := join0 j176 h177
    have j178 := join0 j177 h178
    have j179 := join0 j178 h179
    have j180 := join0 j179 h180
    have j181 := join0 j180 h181
    have j182 := join0 j181 h182
    have j183 := join0 j182 h183
    have j184 := join0 j183 h184
    have j185 := join0 j184 h185
    have j186 := join0 j185 h186
    have j187 := join0 j186 h187
    have j188 := join0 j187 h188
    have j189 := join0 j188 h189
    have j190 := join0 j189 h190
    have j191 := join0 j190 h191
    have j192 := join0 j191 h192
    have j193 := join0 j192 h193
    have j194 := join0 j193 h194
    have j195 := join0 j194 h195
    have j196 := join0 j195 h196
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+81+0+1+0+3+0+1+0+7+0+91+22*p+41+26*p+76+24*p+87+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 96*p+394 by omega] using j196

/-- Exact arbitrary-length block rewrite. -/
theorem r9 (alt : Bool) (p k : Nat) :
    run0 (table alt) (96*p+496) (Q (p+1) 1) = some (S (p+3)) := by
  cases alt with
  | false =>
    change run0 (table false) (96*p+496) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h7 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h8 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h9 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h10 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h11 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h12 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h13 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h14 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h15 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h16 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h17 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h18 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h19 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h20 : run0 (table false) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h21 : run0 (table false) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h22 : run0 (table false) (287) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨2, [false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h23 : run0 (table false) (22*p) ⟨2, [false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨2, [false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 2 [false,true,false,false] [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,true,false] 22
          (by intro L R; rfl) p ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h24 : run0 (table false) (41) ⟨2, [false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true,true,true,false,true,true,false,true,false,true,true,false,true]⟩ = some ⟨2, [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ := by
      rfl
    have h25 : run0 (table false) (26*p) ⟨2, [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [true,false,true]⟩ = some ⟨2, [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table false) 2 [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] [] [true,true,true,true,true,true,true,false] [true,false,true,false,true,true,false,true] 26
          (by intro L R; rfl) p ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,false,true]))
    have h26 : run0 (table false) (75) ⟨2, [false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ := by
      rfl
    have h27 : run0 (table false) (24*p) ⟨4, [true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p ++ [true,false,true]⟩ = some ⟨4, [true,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table false) 4 [true,false,true,false,false] [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,true,false] 24
          (by intro L R; rfl) p ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,false,true]))
    have h28 : run0 (table false) (87) ⟨4, [true,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true]⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h29 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h30 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h31 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h32 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h33 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h34 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h35 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h36 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h37 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h38 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h39 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h40 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h41 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h42 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h43 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h44 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h45 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h46 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h47 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h48 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h49 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h50 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h51 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h52 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h53 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h54 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h55 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h56 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h57 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h58 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h59 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h60 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h61 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h62 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h63 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h64 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h65 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h66 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h67 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h68 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h69 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h70 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h71 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h72 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h73 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h74 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h75 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h76 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h77 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h78 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h79 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h80 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h81 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h82 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h83 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h84 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h85 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h86 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h87 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h88 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h89 : run0 (table false) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    have j69 := join0 j68 h69
    have j70 := join0 j69 h70
    have j71 := join0 j70 h71
    have j72 := join0 j71 h72
    have j73 := join0 j72 h73
    have j74 := join0 j73 h74
    have j75 := join0 j74 h75
    have j76 := join0 j75 h76
    have j77 := join0 j76 h77
    have j78 := join0 j77 h78
    have j79 := join0 j78 h79
    have j80 := join0 j79 h80
    have j81 := join0 j80 h81
    have j82 := join0 j81 h82
    have j83 := join0 j82 h83
    have j84 := join0 j83 h84
    have j85 := join0 j84 h85
    have j86 := join0 j85 h86
    have j87 := join0 j86 h87
    have j88 := join0 j87 h88
    have j89 := join0 j88 h89
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+287+22*p+41+26*p+75+24*p+87+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 96*p+496 by omega] using j89
  | true =>
    change run0 (table true) (96*p+496) ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩
    have h0 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h1 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h2 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h3 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h4 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h5 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h6 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h7 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h8 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h9 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h10 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h11 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h12 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h13 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h14 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h15 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h16 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h17 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h18 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h19 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h20 : run0 (table true) (6) ⟨0, [false,true,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h21 : run0 (table true) (24*p) ⟨3, [false,true,false,false,true,true,true,true,true] ++ rep [false,true,true,true,true,true,true,true] p ++ [false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ = some ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,true,false,false,true,true,true,true,true] [] [false,true,true,true,true,true,true,true] [true,false,true,false,true,true,false,true] 24
          (by intro L R; rfl) p ([false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h22 : run0 (table true) (286) ⟨3, [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨3, [false,false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ := by
      rfl
    have h23 : run0 (table true) (22*p) ⟨3, [false,false,true,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,true,true,false,true,true,false,true,false,true,true,false,true] ++ rep [true,false,true,false,true,true,false,true] p⟩ = some ⟨3, [false,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,true,true,false,true,true,false,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 3 [false,false,true,false,false] [false,true,true,true,false,true,true,false,true,false,true,true,false,true] [true,false,true,false,true,true,false,true] [true,true,true,true,true,true,true,false] 22
          (by intro L R; rfl) p ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([]))
    have h24 : run0 (table true) (41) ⟨3, [false,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,true,true,false,true,true,false,true,false,true,true,false,true]⟩ = some ⟨3, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true]⟩ := by
      rfl
    have h25 : run0 (table true) (26*p) ⟨3, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true]⟩ = some ⟨3, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepL (table true) 3 [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] [] [true,true,true,true,true,true,true,false] [false,true,false,true,true,false,true,true] 26
          (by intro L R; rfl) p ([true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([false,true]))
    have h26 : run0 (table true) (76) ⟨3, [false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true] ++ rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ := by
      rfl
    have h27 : run0 (table true) (24*p) ⟨4, [true,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true] ++ rep [false,true,false,true,true,false,true,true] p ++ [false,true]⟩ = some ⟨4, [true,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true]⟩ := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (sweepR (table true) 4 [true,false,true,false,false] [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true] [false,true,false,true,true,false,true,true] [true,true,true,true,true,true,true,false] 24
          (by intro L R; rfl) p ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([false,true]))
    have h28 : run0 (table true) (87) ⟨4, [true,false,true,false,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], [false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true]⟩ = some ⟨0, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false] ++ rep [true,true,true,true,true,true,true,false] p ++ [true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false], []⟩ := by
      rfl
    have h29 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h30 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h31 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h32 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h33 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h34 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h35 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h36 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h37 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h38 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h39 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h40 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h41 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h42 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h43 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h44 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h45 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h46 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h47 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h48 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h49 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h50 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h51 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h52 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p)
      simp only [run0,he]
    have h53 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p)
      simp only [run0,he]
    have h54 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p)
      simp only [run0,he]
    have h55 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p)
      simp only [run0,he]
    have h56 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p)
      simp only [run0,he]
    have h57 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p)
      simp only [run0,he]
    have h58 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p)
      simp only [run0,he]
    have h59 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p)
      simp only [run0,he]
    have h60 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h61 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h62 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h63 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h64 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h65 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h66 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h67 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h68 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h69 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h70 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h71 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h72 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h73 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h74 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h75 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h76 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h77 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h78 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h79 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h80 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h81 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h82 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]) ([true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,true] false p).symm
      simp only [run0,he]
    have h83 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) ([true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,true,false] true p).symm
      simp only [run0,he]
    have h84 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,true,false,true] true p).symm
      simp only [run0,he]
    have h85 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true]) ([true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,true,false,true,true] true p).symm
      simp only [run0,he]
    have h86 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true]) ([true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,true,false,true,true,true] true p).symm
      simp only [run0,he]
    have h87 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]) ([true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,true,false,true,true,true,true] true p).symm
      simp only [run0,he]
    have h88 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true]) ([true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [true,false,true,true,true,true,true] true p).symm
      simp only [run0,he]
    have h89 : run0 (table true) (0) ⟨[object Object], [], []⟩ = some ⟨[object Object], [], []⟩ := by
      have he : [] = [] := by
        simpa only [List.append_assoc,List.nil_append,List.append_nil] using (moveCut ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]) ([false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]) [false,true,true,true,true,true,true] true p).symm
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
    have j32 := join0 j31 h32
    have j33 := join0 j32 h33
    have j34 := join0 j33 h34
    have j35 := join0 j34 h35
    have j36 := join0 j35 h36
    have j37 := join0 j36 h37
    have j38 := join0 j37 h38
    have j39 := join0 j38 h39
    have j40 := join0 j39 h40
    have j41 := join0 j40 h41
    have j42 := join0 j41 h42
    have j43 := join0 j42 h43
    have j44 := join0 j43 h44
    have j45 := join0 j44 h45
    have j46 := join0 j45 h46
    have j47 := join0 j46 h47
    have j48 := join0 j47 h48
    have j49 := join0 j48 h49
    have j50 := join0 j49 h50
    have j51 := join0 j50 h51
    have j52 := join0 j51 h52
    have j53 := join0 j52 h53
    have j54 := join0 j53 h54
    have j55 := join0 j54 h55
    have j56 := join0 j55 h56
    have j57 := join0 j56 h57
    have j58 := join0 j57 h58
    have j59 := join0 j58 h59
    have j60 := join0 j59 h60
    have j61 := join0 j60 h61
    have j62 := join0 j61 h62
    have j63 := join0 j62 h63
    have j64 := join0 j63 h64
    have j65 := join0 j64 h65
    have j66 := join0 j65 h66
    have j67 := join0 j66 h67
    have j68 := join0 j67 h68
    have j69 := join0 j68 h69
    have j70 := join0 j69 h70
    have j71 := join0 j70 h71
    have j72 := join0 j71 h72
    have j73 := join0 j72 h73
    have j74 := join0 j73 h74
    have j75 := join0 j74 h75
    have j76 := join0 j75 h76
    have j77 := join0 j76 h77
    have j78 := join0 j77 h78
    have j79 := join0 j78 h79
    have j80 := join0 j79 h80
    have j81 := join0 j80 h81
    have j82 := join0 j81 h82
    have j83 := join0 j82 h83
    have j84 := join0 j83 h84
    have j85 := join0 j84 h85
    have j86 := join0 j85 h86
    have j87 := join0 j86 h87
    have j88 := join0 j87 h88
    have j89 := join0 j88 h89
    simpa only [show 0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+6+24*p+286+22*p+41+26*p+76+24*p+87+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0 = 96*p+496 by omega] using j89

def Reach (alt : Bool) (a b : Z0) : Prop := ∃ t, run0 (table alt) t a = some b
theorem refl (alt : Bool) (a : Z0) : Reach alt a a := ⟨0,rfl⟩
theorem reachJoin {alt : Bool} {a b c : Z0} (h : Reach alt a b) (g : Reach alt b c) :
    Reach alt a c := by
  obtain ⟨n,hn⟩ := h; obtain ⟨k,hk⟩ := g
  exact ⟨n+k,join0 hn hk⟩

theorem drain (alt : Bool) (p k : Nat) : Reach alt (G p k) (G 0 (k+p)) := by
  induction p generalizing k with
  | zero => simpa only [Nat.add_zero] using refl alt (G 0 k)
  | succ p ih =>
    have h : Reach alt (G (p+1) k) (G p (k+1)) := ⟨_,r5 alt p k⟩
    have j := reachJoin h (ih (k+1))
    simpa only [show k+1+p=k+(p+1) by omega] using j

theorem build (alt : Bool) (p k : Nat) :
    Reach alt (Q (p+1) (k+1)) (Q (p+1+2*k) 1) := by
  induction k generalizing p with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using refl alt (Q (p+1) 1)
  | succ k ih =>
    have h : Reach alt (Q (p+1) (k+2)) (Q (p+3) (k+1)) := ⟨_,r8 alt p k⟩
    have g := ih (p+2)
    have g' : Reach alt (Q (p+3) (k+1)) (Q (p+1+2*(k+1)) 1) := by
      simpa only [show p+2+1=p+3 by omega,show p+2+1+2*k=p+1+2*(k+1) by omega] using g
    exact reachJoin h g'

theorem grow (alt : Bool) (p : Nat) :
    ∃ t, 0<t ∧ run0 (table alt) t (S p) = some (S (2*p+5)) := by
  have h2 : Reach alt (T1 (p+1)) (T2 (p+1)) := ⟨_,r2 alt (p+1) 0⟩
  have h3 : Reach alt (T2 (p+1)) (T3 (p+1)) := ⟨_,r3 alt (p+1) 0⟩
  have h4 : Reach alt (T3 (p+1)) (G p 0) := ⟨_,r4 alt p 0⟩
  have h5 : Reach alt (G p 0) (G 0 p) := by simpa only [Nat.zero_add] using drain alt p 0
  have h6 : Reach alt (G 0 p) (H (p+1)) := ⟨_,r6 alt 0 p⟩
  have h7 : Reach alt (H (p+1)) (Q 1 (p+2)) := ⟨_,r7 alt 0 (p+1)⟩
  have h8 : Reach alt (Q 1 (p+2)) (Q (2*p+3) 1) := by
    simpa only [show 0+1=1 by rfl,show 0+1+2*(p+1)=2*p+3 by omega] using build alt 0 (p+1)
  have h9 : Reach alt (Q (2*p+3) 1) (S (2*p+5)) := by
    exact ⟨_,r9 alt (2*p+2) 0⟩
  obtain ⟨t,ht⟩ := reachJoin (reachJoin (reachJoin (reachJoin (reachJoin (reachJoin (reachJoin h2 h3) h4) h5) h6) h7) h8) h9
  exact ⟨48*p+98+t,by omega,join0 (r1 alt p 0) ht⟩

theorem seed (alt : Bool) : run0 (table alt) 2116 ⟨0,[],[]⟩ = some (S 4) := by
  cases alt <;> rfl

theorem table_eq (alt : Bool) : table alt = fromCodes #[8,16,11,4,17,13,11,18,2,22,if alt then 13 else 5,25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> cases alt <;> rfl

theorem never (alt : Bool) (m : Machine)
    (hm : compatible (fromCodes #[8,16,11,4,17,13,11,18,2,22,if alt then 13 else 5,25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  have arbitrary : ∀ k, ∃ t p, k ≤ t ∧ run0 (table alt) t ⟨0,[],[]⟩ = some (S p) := by
    intro k
    induction k with
    | zero => exact ⟨2116,4,by omega,seed alt⟩
    | succ k ih =>
      obtain ⟨t,p,ht,hr⟩ := ih
      obtain ⟨w,hw,hn⟩ := grow alt p
      exact ⟨t+w,2*p+5,by omega,join0 hr hn⟩
  intro n
  obtain ⟨t,p,ht,hr⟩ := arbitrary n
  have hz : (zrun (table alt) t start).map project = some (S p) :=
    (run_project (table alt) t start).trans hr
  cases h : zrun (table alt) t start with
  | none => simp [h] at hz
  | some z =>
    have hrun := zrun_sound (table alt) m hm t start z h
    rw [start_embed] at hrun
    rw [show t=n+(t-n) by omega,run_append] at hrun
    change (run m n BB6Coverage.blank).bind (run m (t-n)) = some (embed z) at hrun
    cases he : run m n BB6Coverage.blank with
    | none => rw [he] at hrun; contradiction
    | some c => rfl

#print axioms grow
#print axioms never
end BB6.Agent48E2B4BlockCycle
