import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneRA257Pair
open BB6Coverage BB6Coverage.Agent31Pump

def table0 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def table1 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,3⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def table (v : Bool) : PartialMachine := if v then table1 else table0

def home2 (n m : Nat) : Z0 :=
  ⟨4,[],[true,true,false,true,false]++rep [true,true,true,false] (n+1)++[true,false]++rep [true,true,true,false] (m+3)⟩
def home (n : Nat) : Z0 := home2 n (2*n)
def entry (v : Bool) : Nat := (if v then 496 else 540)
theorem first (v : Bool) : run0 (table v) (entry v) ⟨0,[],[]⟩ = some (home 0) := by
  cases v <;> decide

private theorem rotateWord (A B : List Bool) (n : Nat) :
    A ++ rep (B++A) n = rep (A++B) n ++ A := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [← List.append_assoc A B (A ++ rep (B ++ A) n)]
    rw [ih]
    simp only [List.append_assoc]

private theorem rep_add (P : List Bool) (n k : Nat) :
    rep P (n+k) = rep P n ++ rep P k := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem bridge0 (v : Bool) (R : List Bool) :
    run0 (table v) 3 ⟨4, [], [true,true,false]++R⟩ = some ⟨5, [false,false,false,true], R⟩ := by cases v <;> rfl
theorem part0 (v : Bool) (n m : Nat) :
    run0 (table v) 3 ⟨4, [], [true,true,false]++rep [true,false,true,true] n++[true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, [false,false,false,true], rep [true,false,true,true] n++[true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge0 v (rep [true,false,true,true] n++[true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem loop1 (v : Bool) (L R : List Bool) :
    run0 (table v) 12 ⟨5, [false]++L, []++[true,false,true,true]++R⟩ = some ⟨5, [false]++[false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part1 (v : Bool) (n m : Nat) :
    run0 (table v) (12*n) ⟨5, [false,false,false,true], rep [true,false,true,true] n++[true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, [false]++rep [false,false,true,true] n++[false,false,true], [true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false] [] [true,false,true,true] [false,false,true,true] 12 (loop1 v) n ([false,false,true]) ([true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge2 (v : Bool) (L R : List Bool) :
    run0 (table v) 14 ⟨5, [false]++L, [true,false,true,true,true,false]++R⟩ = some ⟨5, [false,false,true,false,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part2 (v : Bool) (n m : Nat) :
    run0 (table v) 14 ⟨5, [false]++rep [false,false,true,true] n++[false,false,true], [true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, [false,false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true], rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge2 v (rep [false,false,true,true] n++[false,false,true]) (rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem loop3 (v : Bool) (L R : List Bool) :
    run0 (table v) 12 ⟨5, [false]++L, []++[true,false,true,true]++R⟩ = some ⟨5, [false]++[false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part3 (v : Bool) (n m : Nat) :
    run0 (table v) (12*m) ⟨5, [false,false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true], rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, [false]++rep [false,false,true,true] m++[false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true], [true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false] [] [true,false,true,true] [false,false,true,true] 12 (loop3 v) m ([false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true]) ([true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge4 (v : Bool) (L : List Bool) :
    run0 (table v) (if v then 101 else 109) ⟨5, [false]++L, [true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨1, L, [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by cases v <;> rfl
theorem part4 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 101 else 109) ⟨5, [false]++rep [false,false,true,true] m++[false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true], [true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨1, rep [false,false,true,true] m++[false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge4 v (rep [false,false,true,true] m++[false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true])

theorem loop5 (v : Bool) (L R : List Bool) :
    run0 (table v) 8 ⟨1, []++[false,false,true,true]++L, []++R⟩ = some ⟨1, []++L, []++[false,true,true,true]++R⟩ := by cases v <;> rfl
theorem part5 (v : Bool) (n m : Nat) :
    run0 (table v) (8*m) ⟨1, rep [false,false,true,true] m++[false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨1, [false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true], rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 1 [] [] [false,false,true,true] [false,true,true,true] 8 (loop5 v) m ([false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true]) ([false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge6 (v : Bool) (L R : List Bool) :
    run0 (table v) 6 ⟨1, [false,true,false,false,true,true]++L, R⟩ = some ⟨2, [true,false,true,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part6 (v : Bool) (n m : Nat) :
    run0 (table v) 6 ⟨1, [false,true,false,false,true,true]++rep [false,false,true,true] n++[false,false,true], rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨2, [true,false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true], rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge6 v (rep [false,false,true,true] n++[false,false,true]) (rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem loop7 (v : Bool) (L R : List Bool) :
    run0 (table v) 12 ⟨2, [true]++L, []++[false,true,true,true]++R⟩ = some ⟨2, [true]++[true,false,false,true]++L, []++R⟩ := by cases v <;> rfl
theorem part7 (v : Bool) (n m : Nat) :
    run0 (table v) (12*m) ⟨2, [true,false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true], rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨2, [true]++rep [true,false,false,true] m++[false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 2 [true] [] [false,true,true,true] [true,false,false,true] 12 (loop7 v) m ([false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true]) ([false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge8 (v : Bool) (L : List Bool) :
    run0 (table v) (if v then 119 else 127) ⟨2, [true]++L, [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, L, [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by cases v <;> rfl
theorem part8 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 119 else 127) ⟨2, [true]++rep [true,false,false,true] m++[false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, rep [true,false,false,true] m++[false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true], [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge8 v (rep [true,false,false,true] m++[false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true])

theorem loop9 (v : Bool) (L R : List Bool) :
    run0 (table v) 8 ⟨5, []++[true,false,false,true]++L, [true,true]++R⟩ = some ⟨5, []++L, [true,true]++[true,false,true,true]++R⟩ := by cases v <;> rfl
theorem part9 (v : Bool) (n m : Nat) :
    run0 (table v) (8*m) ⟨5, rep [true,false,false,true] m++[false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true], [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, [false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true], [true,true]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 5 [] [true,true] [true,false,false,true] [true,false,true,true] 8 (loop9 v) m ([false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true]) ([true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge10 (v : Bool) (L R : List Bool) :
    run0 (table v) 17 ⟨5, [false,true,false,true,true]++L, [true,true]++R⟩ = some ⟨1, L, [false,true,true,true,false,true,false]++R⟩ := by cases v <;> rfl
theorem part10 (v : Bool) (n m : Nat) :
    run0 (table v) 17 ⟨5, [false,true,false,true,true]++rep [false,false,true,true] n++[false,false,true], [true,true]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨1, rep [false,false,true,true] n++[false,false,true], [false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge10 v (rep [false,false,true,true] n++[false,false,true]) (rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem loop11 (v : Bool) (L R : List Bool) :
    run0 (table v) 8 ⟨1, []++[false,false,true,true]++L, []++R⟩ = some ⟨1, []++L, []++[false,true,true,true]++R⟩ := by cases v <;> rfl
theorem part11 (v : Bool) (n m : Nat) :
    run0 (table v) (8*n) ⟨1, rep [false,false,true,true] n++[false,false,true], [false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨1, [false,false,true], rep [false,true,true,true] n++[false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 1 [] [] [false,false,true,true] [false,true,true,true] 8 (loop11 v) n ([false,false,true]) ([false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge12 (v : Bool) (R : List Bool) :
    run0 (table v) 18 ⟨1, [false,false,true], R⟩ = some ⟨2, [true,true,false,false,true], R⟩ := by cases v <;> rfl
theorem part12 (v : Bool) (n m : Nat) :
    run0 (table v) 18 ⟨1, [false,false,true], rep [false,true,true,true] n++[false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨2, [true,true,false,false,true], rep [false,true,true,true] n++[false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge12 v (rep [false,true,true,true] n++[false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem loop13 (v : Bool) (L R : List Bool) :
    run0 (table v) 12 ⟨2, [true]++L, []++[false,true,true,true]++R⟩ = some ⟨2, [true]++[true,false,false,true]++L, []++R⟩ := by cases v <;> rfl
theorem part13 (v : Bool) (n m : Nat) :
    run0 (table v) (12*n) ⟨2, [true,true,false,false,true], rep [false,true,true,true] n++[false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨2, [true]++rep [true,false,false,true] n++[true,false,false,true], [false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 2 [true] [] [false,true,true,true] [true,false,false,true] 12 (loop13 v) n ([true,false,false,true]) ([false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge14 (v : Bool) (L R : List Bool) :
    run0 (table v) 15 ⟨2, [true]++L, [false,true,true,true,false,true,false]++R⟩ = some ⟨5, [false,false,true,false,true,false,false,true]++L, R⟩ := by cases v <;> rfl
theorem part14 (v : Bool) (n m : Nat) :
    run0 (table v) 15 ⟨2, [true]++rep [true,false,false,true] n++[true,false,false,true], [false,true,true,true,false,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, [false,false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge14 v (rep [true,false,false,true] n++[true,false,false,true]) (rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem loop15 (v : Bool) (L R : List Bool) :
    run0 (table v) 12 ⟨5, [false]++L, []++[true,false,true,true]++R⟩ = some ⟨5, [false]++[false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part15 (v : Bool) (n m : Nat) :
    run0 (table v) (12*m) ⟨5, [false,false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, [false]++rep [false,false,true,true] m++[false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false] [] [true,false,true,true] [false,false,true,true] 12 (loop15 v) m ([false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true]) ([true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge16 (v : Bool) (L : List Bool) :
    run0 (table v) (if v then 121 else 129) ⟨5, [false]++L, [true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨1, L, [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by cases v <;> rfl
theorem part16 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 121 else 129) ⟨5, [false]++rep [false,false,true,true] m++[false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨1, rep [false,false,true,true] m++[false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge16 v (rep [false,false,true,true] m++[false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true])

theorem loop17 (v : Bool) (L R : List Bool) :
    run0 (table v) 8 ⟨1, []++[false,false,true,true]++L, []++R⟩ = some ⟨1, []++L, []++[false,true,true,true]++R⟩ := by cases v <;> rfl
theorem part17 (v : Bool) (n m : Nat) :
    run0 (table v) (8*m) ⟨1, rep [false,false,true,true] m++[false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨1, [false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 1 [] [] [false,false,true,true] [false,true,true,true] 8 (loop17 v) m ([false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true]) ([false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge18 (v : Bool) (L R : List Bool) :
    run0 (table v) 6 ⟨1, [false,true,false,true,false,false,true]++L, R⟩ = some ⟨2, [true,false,true,true,false,false,true]++L, R⟩ := by cases v <;> rfl
theorem part18 (v : Bool) (n m : Nat) :
    run0 (table v) 6 ⟨1, [false,true,false,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨2, [true,false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge18 v (rep [true,false,false,true] n++[true,false,false,true]) (rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem loop19 (v : Bool) (L R : List Bool) :
    run0 (table v) 12 ⟨2, [true]++L, []++[false,true,true,true]++R⟩ = some ⟨2, [true]++[true,false,false,true]++L, []++R⟩ := by cases v <;> rfl
theorem part19 (v : Bool) (n m : Nat) :
    run0 (table v) (12*m) ⟨2, [true,false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], rep [false,true,true,true] m++[false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨2, [true]++rep [true,false,false,true] m++[false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 2 [true] [] [false,true,true,true] [true,false,false,true] 12 (loop19 v) m ([false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true]) ([false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge20 (v : Bool) (L : List Bool) :
    run0 (table v) (if v then 139 else 147) ⟨2, [true]++L, [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, L, [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by cases v <;> rfl
theorem part20 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 139 else 147) ⟨2, [true]++rep [true,false,false,true] m++[false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, rep [true,false,false,true] m++[false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge20 v (rep [true,false,false,true] m++[false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true])

theorem loop21 (v : Bool) (L R : List Bool) :
    run0 (table v) 8 ⟨5, []++[true,false,false,true]++L, [true,true]++R⟩ = some ⟨5, []++L, [true,true]++[true,false,true,true]++R⟩ := by cases v <;> rfl
theorem part21 (v : Bool) (n m : Nat) :
    run0 (table v) (8*m) ⟨5, rep [true,false,false,true] m++[false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, [false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [true,true]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 5 [] [true,true] [true,false,false,true] [true,false,true,true] 8 (loop21 v) m ([false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true]) ([true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge22 (v : Bool) (L R : List Bool) :
    run0 (table v) 16 ⟨5, [false,true,true,false,false,true]++L, [true,true]++R⟩ = some ⟨5, L, [true,true,true,false,true,true,true,false]++R⟩ := by cases v <;> rfl
theorem part22 (v : Bool) (n m : Nat) :
    run0 (table v) 16 ⟨5, [false,true,true,false,false,true]++rep [true,false,false,true] n++[true,false,false,true], [true,true]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, rep [true,false,false,true] n++[true,false,false,true], [true,true,true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge22 v (rep [true,false,false,true] n++[true,false,false,true]) (rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem loop23 (v : Bool) (L R : List Bool) :
    run0 (table v) 8 ⟨5, []++[true,false,false,true]++L, []++R⟩ = some ⟨5, []++L, []++[true,true,true,false]++R⟩ := by cases v <;> rfl
theorem part23 (v : Bool) (n m : Nat) :
    run0 (table v) (8*n) ⟨5, rep [true,false,false,true] n++[true,false,false,true], [true,true,true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨5, [true,false,false,true], rep [true,true,true,false] n++[true,true,true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 5 [] [] [true,false,false,true] [true,true,true,false] 8 (loop23 v) n ([true,false,false,true]) ([true,true,true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

theorem bridge24 (v : Bool) (R : List Bool) :
    run0 (table v) 15 ⟨5, [true,false,false,true], R⟩ = some ⟨4, [], [true,true,false,true,false]++R⟩ := by cases v <;> rfl
theorem part24 (v : Bool) (n m : Nat) :
    run0 (table v) 15 ⟨5, [true,false,false,true], rep [true,true,true,false] n++[true,true,true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨4, [], [true,true,false,true,false]++rep [true,true,true,false] n++[true,true,true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge24 v (rep [true,true,true,false] n++[true,true,true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false])

def cost (v : Bool) (n m : Nat) : Nat := 3 + 12*n + 14 + 12*m + (if v then 101 else 109) + 8*m + 6 + 12*m + (if v then 119 else 127) + 8*m + 17 + 8*n + 18 + 12*n + 15 + 12*m + (if v then 121 else 129) + 8*m + 6 + 12*m + (if v then 139 else 147) + 8*m + 16 + 8*n + 15
theorem round (v : Bool) (n m : Nat) :
    run0 (table v) (cost v n m) ⟨4, [], [true,true,false]++rep [true,false,true,true] n++[true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ = some ⟨4, [], [true,true,false,true,false]++rep [true,true,true,false] n++[true,true,true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ := by
  have h0 := part0 v n m
  have h1 := join0 h0 (part1 v n m)
  have h2 := join0 h1 (part2 v n m)
  have h3 := join0 h2 (part3 v n m)
  have h4 := join0 h3 (part4 v n m)
  have h5 := join0 h4 (part5 v n m)
  have h6 := join0 h5 (part6 v n m)
  have h7 := join0 h6 (part7 v n m)
  have h8 := join0 h7 (part8 v n m)
  have h9 := join0 h8 (part9 v n m)
  have h10 := join0 h9 (part10 v n m)
  have h11 := join0 h10 (part11 v n m)
  have h12 := join0 h11 (part12 v n m)
  have h13 := join0 h12 (part13 v n m)
  have h14 := join0 h13 (part14 v n m)
  have h15 := join0 h14 (part15 v n m)
  have h16 := join0 h15 (part16 v n m)
  have h17 := join0 h16 (part17 v n m)
  have h18 := join0 h17 (part18 v n m)
  have h19 := join0 h18 (part19 v n m)
  have h20 := join0 h19 (part20 v n m)
  have h21 := join0 h20 (part21 v n m)
  have h22 := join0 h21 (part22 v n m)
  have h23 := join0 h22 (part23 v n m)
  have h24 := join0 h23 (part24 v n m)
  exact h24

theorem start_shape (n m : Nat) : home2 n m = (⟨4, [], [true,true,false]++rep [true,false,true,true] n++[true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ : Z0) := by
  unfold home2
  congr 1
  rw [rep_add [true,true,true,false] n 1, rep_add [true,true,true,false] m 3]
  have hn := rotateWord [true,false] [true,true] n
  have hm := rotateWord [true,false] [true,true] m
  change [true,false] ++ rep [true,true,true,false] n = rep [true,false,true,true] n ++ [true,false] at hn
  change [true,false] ++ rep [true,true,true,false] m = rep [true,false,true,true] m ++ [true,false] at hm
  calc
    _ = [true,true,false] ++ ([true,false] ++ rep [true,true,true,false] n) ++ rep [true,true,true,false] 1 ++
        ([true,false] ++ rep [true,true,true,false] m) ++ rep [true,true,true,false] 3 := by
      simp only [rep,List.append_assoc,List.nil_append,List.cons_append]
    _ = _ := by rw [hn,hm]; simp only [rep,List.append_assoc,List.nil_append,List.cons_append]

theorem end_shape (n m : Nat) : (⟨4, [], [true,true,false,true,false]++rep [true,true,true,false] n++[true,true,true,false,true,true,true,false]++rep [true,false,true,true] m++[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false]⟩ : Z0) = home2 (n+1) (m+2) := by
  unfold home2
  congr 1
  change _ = [true,true,false,true,false] ++ rep [true,true,true,false] (n+2) ++ [true,false] ++ rep [true,true,true,false] (m+5)
  rw [rep_add [true,true,true,false] n 2,rep_add [true,true,true,false] m 5]
  have hm := rotateWord [true,false] [true,true] m
  change [true,false] ++ rep [true,true,true,false] m = rep [true,false,true,true] m ++ [true,false] at hm
  calc
    _ = [true,true,false,true,false] ++ rep [true,true,true,false] n ++ rep [true,true,true,false] 2 ++
        (rep [true,false,true,true] m ++ [true,false]) ++ rep [true,true,true,false] 5 := by
      simp only [rep,List.append_assoc,List.nil_append,List.cons_append]
    _ = _ := by rw [← hm]; simp only [rep,List.append_assoc,List.nil_append,List.cons_append]

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (cost v n (2*n)) (home n) = some (home (n+1)) := by
  unfold home
  rw [show 2*(n+1)=2*n+2 by omega, start_shape n (2*n), ← end_shape n (2*n)]
  exact round v n (2*n)

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) home (entry v) (fun n => cost v n (2*n)) (first v)
    (by intro n; cases v <;> simp [cost]) (growth v) m hm
theorem never25711 (m : Machine) (hm : compatible (table false) m) : NeverHalts m := never false m hm
theorem never25991 (m : Machine) (hm : compatible (table true) m) : NeverHalts m := never true m hm
#print axioms first
#print axioms growth
#print axioms never
#print axioms never25711
#print axioms never25991
end BB6.Agent50OneRA257Pair
