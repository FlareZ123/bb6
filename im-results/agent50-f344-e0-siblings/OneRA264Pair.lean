import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneRA264Pair
open BB6Coverage BB6Coverage.Agent31Pump

def table0 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def table1 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def table (v : Bool) : PartialMachine := if v then table1 else table0

def home2 (n m : Nat) : Z0 :=
  ⟨2,[false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true],[]⟩
def home (n : Nat) : Z0 := home2 (3*n+2) (3*n)
def entry (v : Bool) : Nat := if v then 1956 else 1926
theorem first (v : Bool) : run0 (table v) (entry v) ⟨0,[],[]⟩ = some (home 0) := by
  cases v <;> decide

private theorem rep_add (P : List Bool) (n k : Nat) :
    rep P (n+k) = rep P n ++ rep P k := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem bridge0 (v : Bool) (L : List Bool) :
    run0 (table v) 2 ⟨2, [false,false]++L, []⟩ = some ⟨4, L, [true,true]⟩ := by cases v <;> rfl
theorem part0 (v : Bool) (n m : Nat) :
    run0 (table v) 2 ⟨2, [false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], []⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge0 v (rep [true,false,false,true,true] n++[true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop1 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, []++R⟩ = some ⟨4, []++L, []++[true,true,false,true,false]++R⟩ := by cases v <;> rfl
theorem part1 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true]⟩ = some ⟨4, [true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [] [true,false,false,true,true] [true,true,false,true,false] 13 (loop1 v) n ([true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true])

theorem bridge2 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 122 else 118) ⟨4, [true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++L, R⟩ = some ⟨5, [false,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false]++L, R⟩ := by cases v <;> rfl
theorem part2 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 122 else 118) ⟨4, [true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true]⟩ = some ⟨5, [false,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge2 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,true,false,true,false] n++[true,true])

theorem loop3 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨5, [false,false,false]++L, []++[true,true,false,true,false]++R⟩ = some ⟨5, [false,false,false]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part3 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨5, [false,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true]⟩ = some ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false,false,false] [] [true,true,false,true,false] [true,false,false,true,true] 27 (loop3 v) n ([true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true])

theorem bridge4 (v : Bool) (L : List Bool) :
    run0 (table v) 41 ⟨5, [false,false,false]++L, [true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part4 (v : Bool) (n m : Nat) :
    run0 (table v) 41 ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge4 v (rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop5 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, []++R⟩ = some ⟨4, []++L, []++[true,true,false,true,false]++R⟩ := by cases v <;> rfl
theorem part5 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [] [true,false,false,true,true] [true,true,false,true,false] 13 (loop5 v) n ([true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true])

theorem bridge6 (v : Bool) (L R : List Bool) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,true,true,false]++L, R⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,true,true,false]++L, R⟩ := by cases v <;> rfl
theorem part6 (v : Bool) (n m : Nat) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge6 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,true,false,true,false] n++[true,true,false,true,false,true,true])

theorem loop7 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨5, [false,false,false]++L, []++[true,true,false,true,false]++R⟩ = some ⟨5, [false,false,false]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part7 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨5, [false,false,false,true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false,false,false] [] [true,true,false,true,false] [true,false,false,true,true] 27 (loop7 v) n ([true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true])

theorem bridge8 (v : Bool) (L : List Bool) :
    run0 (table v) 81 ⟨5, [false,false,false]++L, [true,true,false,true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part8 (v : Bool) (n m : Nat) :
    run0 (table v) 81 ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge8 v (rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop9 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, [true,true,false,true,false,true,true,false]++R⟩ = some ⟨4, []++L, [true,true,false,true,false,true,true,false]++[true,false,true,true,false]++R⟩ := by cases v <;> rfl
theorem part9 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [true,true,false,true,false,true,true,false] [true,false,false,true,true] [true,false,true,true,false] 13 (loop9 v) n ([true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true])

theorem bridge10 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 226 else 220) ⟨4, [true,false,false,true,true,false,true,true,true,true,false]++L, [true,true,false,true,false,true,true,false]++R⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part10 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 226 else 220) ⟨4, [true,false,false,true,true,false,true,true,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true]⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge10 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,false,true,true,false] n++[true,false,true,true])

theorem loop11 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨0, [true]++L, []++[true,false,true,true,false]++R⟩ = some ⟨0, [true]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part11 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true]⟩ = some ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 0 [true] [] [true,false,true,true,false] [true,false,false,true,true] 27 (loop11 v) n ([true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true])

theorem bridge12 (v : Bool) (L : List Bool) :
    run0 (table v) 43 ⟨0, [true]++L, [true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part12 (v : Bool) (n m : Nat) :
    run0 (table v) 43 ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge12 v (rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop13 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, []++R⟩ = some ⟨4, []++L, []++[true,true,false,true,false]++R⟩ := by cases v <;> rfl
theorem part13 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [] [true,false,false,true,true] [true,true,false,true,false] 13 (loop13 v) n ([true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true])

theorem bridge14 (v : Bool) (L R : List Bool) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++L, R⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part14 (v : Bool) (n m : Nat) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge14 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,true,false,true,false] n++[true,true,false,true,false,true,true])

theorem loop15 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨5, [false,false,false]++L, []++[true,true,false,true,false]++R⟩ = some ⟨5, [false,false,false]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part15 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨5, [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false,false,false] [] [true,true,false,true,false] [true,false,false,true,true] 27 (loop15 v) n ([true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true])

theorem bridge16 (v : Bool) (L : List Bool) :
    run0 (table v) 81 ⟨5, [false,false,false]++L, [true,true,false,true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part16 (v : Bool) (n m : Nat) :
    run0 (table v) 81 ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge16 v (rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop17 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, [true,true,false]++R⟩ = some ⟨4, []++L, [true,true,false]++[true,false,true,true,false]++R⟩ := by cases v <;> rfl
theorem part17 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [true,true,false] [true,false,false,true,true] [true,false,true,true,false] 13 (loop17 v) n ([true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true,false,true,false,true,true])

theorem bridge18 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 107 else 103) ⟨4, [true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++L, [true,true,false]++R⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part18 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 107 else 103) ⟨4, [true,false,false,true,true,false,true,true,false,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true]⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge18 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true])

theorem loop19 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨0, [true]++L, []++[true,false,true,true,false]++R⟩ = some ⟨0, [true]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part19 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true]⟩ = some ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 0 [true] [] [true,false,true,true,false] [true,false,false,true,true] 27 (loop19 v) n ([true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true,false,true,false,true,true])

theorem bridge20 (v : Bool) (L : List Bool) :
    run0 (table v) 83 ⟨0, [true]++L, [true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part20 (v : Bool) (n m : Nat) :
    run0 (table v) 83 ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge20 v (rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop21 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, []++R⟩ = some ⟨4, []++L, []++[true,true,false,true,false]++R⟩ := by cases v <;> rfl
theorem part21 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [] [true,false,false,true,true] [true,true,false,true,false] 13 (loop21 v) n ([true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge22 (v : Bool) (L R : List Bool) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++L, R⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part22 (v : Bool) (n m : Nat) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge22 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true])

theorem loop23 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨5, [false,false,false]++L, []++[true,true,false,true,false]++R⟩ = some ⟨5, [false,false,false]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part23 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨5, [false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false,false,false] [] [true,true,false,true,false] [true,false,false,true,true] 27 (loop23 v) n ([true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge24 (v : Bool) (L : List Bool) :
    run0 (table v) 121 ⟨5, [false,false,false]++L, [true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part24 (v : Bool) (n m : Nat) :
    run0 (table v) 121 ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge24 v (rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop25 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, [true,true,false,true,false,true,true,false]++R⟩ = some ⟨4, []++L, [true,true,false,true,false,true,true,false]++[true,false,true,true,false]++R⟩ := by cases v <;> rfl
theorem part25 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [true,true,false,true,false,true,true,false] [true,false,false,true,true] [true,false,true,true,false] 13 (loop25 v) n ([true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true,false,true,false,true,true])

theorem bridge26 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 226 else 220) ⟨4, [true,false,false,true,true,false,true,true,true,true,false,false,true,true]++L, [true,true,false,true,false,true,true,false]++R⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part26 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 226 else 220) ⟨4, [true,false,false,true,true,false,true,true,true,true,false,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true]⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge26 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true])

theorem loop27 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨0, [true]++L, []++[true,false,true,true,false]++R⟩ = some ⟨0, [true]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part27 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true]⟩ = some ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 0 [true] [] [true,false,true,true,false] [true,false,false,true,true] 27 (loop27 v) n ([true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true,false,true,false,true,true])

theorem bridge28 (v : Bool) (L : List Bool) :
    run0 (table v) 83 ⟨0, [true]++L, [true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part28 (v : Bool) (n m : Nat) :
    run0 (table v) 83 ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge28 v (rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop29 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, []++R⟩ = some ⟨4, []++L, []++[true,true,false,true,false]++R⟩ := by cases v <;> rfl
theorem part29 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [] [true,false,false,true,true] [true,true,false,true,false] 13 (loop29 v) n ([true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge30 (v : Bool) (L R : List Bool) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++L, R⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part30 (v : Bool) (n m : Nat) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge30 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true])

theorem loop31 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨5, [false,false,false]++L, []++[true,true,false,true,false]++R⟩ = some ⟨5, [false,false,false]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part31 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨5, [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false,false,false] [] [true,true,false,true,false] [true,false,false,true,true] 27 (loop31 v) n ([true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge32 (v : Bool) (L : List Bool) :
    run0 (table v) 121 ⟨5, [false,false,false]++L, [true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part32 (v : Bool) (n m : Nat) :
    run0 (table v) 121 ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge32 v (rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop33 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, [true,true,false]++R⟩ = some ⟨4, []++L, [true,true,false]++[true,false,true,true,false]++R⟩ := by cases v <;> rfl
theorem part33 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [true,true,false] [true,false,false,true,true] [true,false,true,true,false] 13 (loop33 v) n ([true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge34 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 107 else 103) ⟨4, [true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++L, [true,true,false]++R⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part34 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 107 else 103) ⟨4, [true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge34 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem loop35 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨0, [true]++L, []++[true,false,true,true,false]++R⟩ = some ⟨0, [true]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part35 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 0 [true] [] [true,false,true,true,false] [true,false,false,true,true] 27 (loop35 v) n ([true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge36 (v : Bool) (L : List Bool) :
    run0 (table v) 123 ⟨0, [true]++L, [true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part36 (v : Bool) (n m : Nat) :
    run0 (table v) 123 ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge36 v (rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop37 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, []++R⟩ = some ⟨4, []++L, []++[true,true,false,true,false]++R⟩ := by cases v <;> rfl
theorem part37 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [] [true,false,false,true,true] [true,true,false,true,false] 13 (loop37 v) n ([true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge38 (v : Bool) (L R : List Bool) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++L, R⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part38 (v : Bool) (n m : Nat) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge38 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem loop39 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨5, [false,false,false]++L, []++[true,true,false,true,false]++R⟩ = some ⟨5, [false,false,false]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part39 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨5, [false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false,false,false] [] [true,true,false,true,false] [true,false,false,true,true] 27 (loop39 v) n ([true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge40 (v : Bool) (L : List Bool) :
    run0 (table v) 161 ⟨5, [false,false,false]++L, [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part40 (v : Bool) (n m : Nat) :
    run0 (table v) 161 ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge40 v (rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop41 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, [true,true,false,true,false,true,true,false]++R⟩ = some ⟨4, []++L, [true,true,false,true,false,true,true,false]++[true,false,true,true,false]++R⟩ := by cases v <;> rfl
theorem part41 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [true,true,false,true,false,true,true,false] [true,false,false,true,true] [true,false,true,true,false] 13 (loop41 v) n ([true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge42 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 226 else 220) ⟨4, [true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++L, [true,true,false,true,false,true,true,false]++R⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part42 (v : Bool) (n m : Nat) :
    run0 (table v) (if v then 226 else 220) ⟨4, [true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false]++rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge42 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem loop43 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨0, [true]++L, []++[true,false,true,true,false]++R⟩ = some ⟨0, [true]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part43 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨0, [true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,false,true,true,false] n++[true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 0 [true] [] [true,false,true,true,false] [true,false,false,true,true] 27 (loop43 v) n ([true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge44 (v : Bool) (L : List Bool) :
    run0 (table v) 123 ⟨0, [true]++L, [true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, L, [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by cases v <;> rfl
theorem part44 (v : Bool) (n m : Nat) :
    run0 (table v) 123 ⟨0, [true]++rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge44 v (rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

theorem loop45 (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨4, []++[true,false,false,true,true]++L, []++R⟩ = some ⟨4, []++L, []++[true,true,false,true,false]++R⟩ := by cases v <;> rfl
theorem part45 (v : Bool) (n m : Nat) :
    run0 (table v) (13*n) ⟨4, rep [true,false,false,true,true] n++[true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨4, [true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [] [true,false,false,true,true] [true,true,false,true,false] 13 (loop45 v) n ([true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge46 (v : Bool) (L R : List Bool) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++L, R⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++L, R⟩ := by cases v <;> rfl
theorem part46 (v : Bool) (n m : Nat) :
    run0 (table v) 38 ⟨4, [true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge46 v (rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) (rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem loop47 (v : Bool) (L R : List Bool) :
    run0 (table v) 27 ⟨5, [false,false,false]++L, []++[true,true,false,true,false]++R⟩ = some ⟨5, [false,false,false]++[true,false,false,true,true]++L, []++R⟩ := by cases v <;> rfl
theorem part47 (v : Bool) (n m : Nat) :
    run0 (table v) (27*n) ⟨5, [false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], rep [true,true,false,true,false] n++[true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 5 [false,false,false] [] [true,true,false,true,false] [true,false,false,true,true] 27 (loop47 v) n ([true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true]) ([true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true])

theorem bridge48 (v : Bool) (L : List Bool) :
    run0 (table v) 107 ⟨5, [false,false,false]++L, [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨2, [false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true]++L, []⟩ := by cases v <;> rfl
theorem part48 (v : Bool) (n m : Nat) :
    run0 (table v) 107 ⟨5, [false,false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], [true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true]⟩ = some ⟨2, [false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], []⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge48 v (rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true])

def cost (v : Bool) (n m : Nat) : Nat := 2 + 13*n + (if v then 122 else 118) + 27*n + 41 + 13*n + 38 + 27*n + 81 + 13*n + (if v then 226 else 220) + 27*n + 43 + 13*n + 38 + 27*n + 81 + 13*n + (if v then 107 else 103) + 27*n + 83 + 13*n + 38 + 27*n + 121 + 13*n + (if v then 226 else 220) + 27*n + 83 + 13*n + 38 + 27*n + 121 + 13*n + (if v then 107 else 103) + 27*n + 123 + 13*n + 38 + 27*n + 161 + 13*n + (if v then 226 else 220) + 27*n + 123 + 13*n + 38 + 27*n + 107
theorem round (v : Bool) (n m : Nat) :
    run0 (table v) (cost v n m) ⟨2, [false,false]++rep [true,false,false,true,true] n++[true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], []⟩ = some ⟨2, [false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], []⟩ := by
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
  have h25 := join0 h24 (part25 v n m)
  have h26 := join0 h25 (part26 v n m)
  have h27 := join0 h26 (part27 v n m)
  have h28 := join0 h27 (part28 v n m)
  have h29 := join0 h28 (part29 v n m)
  have h30 := join0 h29 (part30 v n m)
  have h31 := join0 h30 (part31 v n m)
  have h32 := join0 h31 (part32 v n m)
  have h33 := join0 h32 (part33 v n m)
  have h34 := join0 h33 (part34 v n m)
  have h35 := join0 h34 (part35 v n m)
  have h36 := join0 h35 (part36 v n m)
  have h37 := join0 h36 (part37 v n m)
  have h38 := join0 h37 (part38 v n m)
  have h39 := join0 h38 (part39 v n m)
  have h40 := join0 h39 (part40 v n m)
  have h41 := join0 h40 (part41 v n m)
  have h42 := join0 h41 (part42 v n m)
  have h43 := join0 h42 (part43 v n m)
  have h44 := join0 h43 (part44 v n m)
  have h45 := join0 h44 (part45 v n m)
  have h46 := join0 h45 (part46 v n m)
  have h47 := join0 h46 (part47 v n m)
  have h48 := join0 h47 (part48 v n m)
  exact h48

theorem end_shape (n m : Nat) :
    (⟨2, [false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true]++rep [true,false,false,true,true] n++[true,false,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true]++rep [false,true,true] m++[false,true,true,false,true,true,false,true,true,true], []⟩ : Z0) = home2 (n+3) (m+3) := by
  unfold home2
  congr 1
  calc
    _ = [false,false] ++ (rep [true,false,false,true,true] 4 ++ rep [true,false,false,true,true] n) ++ [true,false,false,true,true,false,true,true,false,true,true,false] ++ (rep [false,true,true] 3 ++ rep [false,true,true] m) ++ [false,true,true,false,true,true,false,true,true,true] := by
      simp only [List.append_assoc]
      rfl
    _ = [false,false] ++ rep [true,false,false,true,true] (n+4) ++ [true,false,false,true,true,false,true,true,false,true,true,false] ++ rep [false,true,true] (m+3) ++ [false,true,true,false,true,true,false,true,true,true] := by
      rw [← rep_add,← rep_add,Nat.add_comm 4 n,Nat.add_comm 3 m]
    _ = _ := by
      rw [show n+4=(n+3)+1 by omega,rep_add [true,false,false,true,true] (n+3) 1]
      simp only [List.append_assoc]
      rfl

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (cost v (3*n+2) (3*n)) (home n) = some (home (n+1)) := by
  unfold home
  rw [show 3*(n+1)+2=3*n+2+3 by omega, show 3*(n+1)=3*n+3 by omega, ← end_shape]
  exact round v (3*n+2) (3*n)

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) home (entry v) (fun n => cost v (3*n+2) (3*n)) (first v) (by intro n; cases v <;> simp [cost]) (growth v) m hm
theorem never26414 (m : Machine) (hm : compatible (table false) m) : NeverHalts m := never false m hm
theorem never26415 (m : Machine) (hm : compatible (table true) m) : NeverHalts m := never true m hm
#print axioms first
#print axioms growth
#print axioms never
#print axioms never26414
#print axioms never26415
end BB6.Agent50OneRA264Pair
