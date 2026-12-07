import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneRASweepPair
open BB6Coverage BB6Coverage.Agent31Pump

/-- Two exact frozen leaves, with the same four-sweep invariant. -/
def table0 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | _,_ => none

def table1 : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,false,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨false,true,4⟩)
  | _,_ => none

def table (v : Bool) : PartialMachine := if v then table1 else table0

def home (n : Nat) : Z0 := ⟨4, [], [true,true,true,true,true,true,false,true,true,true]++rep [true,true,true,true,true,false,true] n++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩

def entry (v : Bool) : Nat := (if v then 673 else 523)
theorem first (v : Bool) : run0 (table v) (entry v) ⟨0,[],[]⟩ = some (home 0) := by
  cases v <;> decide

theorem bridge0 (v : Bool) (X : List Bool) :
    run0 (table v) (if v then 34 else 22) ⟨4, [], [true,true,true,true,true,true,false,true,true,true]++X⟩ = some ⟨0, [true,true,false,true,false,true,false,true,true,false,true], []++X⟩ := by
  cases v <;> rfl
theorem part0 (v : Bool) (n : Nat) :
    run0 (table v) (if v then 34 else 22) ⟨4, [], [true,true,true,true,true,true,false,true,true,true]++rep [true,true,true,true,true,false,true] n++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨0, [true,true,false,true,false,true,false,true,true,false,true], []++rep [true,true,true,true,true,false,true] n++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc] using bridge0 v (rep [true,true,true,true,true,false,true] n++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem loop1 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 29 else 19) ⟨0, [true]++L, []++[true,true,true,true,true,false,true]++R⟩ =
      some ⟨0, [true]++[true,false,true,false,true,true,false]++L, []++R⟩ := by
  cases v <;> rfl
theorem part1 (v : Bool) (n : Nat) :
    run0 (table v) ((if v then 29 else 19)*n) ⟨0, [true,true,false,true,false,true,false,true,true,false,true], []++rep [true,true,true,true,true,false,true] n++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨0, [true]++rep [true,false,true,false,true,true,false] n++[true,false,true,false,true,false,true,true,false,true], [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 0 [true] [] [true,true,true,true,true,false,true] [true,false,true,false,true,true,false] (if v then 29 else 19) (loop1 v) n [true,false,true,false,true,false,true,true,false,true] [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]

theorem bridge2 (v : Bool) (X : List Bool) :
    run0 (table v) (if v then 131 else 99) ⟨0, [true]++X, [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨3, []++X, [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  cases v <;> rfl
theorem part2 (v : Bool) (n : Nat) :
    run0 (table v) (if v then 131 else 99) ⟨0, [true]++rep [true,false,true,false,true,true,false] n++[true,false,true,false,true,false,true,true,false,true], [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨3, []++rep [true,false,true,false,true,true,false] n++[true,false,true,false,true,false,true,true,false,true], [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc] using bridge2 v (rep [true,false,true,false,true,true,false] n++[true,false,true,false,true,false,true,true,false,true])

theorem loop3 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 11 else 11) ⟨3, []++[true,false,true,false,true,true,false]++L, []++R⟩ =
      some ⟨3, []++L, []++[true,false,true,true,true,true,true]++R⟩ := by
  cases v <;> rfl
theorem part3 (v : Bool) (n : Nat) :
    run0 (table v) ((if v then 11 else 11)*n) ⟨3, []++rep [true,false,true,false,true,true,false] n++[true,false,true,false,true,false,true,true,false,true], [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨3, [true,false,true,false,true,false,true,true,false,true], []++rep [true,false,true,true,true,true,true] n++[true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 3 [] [] [true,false,true,false,true,true,false] [true,false,true,true,true,true,true] (if v then 11 else 11) (loop3 v) n [true,false,true,false,true,false,true,true,false,true] [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]

theorem bridge4 (v : Bool) (X : List Bool) :
    run0 (table v) (if v then 18 else 14) ⟨3, [true,false,true,false,true,false,true,true,false,true], []++X⟩ = some ⟨0, [true,true,false,true,false,true,true,true,false,true], []++X⟩ := by
  cases v <;> rfl
theorem part4 (v : Bool) (n : Nat) :
    run0 (table v) (if v then 18 else 14) ⟨3, [true,false,true,false,true,false,true,true,false,true], []++rep [true,false,true,true,true,true,true] n++[true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨0, [true,true,false,true,false,true,true,true,false,true], []++rep [true,false,true,true,true,true,true] n++[true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc] using bridge4 v (rep [true,false,true,true,true,true,true] n++[true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem loop5 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 29 else 19) ⟨0, [true,true,false]++L, []++[true,false,true,true,true,true,true]++R⟩ =
      some ⟨0, [true,true,false]++[true,false,true,false,true,false,true]++L, []++R⟩ := by
  cases v <;> rfl
theorem part5 (v : Bool) (n : Nat) :
    run0 (table v) ((if v then 29 else 19)*n) ⟨0, [true,true,false,true,false,true,true,true,false,true], []++rep [true,false,true,true,true,true,true] n++[true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨0, [true,true,false]++rep [true,false,true,false,true,false,true] n++[true,false,true,true,true,false,true], [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR (table v) 0 [true,true,false] [] [true,false,true,true,true,true,true] [true,false,true,false,true,false,true] (if v then 29 else 19) (loop5 v) n [true,false,true,true,true,false,true] [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]

theorem bridge6 (v : Bool) (X : List Bool) :
    run0 (table v) (if v then 161 else 123) ⟨0, [true,true,false]++X, [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, []++X, [true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  cases v <;> rfl
theorem part6 (v : Bool) (n : Nat) :
    run0 (table v) (if v then 161 else 123) ⟨0, [true,true,false]++rep [true,false,true,false,true,false,true] n++[true,false,true,true,true,false,true], [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, []++rep [true,false,true,false,true,false,true] n++[true,false,true,true,true,false,true], [true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc] using bridge6 v (rep [true,false,true,false,true,false,true] n++[true,false,true,true,true,false,true])

theorem loop7 (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 11 else 11) ⟨4, []++[true,false,true,false,true,false,true]++L, []++R⟩ =
      some ⟨4, []++L, []++[true,true,true,true,true,true,false]++R⟩ := by
  cases v <;> rfl
theorem part7 (v : Bool) (n : Nat) :
    run0 (table v) ((if v then 11 else 11)*n) ⟨4, []++rep [true,false,true,false,true,false,true] n++[true,false,true,true,true,false,true], [true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [true,false,true,true,true,false,true], []++rep [true,true,true,true,true,true,false] n++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL (table v) 4 [] [] [true,false,true,false,true,false,true] [true,true,true,true,true,true,false] (if v then 11 else 11) (loop7 v) n [true,false,true,true,true,false,true] [true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]

theorem bridge8 (v : Bool) (X : List Bool) :
    run0 (table v) (if v then 23 else 21) ⟨4, [true,false,true,true,true,false,true], []++X⟩ = some ⟨4, [], [true,true,true,true,true,true,false,true,true]++X⟩ := by
  cases v <;> rfl
theorem part8 (v : Bool) (n : Nat) :
    run0 (table v) (if v then 23 else 21) ⟨4, [true,false,true,true,true,false,true], []++rep [true,true,true,true,true,true,false] n++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [], [true,true,true,true,true,true,false,true,true]++rep [true,true,true,true,true,true,false] n++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc] using bridge8 v (rep [true,true,true,true,true,true,false] n++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

def cost (v : Bool) (n : Nat) : Nat := (if v then 34 else 22) + (if v then 29 else 19)*n + (if v then 131 else 99) + (if v then 11 else 11)*n + (if v then 18 else 14) + (if v then 29 else 19)*n + (if v then 161 else 123) + (if v then 11 else 11)*n + (if v then 23 else 21)
theorem round (v : Bool) (n : Nat) :
    run0 (table v) (cost v n) (home n) = some ⟨4, [], [true,true,true,true,true,true,false,true,true]++rep [true,true,true,true,true,true,false] n++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  have h0 := part0 v n
  have h1 := join0 h0 (part1 v n)
  have h2 := join0 h1 (part2 v n)
  have h3 := join0 h2 (part3 v n)
  have h4 := join0 h3 (part4 v n)
  have h5 := join0 h4 (part5 v n)
  have h6 := join0 h5 (part6 v n)
  have h7 := join0 h6 (part7 v n)
  have h8 := join0 h7 (part8 v n)
  exact h8

theorem end_shape (n : Nat) :
    (⟨4, [], [true,true,true,true,true,true,false,true,true]++rep [true,true,true,true,true,true,false] n++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ : Z0) = home (n+1) := by
  unfold home
  congr 1
  change [true,true,true,true,true,true,false,true,true] ++ rep [true,true,true,true,true,true,false] n ++ ([true,true,true,true,true,true,false] ++ ([true] ++ [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])) =
    ([true,true,true,true,true,true,false,true,true] ++ [true]) ++ rep ([true,true,true,true,true,false] ++ [true]) (n+1) ++ [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]
  have h := rotate true [true,true,true,true,true,false] (n+1)
  change [true] ++ rep ([true,true,true,true,true,false] ++ [true]) (n+1) =
    rep [true,true,true,true,true,true,false] (n+1) ++ [true] at h
  calc
    _ = [true,true,true,true,true,true,false,true,true] ++ (rep [true,true,true,true,true,true,false] n ++ [true,true,true,true,true,true,false]) ++ ([true] ++ [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]) := by simp only [List.append_assoc]
    _ = [true,true,true,true,true,true,false,true,true] ++ rep [true,true,true,true,true,true,false] (n+1) ++ ([true] ++ [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]) := by rw [rep_snoc]; rfl
    _ = [true,true,true,true,true,true,false,true,true] ++ ([true] ++ rep ([true,true,true,true,true,false] ++ [true]) (n+1)) ++ [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true] := by
      rw [h]; simp only [List.append_assoc]
    _ = _ := by simp only [List.append_assoc]

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (cost v n) (home n) = some (home (n+1)) := by
  rw [← end_shape]
  exact round v n

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) home (entry v) (cost v) (first v)
    (by intro n; cases v <;> simp [cost] <;> omega) (growth v) m hm
theorem never3450 (m : Machine) (hm : compatible (table false) m) : NeverHalts m :=
  never false m hm
theorem never23425 (m : Machine) (hm : compatible (table true) m) : NeverHalts m :=
  never true m hm
#print axioms first
#print axioms growth
#print axioms never
#print axioms never3450
#print axioms never23425
end BB6.Agent50OneRASweepPair
