import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneRA23450
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,false,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨false,true,4⟩)
  | _,_ => none

def home (n : Nat) : Z0 :=
  ⟨4,[],[false,true,false]++rep [true,true,true,false] (n+2)++rep [true,true,true,true,true,true,false] (n+2)++[true,true]⟩

theorem first : run0 table 490 ⟨0,[],[]⟩ = some (home 0) := by decide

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

theorem bridge0 (R : List Bool) :
    run0 table 71 ⟨4, [], [false,true,false]++R⟩ = some ⟨4, [false,false,true,false,true,false,true,true,false,true], R⟩ := by rfl
theorem part0 (n m : Nat) :
    run0 table 71 ⟨4, [], [false,true,false]++rep [true,true,true,false] n++[true,true,true,false,true,true,true,false,true]++rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [false,false,true,false,true,false,true,true,false,true], rep [true,true,true,false] n++[true,true,true,false,true,true,true,false,true]++rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge0 (rep [true,true,true,false] n++[true,true,true,false,true,true,true,false,true]++rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem loop1 (L R : List Bool) :
    run0 table 54 ⟨4, [false,false,true,false,true,false]++L, []++[true,true,true,false]++R⟩ = some ⟨4, [false,false,true,false,true,false]++[true,true,false,true]++L, []++R⟩ := by rfl
theorem part1 (n m : Nat) :
    run0 table (54*n) ⟨4, [false,false,true,false,true,false,true,true,false,true], rep [true,true,true,false] n++[true,true,true,false,true,true,true,false,true]++rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [false,false,true,false,true,false]++rep [true,true,false,true] n++[true,true,false,true], [true,true,true,false,true,true,true,false,true]++rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR table 4 [false,false,true,false,true,false] [] [true,true,true,false] [true,true,false,true] 54 loop1 n ([true,true,false,true]) ([true,true,true,false,true,true,true,false,true]++rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem bridge2 (L R : List Bool) :
    run0 table 109 ⟨4, [false,false,true,false,true,false]++L, [true,true,true,false,true,true,true,false,true]++R⟩ = some ⟨0, [true,true,false,true,false,true,false,true,true,false,true,true,true,false,true]++L, R⟩ := by rfl
theorem part2 (n m : Nat) :
    run0 table 109 ⟨4, [false,false,true,false,true,false]++rep [true,true,false,true] n++[true,true,false,true], [true,true,true,false,true,true,true,false,true]++rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨0, [true,true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge2 (rep [true,true,false,true] n++[true,true,false,true]) (rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem loop3 (L R : List Bool) :
    run0 table 29 ⟨0, [true]++L, []++[true,true,true,true,true,false,true]++R⟩ = some ⟨0, [true]++[true,false,true,false,true,true,false]++L, []++R⟩ := by rfl
theorem part3 (n m : Nat) :
    run0 table (29*m) ⟨0, [true,true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨0, [true]++rep [true,false,true,false,true,true,false] m++[true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR table 0 [true] [] [true,true,true,true,true,false,true] [true,false,true,false,true,true,false] 29 loop3 m ([true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true]) ([true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem bridge4 (L : List Bool) :
    run0 table 95 ⟨0, [true]++L, [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨3, L, [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by rfl
theorem part4 (n m : Nat) :
    run0 table 95 ⟨0, [true]++rep [true,false,true,false,true,true,false] m++[true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨3, rep [true,false,true,false,true,true,false] m++[true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge4 (rep [true,false,true,false,true,true,false] m++[true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true])

theorem loop5 (L R : List Bool) :
    run0 table 13 ⟨3, []++[true,false,true,false,true,true,false]++L, [true]++R⟩ = some ⟨3, []++L, [true]++[false,true,true,true,true,true,true]++R⟩ := by rfl
theorem part5 (n m : Nat) :
    run0 table (13*m) ⟨3, rep [true,false,true,false,true,true,false] m++[true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨3, [true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [true]++rep [false,true,true,true,true,true,true] m++[false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL table 3 [] [true] [true,false,true,false,true,true,false] [false,true,true,true,true,true,true] 13 loop5 m ([true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true]) ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem bridge6 (L R : List Bool) :
    run0 table 23 ⟨3, [true,false,true,false,true,false,true,true,false,true,true,true,false,true]++L, [true]++R⟩ = some ⟨4, [false,false,true,false,true,false,true,true,true,false,true,true,true,false,true]++L, R⟩ := by rfl
theorem part6 (n m : Nat) :
    run0 table 23 ⟨3, [true,false,true,false,true,false,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [true]++rep [false,true,true,true,true,true,true] m++[false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [false,false,true,false,true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], rep [false,true,true,true,true,true,true] m++[false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge6 (rep [true,true,false,true] n++[true,true,false,true]) (rep [false,true,true,true,true,true,true] m++[false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem loop7 (L R : List Bool) :
    run0 table 29 ⟨4, [false,false,true,false]++L, []++[false,true,true,true,true,true,true]++R⟩ = some ⟨4, [false,false,true,false]++[true,false,true,false,true,false,true]++L, []++R⟩ := by rfl
theorem part7 (n m : Nat) :
    run0 table (29*m) ⟨4, [false,false,true,false,true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], rep [false,true,true,true,true,true,true] m++[false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [false,false,true,false]++rep [true,false,true,false,true,false,true] m++[true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepR table 4 [false,false,true,false] [] [false,true,true,true,true,true,true] [true,false,true,false,true,false,true] 29 loop7 m ([true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true]) ([false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem bridge8 (L : List Bool) :
    run0 table 124 ⟨4, [false,false,true,false]++L, [false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, L, [true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by rfl
theorem part8 (n m : Nat) :
    run0 table 124 ⟨4, [false,false,true,false]++rep [true,false,true,false,true,false,true] m++[true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, rep [true,false,true,false,true,false,true] m++[true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge8 (rep [true,false,true,false,true,false,true] m++[true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true])

theorem loop9 (L R : List Bool) :
    run0 table 13 ⟨4, []++[true,false,true,false,true,false,true]++L, []++R⟩ = some ⟨4, []++L, []++[true,true,true,true,true,true,false]++R⟩ := by rfl
theorem part9 (n m : Nat) :
    run0 table (13*m) ⟨4, rep [true,false,true,false,true,false,true] m++[true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], [true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL table 4 [] [] [true,false,true,false,true,false,true] [true,true,true,true,true,true,false] 13 loop9 m ([true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true]) ([true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem bridge10 (L R : List Bool) :
    run0 table 27 ⟨4, [true,false,true,true,true,false,true,true,true,false,true]++L, R⟩ = some ⟨4, L, [false,true,false,true,true,true,false,true,true,true,false]++R⟩ := by rfl
theorem part10 (n m : Nat) :
    run0 table 27 ⟨4, [true,false,true,true,true,false,true,true,true,false,true]++rep [true,true,false,true] n++[true,true,false,true], rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, rep [true,true,false,true] n++[true,true,false,true], [false,true,false,true,true,true,false,true,true,true,false]++rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge10 (rep [true,true,false,true] n++[true,true,false,true]) (rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem loop11 (L R : List Bool) :
    run0 table 12 ⟨4, []++[true,true,false,true]++L, [false]++R⟩ = some ⟨4, []++L, [false]++[true,false,true,true]++R⟩ := by rfl
theorem part11 (n m : Nat) :
    run0 table (12*n) ⟨4, rep [true,true,false,true] n++[true,true,false,true], [false,true,false,true,true,true,false,true,true,true,false]++rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [true,true,false,true], [false]++rep [true,false,true,true] n++[true,false,true,true,true,false,true,true,true,false]++rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
    sweepL table 4 [] [false] [true,true,false,true] [true,false,true,true] 12 loop11 n ([true,true,false,true]) ([true,false,true,true,true,false,true,true,true,false]++rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

theorem bridge12 (R : List Bool) :
    run0 table 12 ⟨4, [true,true,false,true], [false]++R⟩ = some ⟨4, [], [false,true,false,true,true]++R⟩ := by rfl
theorem part12 (n m : Nat) :
    run0 table 12 ⟨4, [true,true,false,true], [false]++rep [true,false,true,true] n++[true,false,true,true,true,false,true,true,true,false]++rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [], [false,true,false,true,true]++rep [true,false,true,true] n++[true,false,true,true,true,false,true,true,true,false]++rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using bridge12 (rep [true,false,true,true] n++[true,false,true,true,true,false,true,true,true,false]++rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true])

def cost (n m : Nat) : Nat := 71 + 54*n + 109 + 29*m + 95 + 13*m + 23 + 29*m + 124 + 13*m + 27 + 12*n + 12
theorem round (n m : Nat) :
    run0 table (cost n m) ⟨4, [], [false,true,false]++rep [true,true,true,false] n++[true,true,true,false,true,true,true,false,true]++rep [true,true,true,true,true,false,true] m++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ = some ⟨4, [], [false,true,false,true,true]++rep [true,false,true,true] n++[true,false,true,true,true,false,true,true,true,false]++rep [true,true,true,true,true,true,false] m++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ := by
  have h0 := part0 n m
  have h1 := join0 h0 (part1 n m)
  have h2 := join0 h1 (part2 n m)
  have h3 := join0 h2 (part3 n m)
  have h4 := join0 h3 (part4 n m)
  have h5 := join0 h4 (part5 n m)
  have h6 := join0 h5 (part6 n m)
  have h7 := join0 h6 (part7 n m)
  have h8 := join0 h7 (part8 n m)
  have h9 := join0 h8 (part9 n m)
  have h10 := join0 h9 (part10 n m)
  have h11 := join0 h10 (part11 n m)
  have h12 := join0 h11 (part12 n m)
  exact h12

theorem start_shape (n : Nat) : home n = (⟨4, [], [false,true,false]++rep [true,true,true,false] n++[true,true,true,false,true,true,true,false,true]++rep [true,true,true,true,true,false,true] n++[true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ : Z0) := by
  unfold home
  congr 1
  rw [rep_add [true,true,true,false] n 2, rep_add [true,true,true,true,true,true,false] n 2]
  have h := rotate true [true,true,true,true,true,false] n
  change [true] ++ rep [true,true,true,true,true,false,true] n = rep [true,true,true,true,true,true,false] n ++ [true] at h
  calc
    _ = [false,true,false] ++ rep [true,true,true,false] n ++ rep [true,true,true,false] 2 ++
        (rep [true,true,true,true,true,true,false] n ++ [true]) ++ [true,true,true,true,true,false] ++ [true,true,true,true,true,true,false] ++ [true,true] := by
      simp only [rep,List.append_assoc,List.nil_append,List.cons_append]
    _ = [false,true,false] ++ rep [true,true,true,false] n ++ rep [true,true,true,false] 2 ++
        ([true] ++ rep [true,true,true,true,true,false,true] n) ++ [true,true,true,true,true,false] ++ [true,true,true,true,true,true,false] ++ [true,true] := by rw [h]
    _ = _ := by simp only [rep,List.append_assoc,List.nil_append,List.cons_append]
theorem end_shape (n : Nat) : (⟨4, [], [false,true,false,true,true]++rep [true,false,true,true] n++[true,false,true,true,true,false,true,true,true,false]++rep [true,true,true,true,true,true,false] n++[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true]⟩ : Z0) = home (n+1) := by
  unfold home
  congr 1
  have h := rotateWord [true,true] [true,false] n
  change [true,true] ++ rep [true,false,true,true] n = rep [true,true,true,false] n ++ [true,true] at h
  change _ = [false,true,false] ++ rep [true,true,true,false] (n+3) ++ rep [true,true,true,true,true,true,false] (n+3) ++ [true,true]
  rw [rep_add [true,true,true,false] n 3, rep_add [true,true,true,true,true,true,false] n 3]
  calc
    _ = [false,true,false] ++ ([true,true] ++ rep [true,false,true,true] n) ++ [true,false] ++
        rep [true,true,true,false] 2 ++ rep [true,true,true,true,true,true,false] n ++ rep [true,true,true,true,true,true,false] 3 ++ [true,true] := by
      simp only [rep,List.append_assoc,List.nil_append,List.cons_append]
    _ = _ := by rw [h]; simp only [rep,List.append_assoc,List.nil_append,List.cons_append]
theorem growth (n : Nat) :
    run0 table (cost n n) (home n) = some (home (n+1)) := by
  rw [start_shape n, ← end_shape n]
  exact round n n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table home 490 (fun n => cost n n) first
    (by intro n; simp [cost]) growth m hm
#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent50OneRA23450
