import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent35.Raw44Pump708
open BB6Coverage Agent31Pump
-- 1RB0RF_1RC0LB_0RD1RE_1LD1LB_1LA1RF_---0RC
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨1, [true,true], [false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n ++ [true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩
theorem phase0 (n : Nat) : run0 table 8 ⟨1, [true,true], [false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n ++ [true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ = some ⟨2, [true,true], [true,true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n ++ [true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ := rfl
theorem one1 (L R : List Bool) : run0 table 6 ⟨2,[true,true]++L,[true,true,false,true,true,true,false,true,true,true,false,true,true,true]++[false,true,true,true]++R⟩ = some ⟨2,[true,true]++[false,true,true,true]++L,[true,true,false,true,true,true,false,true,true,true,false,true,true,true]++R⟩ := rfl
theorem phase1 (n : Nat) : run0 table (6*n) ⟨2, [true,true], [true,true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n ++ [true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ = some ⟨2, [true,true] ++ rep [false,true,true,true] n, [true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 2 [true,true] [true,true,false,true,true,true,false,true,true,true,false,true,true,true] [false,true,true,true] [false,true,true,true] 6 one1 n ([]) ([true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true])
theorem phase2 (n : Nat) : run0 table 18 ⟨2, [true,true] ++ rep [false,true,true,true] n, [true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ = some ⟨2, [true,true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ := rfl
theorem one3 (L R : List Bool) : run0 table 3 ⟨2,[true]++L,[true,true,true,true,true,true,true,true,true]++[true,true,true]++R⟩ = some ⟨2,[true]++[false,true,true]++L,[true,true,true,true,true,true,true,true,true]++R⟩ := rfl
theorem phase3 (n : Nat) : run0 table (3*n) ⟨2, [true,true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ = some ⟨2, [true] ++ rep [false,true,true] n ++ [true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true]⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 2 [true] [true,true,true,true,true,true,true,true,true] [true,true,true] [false,true,true] 3 one3 n ([true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n) ([false,true,true,true,true,true,true])
theorem phase4 (n : Nat) : run0 table 59 ⟨2, [true] ++ rep [false,true,true] n ++ [true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true]⟩ = some ⟨3, [false,false,true,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true] n ++ [true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true,false,true,true,true,true,true,true]⟩ := rfl
theorem one5 (L R : List Bool) : run0 table 7 ⟨3,[false,false,true,true,true,false,true,true,false,true,true,false,true,true]++[false,true,true]++L,[true]++R⟩ = some ⟨3,[false,false,true,true,true,false,true,true,false,true,true,false,true,true]++L,[true]++[true,true,true]++R⟩ := rfl
theorem phase5 (n : Nat) : run0 table (7*n) ⟨3, [false,false,true,true,true,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true] n ++ [true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true,false,true,true,true,true,true,true]⟩ = some ⟨3, [false,false,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 3 [false,false,true,true,true,false,true,true,false,true,true,false,true,true] [true] [false,true,true] [true,true,true] 7 one5 n ([true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n) ([false,true,true,true,true,true,true])
theorem phase6 (n : Nat) : run0 table 17 ⟨3, [false,false,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ = some ⟨1, [true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ := rfl
theorem one7 (L R : List Bool) : run0 table 8 ⟨1,[true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true]++[false,true,true,true]++L,[]++R⟩ = some ⟨1,[true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true]++L,[]++[false,true,true,true]++R⟩ := rfl
theorem phase7 (n : Nat) : run0 table (8*n) ⟨1, [true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n, [true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ = some ⟨1, [true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true], rep [false,true,true,true] n ++ [true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 1 [true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true] [] [false,true,true,true] [false,true,true,true] 8 one7 n ([]) ([true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true])
theorem phase8 (n : Nat) : run0 table 32 ⟨1, [true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true], rep [false,true,true,true] n ++ [true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ = some ⟨1, [true,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true] ++ rep [false,true,true,true] n ++ [true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true] n ++ [false,true,true,true,true,true,true]⟩ := rfl
theorem first : run0 table 276 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel
theorem grow (n : Nat) : run0 table (24*n+134) (family n) = some (family (n+1)) := by
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (phase0 n) (phase1 n)) (phase2 n)) (phase3 n)) (phase4 n)) (phase5 n)) (phase6 n)) (phase7 n)) (phase8 n))
  have hc : 8+(6*n)+18+(3*n)+59+(7*n)+17+(8*n)+32 = 24*n+134 := by omega
  rw [hc] at h
  simpa only [family,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 276 (fun n => 24*n+134) first (by intro n; omega) grow m hm
#print axioms never
end BB6Coverage.Agent35.Raw44Pump708
