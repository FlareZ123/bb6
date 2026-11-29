import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent38Raw43B0LEE0RAM454
open BB6Coverage BB6Coverage.Agent31Pump

/-! Direct periodic expansion for Raw43 B1=0LE, E0=1RA, residual 454.
Literal partial table: 1RB0LA_1RC0LE_0RD1RD_1LD0RB_1RA1LF_---1LA.
Only F0 is undefined. The two phase return takes 88*n+756 primitive moves. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨0,[],[false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false] ++ rep [false,false,false,false] n ++ [false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩

theorem first : run0 table 1935 ⟨0,[],[]⟩ = some (family 0) := by
  decide +kernel

theorem phase0 (n : Nat) : run0 table 140 ⟨0,[],[false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false] ++ rep [false,false,false,false] n ++ [false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ = some ⟨0,[false,true,true,false,true,true,true,true,true,true,true,true,true],[false,false,true,true,false,false,false,false,false,false] ++ rep [false,false,false,false] n ++ [false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ := by
  rfl

theorem phase1 (n : Nat) : run0 table (40*n) ⟨0,[false,true,true,false,true,true,true,true,true,true,true,true,true],[false,false,true,true,false,false,false,false,false,false] ++ rep [false,false,false,false] n ++ [false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ = some ⟨0,[false] ++ rep [true,true,true,true] n ++ [true,true,false,true,true,true,true,true,true,true,true,true],[false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ := by
  have one : ∀ L R, run0 table 40 ⟨0,[false]++L,[false,false,true,true,false,false,false,false,false,false]++[false,false,false,false]++R⟩ = some ⟨0,[false]++[true,true,true,true]++L,[false,false,true,true,false,false,false,false,false,false]++R⟩ := by
    intro L R
    rfl
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 0 [false] [false,false,true,true,false,false,false,false,false,false] [false,false,false,false] [true,true,true,true] 40 one n ([true,true,false,true,true,true,true,true,true,true,true,true]) ([false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false])

theorem phase2 (n : Nat) : run0 table 163 ⟨0,[false] ++ rep [true,true,true,true] n ++ [true,true,false,true,true,true,true,true,true,true,true,true],[false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ = some ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,false,true,true,true,true,true,true,true,true,true],[false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ := by
  rfl

theorem phase3 (n : Nat) : run0 table (4*n) ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,false,true,true,true,true,true,true,true,true,true],[false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ = some ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true],rep [false,false,false,false] n ++ [false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ := by
  have one : ∀ L R, run0 table 4 ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true]++[true,true,true,true]++L,[]++R⟩ = some ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true]++L,[]++[false,false,false,false]++R⟩ := by
    intro L R
    rfl
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 0 [true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true] [false,false,false,false] 4 one n ([true,true,false,true,true,true,true,true,true,true,true,true]) ([false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false])

theorem phase4 (n : Nat) : run0 table 180 ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true],rep [false,false,false,false] n ++ [false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ = some ⟨1,[true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true],[false,false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false,false,false] n ++ [false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ := by
  rfl

theorem phase5 (n : Nat) : run0 table (40*n) ⟨1,[true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true],[false,false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false,false,false] n ++ [false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ = some ⟨1,[true,false,false] ++ rep [true,true,true,true] n ++ [true,true,true,true,false,true,true,true,true,true,true,true,true,true],[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ := by
  have one : ∀ L R, run0 table 40 ⟨1,[true,false,false]++L,[false,false,false,false,false,false,false,false,false,false,false,false]++[false,false,false,false]++R⟩ = some ⟨1,[true,false,false]++[true,true,true,true]++L,[false,false,false,false,false,false,false,false,false,false,false,false]++R⟩ := by
    intro L R
    rfl
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 1 [true,false,false] [false,false,false,false,false,false,false,false,false,false,false,false] [false,false,false,false] [true,true,true,true] 40 one n ([true,true,true,true,false,true,true,true,true,true,true,true,true,true]) ([false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false])

theorem phase6 (n : Nat) : run0 table 235 ⟨1,[true,false,false] ++ rep [true,true,true,true] n ++ [true,true,true,true,false,true,true,true,true,true,true,true,true,true],[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ = some ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true,false,true,true,true,true,true,true,true,true,true],[false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ := by
  rfl

theorem phase7 (n : Nat) : run0 table (4*n) ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true] ++ rep [true,true,true,true] n ++ [true,true,true,true,false,true,true,true,true,true,true,true,true,true],[false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ = some ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true],rep [false,false,false,false] n ++ [false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ := by
  have one : ∀ L R, run0 table 4 ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true]++[true,true,true,true]++L,[]++R⟩ = some ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true]++L,[]++[false,false,false,false]++R⟩ := by
    intro L R
    rfl
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 0 [true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true] [false,false,false,false] 4 one n ([true,true,true,true,false,true,true,true,true,true,true,true,true,true]) ([false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false])

theorem phase8 (n : Nat) : run0 table 38 ⟨0,[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true],rep [false,false,false,false] n ++ [false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ = some ⟨0,[],[false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false,false,false] n ++ [false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ := by
  rfl

theorem endpoint (n : Nat) : (⟨0,[],[false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false,false,false] n ++ [false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,true,true] ++ rep [false,true,true,false,true,true] n ++ [false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false]⟩ : Z0) = family (n+1) := by
  have shift (T : List Bool) : rep [false,false,false,false] n ++ (false::false::false::false::T) = false::false::false::false::(rep [false,false,false,false] n ++ T) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using congrArg (fun W => W ++ T) (rep_snoc [false,false,false,false] n)
  unfold family
  simp only [rep,List.append_assoc,List.cons_append,List.nil_append,shift]

theorem growth (n : Nat) : run0 table (88*n+756) (family n) = some (family (n+1)) := by
  have h := join0 (phase0 n) (join0 (phase1 n) (join0 (phase2 n) (join0 (phase3 n) (join0 (phase4 n) (join0 (phase5 n) (join0 (phase6 n) (join0 (phase7 n) (phase8 n))))))))
  have hc : 140+ ((40*n)+ (163+ ((4*n)+ (180+ ((40*n)+ (235+ ((4*n)+ 38))))))) = 88*n+756 := by omega
  rw [hc,endpoint n] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 1935 (fun n => 88*n+756) first
  · intro n; omega
  · exact growth
  · exact hm

#print axioms never
#print axioms first
#print axioms growth
end BB6.Agent38Raw43B0LEE0RAM454
