import PeriodicWords
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25Raw43E1LFM276
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent25PeriodicWords

/-! Direct two-period expansion of the Raw43 E1LF M276 partial machine.
The A1 hole is never reached. The physical family index p starts at one;
L = 00111 (001)^p (000011)^p 011, R = empty, state A.
Each recurrence costs 108*p+79 attempted moves. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,1⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨0,[false,false,true,true,true] ++ rep [false,false,true] (n+1) ++ rep [false,false,false,false,true,true] (n+1) ++ [false,true,true],[]⟩

theorem first : run0 table 102 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem step0 (n : Nat) : run0 table (24) ⟨0,[false,false,true,true,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[]⟩ = some ⟨5,[false,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,true,true,false,false,false,true]⟩ := by
  rfl

theorem step1 (n : Nat) : run0 table (9*(n+1)) ⟨5,[false,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,true,true,false,false,false,true]⟩ = some ⟨5,[false,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  have one (l r : List Bool) : run0 table 9 ⟨5,[false]++[false,false,true]++l,[true]++r⟩ = some ⟨5,[false]++l,[true]++[false,false,true]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 5 [false] [true] [false,false,true] [false,false,true] 9 one (n+1) ([false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true]) ([true,true,false,false,false,true])

theorem step2 (n : Nat) : run0 table (9) ⟨5,[false,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ = some ⟨4,[false,true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  rfl

theorem step3 (n : Nat) : run0 table (3*(n+1)) ⟨4,[false,true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false] ++ rep [false,true,false] n ++ [false,true,true,true,false,false,false,true]⟩ = some ⟨4,[false,false,true,false] ++ rep [false,true,false] n ++ [true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,true,true,false,false,false,true]⟩ := by
  have one (l r : List Bool) : run0 table 3 ⟨4,[false]++l,[]++[false,true,false]++r⟩ = some ⟨4,[false]++[false,true,false]++l,[]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 4 [false] [] [false,true,false] [false,true,false] 3 one (n+1) ([true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true]) ([false,true,true,true,false,false,false,true])

theorem step4 (n : Nat) : run0 table (4) ⟨4,[false,false,true,false] ++ rep [false,true,false] n ++ [true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,true,true,false,false,false,true]⟩ = some ⟨5,[false,true,false,false,true,false] ++ rep [false,true,false] n ++ [true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,true,false,false,false,true]⟩ := by
  rfl

theorem step5 (n : Nat) : run0 table (9*(n+2)) ⟨5,[false,true,false,false,true,false] ++ rep [false,true,false] n ++ [true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,true,false,false,false,true]⟩ = some ⟨5,[true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  have one (l r : List Bool) : run0 table 9 ⟨5,[]++[false,true,false]++l,[]++r⟩ = some ⟨5,[]++l,[]++[false,false,true]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 5 [] [] [false,true,false] [false,false,true] 9 one (n+2) ([true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true]) ([true,true,false,false,false,true])

theorem step6 (n : Nat) : run0 table (30*n) ⟨5,[true,true] ++ rep [false,true,true,false,false,false] n ++ [false,true,true,false,true,true],[false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ = some ⟨5,[true,true,false,true,true,false,true,true],rep [false,false,true,true,false,false] n ++ [false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  have one (l r : List Bool) : run0 table 30 ⟨5,[true,true]++[false,true,true,false,false,false]++l,[]++r⟩ = some ⟨5,[true,true]++l,[]++[false,false,true,true,false,false]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 5 [true,true] [] [false,true,true,false,false,false] [false,false,true,true,false,false] 30 one n ([false,true,true,false,true,true]) ([false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true])

theorem step7 (n : Nat) : run0 table (19) ⟨5,[true,true,false,true,true,false,true,true],[false,false,true] ++ rep [true,false,false,false,false,true] n ++ [false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ = some ⟨4,[false,true,true],[false,false,false,true,true,false,false,false,false,true] ++ rep [true,false,false,false,false,true] n ++ [false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  rfl

theorem step8 (n : Nat) : run0 table (6*(n+1)) ⟨4,[false,true,true],[false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [false,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ = some ⟨4,[false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  have one (l r : List Bool) : run0 table 6 ⟨4,[false]++l,[]++[false,false,false,true,true,false]++r⟩ = some ⟨4,[false]++[false,false,false,true,true,false]++l,[]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 4 [false] [] [false,false,false,true,true,false] [false,false,false,true,true,false] 6 one (n+1) ([true,true]) ([false,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true])

theorem step9 (n : Nat) : run0 table (2) ⟨4,[false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ = some ⟨1,[false,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  rfl

theorem step10 (n : Nat) : run0 table (3*(n+1)) ⟨1,[false,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false] ++ rep [false,true,false] n ++ [false,true,true,true,false,false,false,true]⟩ = some ⟨1,[false,false,false,true] ++ rep [false,false,true] n ++ [true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,true,true,false,false,false,true]⟩ := by
  have one (l r : List Bool) : run0 table 3 ⟨1,[false]++l,[]++[false,true,false]++r⟩ = some ⟨1,[false]++[false,false,true]++l,[]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 1 [false] [] [false,true,false] [false,false,true] 3 one (n+1) ([true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true]) ([false,true,true,true,false,false,false,true])

theorem step11 (n : Nat) : run0 table (3) ⟨1,[false,false,false,true] ++ rep [false,false,true] n ++ [true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,true,true,false,false,false,true]⟩ = some ⟨1,[true,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,false,false,false,true]⟩ := by
  rfl

theorem step12 (n : Nat) : run0 table (9*(n+2)) ⟨1,[true,false,false,true,false,false] ++ rep [true,false,false] n ++ [true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,false,false,false,true]⟩ = some ⟨1,[true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,true]⟩ := by
  have one (l r : List Bool) : run0 table 9 ⟨1,[]++[true,false,false]++l,[true]++r⟩ = some ⟨1,[]++l,[true]++[false,false,true]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 1 [] [true] [true,false,false] [false,false,true] 9 one (n+2) ([true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true]) ([false,false,false,true])

theorem step13 (n : Nat) : run0 table (30*(n+1)) ⟨1,[true,true,false,false,false,false] ++ rep [true,true,false,false,false,false] n ++ [true,true,false,true,true],[true,false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ = some ⟨1,[true,true,false,true,true],[true,false,false,false,false,true,true] ++ rep [false,false,false,false,true,true] n ++ [false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ := by
  have one (l r : List Bool) : run0 table 30 ⟨1,[]++[true,true,false,false,false,false]++l,[true]++r⟩ = some ⟨1,[]++l,[true]++[false,false,false,false,true,true]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 1 [] [true] [true,true,false,false,false,false] [false,false,false,false,true,true] 30 one (n+1) ([true,true,false,true,true]) ([false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true])

theorem step14 (n : Nat) : run0 table (16) ⟨1,[true,true,false,true,true],[true,false,false,false,false,true,true,false,false] ++ rep [false,false,true,true,false,false] n ++ [true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ = some ⟨4,[false,true,true],[false,false,false,true,true,false,false,false,false,true,true,false,false] ++ rep [false,false,true,true,false,false] n ++ [true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ := by
  rfl

theorem step15 (n : Nat) : run0 table (6*(n+2)) ⟨4,[false,true,true],[false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ = some ⟨4,[false,false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ := by
  have one (l r : List Bool) : run0 table 6 ⟨4,[false]++l,[]++[false,false,false,true,true,false]++r⟩ = some ⟨4,[false]++[false,false,false,true,true,false]++l,[]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 4 [false] [] [false,false,false,true,true,false] [false,false,false,true,true,false] 6 one (n+2) ([true,true]) ([false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true])

theorem step16 (n : Nat) : run0 table (3*(n+2)) ⟨4,[false,false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false,false,true,false] ++ rep [false,true,false] n ++ [false,false,true]⟩ = some ⟨4,[false,false,true,false,false,true,false] ++ rep [false,true,false] n ++ [false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,false,true]⟩ := by
  have one (l r : List Bool) : run0 table 3 ⟨4,[false]++l,[]++[false,true,false]++r⟩ = some ⟨4,[false]++[false,true,false]++l,[]++r⟩ := by rfl
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 4 [false] [] [false,true,false] [false,true,false] 3 one (n+2) ([false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true]) ([false,false,true])

theorem step17 (n : Nat) : run0 table (5) ⟨4,[false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,false,true]⟩ = some ⟨0,[false,false,true,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[]⟩ := by
  rfl

theorem link0 (n : Nat) : (⟨0,[false,false,true,true,true,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,false,true,true] ++ rep [false,false,false,false,true,true] n ++ [false,true,true],[]⟩ : Z0) = ⟨0,[false,false,true,true,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[]⟩ := by
  have h0 : ([false,false,true,true,true,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,false,true,true] ++ rep [false,false,false,false,true,true] n ++ [false,true,true] : List Bool) = [false,false,true,true,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit false,.bit false,.bit true,.bit true,.bit true,.bit false,.bit false,.bit true,.block [false,false,true],.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.block [false,false,false,false,true,true],.bit false,.bit true,.bit true] [.bit false,.bit false,.bit true,.bit true,.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] (by decide)
  have h1 : ([] : List Bool) = [] := by
    rfl
  rw [h0,h1]

theorem link1 (n : Nat) : (⟨5,[false,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,true,true,false,false,false,true]⟩ : Z0) = ⟨5,[false,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,true,true,false,false,false,true]⟩ := by
  have h0 : ([false,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] : List Bool) = [false,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit false,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] [.bit false,.bit false,.bit false,.bit true,.block [false,false,true],.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] (by decide)
  have h1 : ([true,true,true,false,false,false,true] : List Bool) = [true,true,true,false,false,false,true] := by
    rfl
  rw [h0,h1]

theorem link3 (n : Nat) : (⟨4,[false,true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ : Z0) = ⟨4,[false,true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false] ++ rep [false,true,false] n ++ [false,true,true,true,false,false,false,true]⟩ := by
  have h0 : ([false,true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] : List Bool) = [false,true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] := by
    rfl
  have h1 : ([false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true] : List Bool) = [false,true,false] ++ rep [false,true,false] n ++ [false,true,true,true,false,false,false,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit false,.bit true,.bit false,.bit false,.bit true,.block [false,false,true],.bit true,.bit true,.bit false,.bit false,.bit false,.bit true] [.bit false,.bit true,.bit false,.block [false,true,false],.bit false,.bit true,.bit true,.bit true,.bit false,.bit false,.bit false,.bit true] (by decide)
  rw [h0,h1]

theorem link6 (n : Nat) : (⟨5,[true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ : Z0) = ⟨5,[true,true] ++ rep [false,true,true,false,false,false] n ++ [false,true,true,false,true,true],[false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  have h0 : ([true,true,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] : List Bool) = [true,true] ++ rep [false,true,true,false,false,false] n ++ [false,true,true,false,true,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit true,.bit true,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] [.bit true,.bit true,.block [false,true,true,false,false,false],.bit false,.bit true,.bit true,.bit false,.bit true,.bit true] (by decide)
  have h1 : ([false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true] : List Bool) = [false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true] := by
    rfl
  rw [h0,h1]

theorem link7 (n : Nat) : (⟨5,[true,true,false,true,true,false,true,true],rep [false,false,true,true,false,false] n ++ [false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ : Z0) = ⟨5,[true,true,false,true,true,false,true,true],[false,false,true] ++ rep [true,false,false,false,false,true] n ++ [false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  have h0 : ([true,true,false,true,true,false,true,true] : List Bool) = [true,true,false,true,true,false,true,true] := by
    rfl
  have h1 : (rep [false,false,true,true,false,false] n ++ [false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true] : List Bool) = [false,false,true] ++ rep [true,false,false,false,false,true] n ++ [false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.block [false,false,true,true,false,false],.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.block [false,false,true],.bit true,.bit true,.bit false,.bit false,.bit false,.bit true] [.bit false,.bit false,.bit true,.block [true,false,false,false,false,true],.bit false,.bit false,.bit true,.block [false,false,true],.bit true,.bit true,.bit false,.bit false,.bit false,.bit true] (by decide)
  rw [h0,h1]

theorem link8 (n : Nat) : (⟨4,[false,true,true],[false,false,false,true,true,false,false,false,false,true] ++ rep [true,false,false,false,false,true] n ++ [false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ : Z0) = ⟨4,[false,true,true],[false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [false,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ := by
  have h0 : ([false,true,true] : List Bool) = [false,true,true] := by
    rfl
  have h1 : ([false,false,false,true,true,false,false,false,false,true] ++ rep [true,false,false,false,false,true] n ++ [false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true] : List Bool) = [false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [false,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.block [true,false,false,false,false,true],.bit false,.bit false,.bit true,.block [false,false,true],.bit true,.bit true,.bit false,.bit false,.bit false,.bit true] [.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit false,.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.block [false,false,true],.bit true,.bit true,.bit false,.bit false,.bit false,.bit true] (by decide)
  rw [h0,h1]

theorem link10 (n : Nat) : (⟨1,[false,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true]⟩ : Z0) = ⟨1,[false,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false] ++ rep [false,true,false] n ++ [false,true,true,true,false,false,false,true]⟩ := by
  have h0 : ([false,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] : List Bool) = [false,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] := by
    rfl
  have h1 : ([false,true,false,false,true] ++ rep [false,false,true] n ++ [true,true,false,false,false,true] : List Bool) = [false,true,false] ++ rep [false,true,false] n ++ [false,true,true,true,false,false,false,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit false,.bit true,.bit false,.bit false,.bit true,.block [false,false,true],.bit true,.bit true,.bit false,.bit false,.bit false,.bit true] [.bit false,.bit true,.bit false,.block [false,true,false],.bit false,.bit true,.bit true,.bit true,.bit false,.bit false,.bit false,.bit true] (by decide)
  rw [h0,h1]

theorem link12 (n : Nat) : (⟨1,[true,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,false,false,false,true]⟩ : Z0) = ⟨1,[true,false,false,true,false,false] ++ rep [true,false,false] n ++ [true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,false,false,false,true]⟩ := by
  have h0 : ([true,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] : List Bool) = [true,false,false,true,false,false] ++ rep [true,false,false] n ++ [true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.block [false,false,true],.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] [.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] (by decide)
  have h1 : ([true,false,false,false,true] : List Bool) = [true,false,false,false,true] := by
    rfl
  rw [h0,h1]

theorem link13 (n : Nat) : (⟨1,[true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[true,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,true]⟩ : Z0) = ⟨1,[true,true,false,false,false,false] ++ rep [true,true,false,false,false,false] n ++ [true,true,false,true,true],[true,false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ := by
  have h0 : ([true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] : List Bool) = [true,true,false,false,false,false] ++ rep [true,true,false,false,false,false] n ++ [true,true,false,true,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] [.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.block [true,true,false,false,false,false],.bit true,.bit true,.bit false,.bit true,.bit true] (by decide)
  have h1 : ([true,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,true] : List Bool) = [true,false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.block [false,false,true],.bit false,.bit false,.bit false,.bit true] [.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit true] (by decide)
  rw [h0,h1]

theorem link14 (n : Nat) : (⟨1,[true,true,false,true,true],[true,false,false,false,false,true,true] ++ rep [false,false,false,false,true,true] n ++ [false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ : Z0) = ⟨1,[true,true,false,true,true],[true,false,false,false,false,true,true,false,false] ++ rep [false,false,true,true,false,false] n ++ [true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ := by
  have h0 : ([true,true,false,true,true] : List Bool) = [true,true,false,true,true] := by
    rfl
  have h1 : ([true,false,false,false,false,true,true] ++ rep [false,false,false,false,true,true] n ++ [false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true] : List Bool) = [true,false,false,false,false,true,true,false,false] ++ rep [false,false,true,true,false,false] n ++ [true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.block [false,false,false,false,true,true],.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit true] [.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.bit false,.block [false,false,true,true,false,false],.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit true] (by decide)
  rw [h0,h1]

theorem link15 (n : Nat) : (⟨4,[false,true,true],[false,false,false,true,true,false,false,false,false,true,true,false,false] ++ rep [false,false,true,true,false,false] n ++ [true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ : Z0) = ⟨4,[false,true,true],[false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ := by
  have h0 : ([false,true,true] : List Bool) = [false,true,true] := by
    rfl
  have h1 : ([false,false,false,true,true,false,false,false,false,true,true,false,false] ++ rep [false,false,true,true,false,false] n ++ [true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true] : List Bool) = [false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.bit false,.block [false,false,true,true,false,false],.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit true] [.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit false,.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit true] (by decide)
  rw [h0,h1]

theorem link16 (n : Nat) : (⟨4,[false,false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true]⟩ : Z0) = ⟨4,[false,false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,true,false,false,true,false] ++ rep [false,true,false] n ++ [false,false,true]⟩ := by
  have h0 : ([false,false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] : List Bool) = [false,false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] := by
    rfl
  have h1 : ([false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,true] : List Bool) = [false,true,false,false,true,false] ++ rep [false,true,false] n ++ [false,false,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit false,.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit true] [.bit false,.bit true,.bit false,.bit false,.bit true,.bit false,.block [false,true,false],.bit false,.bit false,.bit true] (by decide)
  rw [h0,h1]

theorem link17 (n : Nat) : (⟨4,[false,false,true,false,false,true,false] ++ rep [false,true,false] n ++ [false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,false,true]⟩ : Z0) = ⟨4,[false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[false,false,true]⟩ := by
  have h0 : ([false,false,true,false,false,true,false] ++ rep [false,true,false] n ++ [false,false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] : List Bool) = [false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.bit false,.block [false,true,false],.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] [.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit false,.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] (by decide)
  have h1 : ([false,false,true] : List Bool) = [false,false,true] := by
    rfl
  rw [h0,h1]

theorem link18 (n : Nat) : (⟨0,[false,false,true,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true],[]⟩ : Z0) = ⟨0,[false,false,true,true,true,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,false,true,true,false,false,false,false,true,true] ++ rep [false,false,false,false,true,true] n ++ [false,true,true],[]⟩ := by
  have h0 : ([false,false,true,true,true,false,false,true,false,false,true,false,false] ++ rep [true,false,false] n ++ [false,false,true,true,false,false,false,false,true,true,false] ++ rep [false,false,false,true,true,false] n ++ [true,true] : List Bool) = [false,false,true,true,true,false,false,true,false,false,true] ++ rep [false,false,true] n ++ [false,false,false,false,true,true,false,false,false,false,true,true] ++ rep [false,false,false,false,true,true] n ++ [false,true,true] := by
    simpa only [eval,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using eq_of_norm n [.bit false,.bit false,.bit true,.bit true,.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.block [true,false,false],.bit false,.bit false,.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.block [false,false,false,true,true,false],.bit true,.bit true] [.bit false,.bit false,.bit true,.bit true,.bit true,.bit false,.bit false,.bit true,.bit false,.bit false,.bit true,.block [false,false,true],.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.bit false,.bit false,.bit false,.bit false,.bit true,.bit true,.block [false,false,false,false,true,true],.bit false,.bit true,.bit true] (by decide)
  have h1 : ([] : List Bool) = [] := by
    rfl
  rw [h0,h1]

theorem growth (n : Nat) : run0 table (108*n+187) (family n) = some (family (n+1)) := by
  have h0 := step0 n
  rw [← link0 n] at h0
  have h1 := step1 n
  rw [← link1 n] at h1
  have h2 := step2 n
  have h3 := step3 n
  rw [← link3 n] at h3
  have h4 := step4 n
  have h5 := step5 n
  have h6 := step6 n
  rw [← link6 n] at h6
  have h7 := step7 n
  rw [← link7 n] at h7
  have h8 := step8 n
  rw [← link8 n] at h8
  have h9 := step9 n
  have h10 := step10 n
  rw [← link10 n] at h10
  have h11 := step11 n
  have h12 := step12 n
  rw [← link12 n] at h12
  have h13 := step13 n
  rw [← link13 n] at h13
  have h14 := step14 n
  rw [← link14 n] at h14
  have h15 := step15 n
  rw [← link15 n] at h15
  have h16 := step16 n
  rw [← link16 n] at h16
  have h17 := step17 n
  rw [← link17 n] at h17
  have H := join0 h0 (join0 h1 (join0 h2 (join0 h3 (join0 h4 (join0 h5 (join0 h6 (join0 h7 (join0 h8 (join0 h9 (join0 h10 (join0 h11 (join0 h12 (join0 h13 (join0 h14 (join0 h15 (join0 h16 (h17)))))))))))))))))
  rw [link18 n] at H
  have hc : (24 + (9*(n+1) + (9 + (3*(n+1) + (4 + (9*(n+2) + (30*n + (19 + (6*(n+1) + (2 + (3*(n+1) + (3 + (9*(n+2) + (30*(n+1) + (16 + (6*(n+2) + (3*(n+2) + 5))))))))))))))))) = 108*n+187 := by omega
  rw [hc] at H
  simpa only [family,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 102 (fun n => 108*n+187) first
  · intro n; omega
  · exact growth
  · exact hm
#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent25Raw43E1LFM276
