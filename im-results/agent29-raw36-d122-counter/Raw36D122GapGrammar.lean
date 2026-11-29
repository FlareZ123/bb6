import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent7D122GapGrammar
open BB6Coverage BB6Coverage.Agent31Pump
open Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

/-- Exact residual 1RB0LE_1RC0RA_0RD0RF_0LD1RE_1LA0LE_0RE---. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,4⟩)
  | _,_ => none

def phase (p : Nat) (R : List Bool) : Z0 := ⟨0,[],rep (w "10") (p+1)++R⟩
def leftFrame (p : Nat) := rep (w "10") p++[true]
def B (n : Nat) := (w "001")++rep (w "0001") n++(w "001")
def pairs (n : Nat) := rep (w "0101") n
def oddBit (b : Bool) : List Bool := if b then (w "01") else []
def ztail (b : Bool) : List Bool := if b then [false] else []
def Live (a b : Z0) : Prop := ∃ t, 0<t ∧ run0 table t a=some b

theorem live_run {a b : Z0} {t : Nat} (ht : 0<t) (h : run0 table t a=some b) : Live a b := ⟨t,ht,h⟩
theorem live_join {a b c : Z0} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩
theorem live_then {a b c : Z0} {u : Nat} (h : Live a b) (g : run0 table u b=some c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t+u,by omega,join0 h g⟩

theorem pref_oneR (L R : List Bool) :
    run0 table 2 ⟨1,[true]++L,[false]++(w "10")++R⟩ = some ⟨1,[true]++(w "10")++L,[false]++R⟩ := rfl

theorem pref_oneL (L R : List Bool) :
    run0 table 2 ⟨4,[false]++(w "10")++L,R⟩ = some ⟨4,[false]++L,(w "01")++R⟩ := rfl

theorem prefix_in (p : Nat) (R : List Bool) :
    Live (phase p R) ⟨1,true::leftFrame p,false::R⟩ := by
  have h : run0 table 1 (phase p R)=some ⟨1,[true,true],false::(rep (w "10") p++R)⟩ := rfl
  have g := sweepR table 1 [true] [false] (w "10") (w "10") 2 pref_oneR p [true] R
  exact live_run (by omega) (join0 h g)

theorem prefix_out (p : Nat) (R : List Bool) :
    Live ⟨4,false::leftFrame p,false::R⟩ (phase (p+1) R) := by
  have h := sweepL table 4 [false] [] (w "10") (w "01") 2 pref_oneL p [true] (false::R)
  have g : run0 table 3 ⟨4,[false,true],rep (w "01") p++false::R⟩=
      some ⟨0,[],(w "101")++rep (w "01") p++false::R⟩ := rfl
  have H := join0 h g
  have E : (w "101")++rep (w "01") p++false::R=rep (w "10") (p+1+1)++R := by
    calc
      _ = (w "10")++([true]++rep (w "01") p)++false::R := by simp only [List.append_assoc]; rfl
      _ = (w "10")++(rep (w "10") p++[true])++false::R := by
        have rot := rotate true [false] p
        change [true]++rep (w "01") p=rep (w "10") p++[true] at rot
        rw [rot]
      _ = (w "10")++(rep (w "10") p++(w "10"))++R := by simp only [List.append_assoc]; rfl
      _ = _ := by rw [rep_snoc]; rfl
  rw [E] at H
  exact live_run (by omega) H

theorem pair_oneR (L R : List Bool) :
    run0 table 8 ⟨1,[true]++L,(w "00101")++(w "0101")++R⟩=
      some ⟨1,[true]++(w "1110")++L,(w "00101")++R⟩ := rfl

theorem pair_oneL (L R : List Bool) :
    run0 table 4 ⟨4,(w "101110")++(w "1110")++L,R⟩=
      some ⟨4,(w "101110")++L,(w "0010")++R⟩ := rfl

theorem pairs_in (p n : Nat) (R : List Bool) :
    Live (phase p ((w "0101")++pairs n++R))
      ⟨1,true::(rep (w "1110") n++leftFrame p),(w "00101")++R⟩ := by
  have h := prefix_in p ((w "0101")++pairs n++R)
  have g := sweepR table 1 [true] (w "00101") (w "0101") (w "1110") 8 pair_oneR n (leftFrame p) R
  exact live_then h g

theorem pairs_out (p n : Nat) (R : List Bool) :
    Live ⟨4,(w "101110")++rep (w "1110") n++leftFrame p,(w "01")++R⟩
      (phase (p+1) (B n++R)) := by
  have h := sweepL table 4 (w "101110") [] (w "1110") (w "0010") 4 pair_oneL n (leftFrame p) ((w "01")++R)
  have g : run0 table 5 ⟨4,(w "101110")++leftFrame p,rep (w "0010") n++(w "01")++R⟩=
      some ⟨4,false::leftFrame p,(w "00010")++rep (w "0010") n++(w "01")++R⟩ := rfl
  have h' : run0 table (4*n) ⟨4,(w "101110")++rep (w "1110") n++leftFrame p,(w "01")++R⟩=some ⟨4,(w "101110")++leftFrame p,rep (w "0010") n++(w "01")++R⟩ := by simpa only [List.append_assoc,List.nil_append] using h
  have H := join0 h' g
  have E : (w "0010")++rep (w "0010") n++(w "01")++R=B n++R := by
    calc
      _ = (w "001")++([false]++rep (w "0010") n)++(w "01")++R := by simp only [List.append_assoc]; rfl
      _ = (w "001")++(rep (w "0001") n++[false])++(w "01")++R := by
        have rot := rotate false (w "001") n
        change [false]++rep (w "0010") n=rep (w "0001") n++[false] at rot
        rw [rot]
      _ = _ := by simp only [B,List.append_assoc]; rfl
  have g' := prefix_out p ((w "0010")++rep (w "0010") n++(w "01")++R)
  have J := live_join (live_run (by omega) H) g'
  rw [E] at J
  exact J

-- Finite bridges, all independent of the untouched left context.
theorem single_two (L R : List Bool) :
    run0 table 10 ⟨1,true::L,(w "00010")++R⟩=some ⟨4,false::L,(w "00101")++R⟩ := rfl
theorem single_term (L : List Bool) (z : Bool) :
    run0 table 10 ⟨1,true::L,(w "0001")++ztail z⟩=some ⟨4,false::L,(w "00101")⟩ := by cases z <;> rfl
theorem single_nil (L : List Bool) (z : Bool) :
    run0 table 10 ⟨1,true::L,false::ztail z⟩=some ⟨4,false::L,(w "0010")⟩ := by cases z <;> rfl
theorem single_one (L : List Bool) (z : Bool) :
    run0 table 22 ⟨1,true::L,(w "001")++ztail z⟩=some ⟨4,false::L,(w "001010010")⟩ := by cases z <;> rfl

theorem pair_two (L R : List Bool) :
    run0 table 17 ⟨1,true::L,(w "001010010")++R⟩=some ⟨4,(w "101110")++L,(w "0101")++R⟩ := rfl
theorem pair_term (L : List Bool) (z : Bool) :
    run0 table 17 ⟨1,true::L,(w "00101001")++ztail z⟩=some ⟨4,(w "101110")++L,(w "0101")⟩ := by cases z <;> rfl
theorem pair_nil (L : List Bool) (z : Bool) :
    run0 table 17 ⟨1,true::L,(w "00101")++ztail z⟩=some ⟨4,(w "101110")++L,(w "010")⟩ := by cases z <;> rfl
theorem pair_odd (L : List Bool) (z : Bool) :
    run0 table 29 ⟨1,true::L,(w "0010101")++ztail z⟩=some ⟨4,(w "101110")++L,(w "01010010")⟩ := by cases z <;> rfl

theorem rule_two (p : Nat) (R : List Bool) : Live (phase p ((w "0010")++R)) (phase (p+1) ((w "0101")++R)) :=
  live_join (live_then (prefix_in p ((w "0010")++R)) (single_two (leftFrame p) R)) (prefix_out p ((w "0101")++R))

theorem rule_pairs_two (p n : Nat) (R : List Bool) :
    Live (phase p (pairs (n+1)++(w "0010")++R)) (phase (p+1) (B n++(w "01")++R)) := by
  have h := live_then (pairs_in p n ((w "0010")++R)) (pair_two (rep (w "1110") n++leftFrame p) R)
  have g := pairs_out p n ((w "01")++R)
  simpa only [pairs,rep,List.append_assoc] using live_join h g

theorem rule_term (p : Nat) (z : Bool) : Live (phase p ((w "001")++ztail z)) (phase (p+1) (w "0101")) :=
  live_join (live_then (prefix_in p ((w "001")++ztail z)) (single_term (leftFrame p) z)) (prefix_out p (w "0101"))

theorem rule_nil (p : Nat) (z : Bool) : Live (phase p (ztail z)) (phase (p+1) (w "010")) :=
  live_join (live_then (prefix_in p (ztail z)) (single_nil (leftFrame p) z)) (prefix_out p (w "010"))

theorem rule_one (p : Nat) (z : Bool) : Live (phase p ((w "01")++ztail z)) (phase (p+1) (w "01010010")) :=
  live_join (live_then (prefix_in p ((w "01")++ztail z)) (single_one (leftFrame p) z)) (prefix_out p (w "01010010"))

theorem rule_pairs_term (p n : Nat) (z : Bool) :
    Live (phase p (pairs (n+1)++(w "001")++ztail z)) (phase (p+1) (B n++(w "01"))) := by
  have h := live_then (pairs_in p n ((w "001")++ztail z)) (pair_term (rep (w "1110") n++leftFrame p) z)
  simpa only [pairs,rep,List.append_assoc] using live_join h (pairs_out p n (w "01"))

theorem rule_pairs_nil (p n : Nat) (z : Bool) :
    Live (phase p (pairs (n+1)++ztail z)) (phase (p+1) (B n++[false])) := by
  have h := live_then (pairs_in p n (ztail z)) (pair_nil (rep (w "1110") n++leftFrame p) z)
  exact live_join h (pairs_out p n [false])

theorem rule_pairs_odd (p n : Nat) (z : Bool) :
    Live (phase p (pairs (n+1)++(w "01")++ztail z)) (phase (p+1) (B n++(w "010010"))) := by
  have h := live_then (pairs_in p n ((w "01")++ztail z)) (pair_odd (rep (w "1110") n++leftFrame p) z)
  simpa only [pairs,rep,List.append_assoc] using live_join h (pairs_out p n (w "010010"))

/-- Single-zero gaps occur in pairs except the parity bit between blocks.
Each B(k) is a two-zero gap, k three-zero gaps, then a two-zero gap.
A terminal single two-zero gap obeys the same parity condition. -/
inductive Chain where
  | tail (n : Nat) (odd z : Bool)
  | terminal (n : Nat) (z : Bool)
  | block (n k : Nat) (rest : Chain)

def enc (parity : Bool) : Chain → List Bool
  | .tail n odd z => pairs n++oddBit odd++ztail z
  | .terminal n z => pairs n++oddBit parity++(w "001")++ztail z
  | .block n k rest => pairs n++oddBit parity++B k++enc true rest

def shift2 : Chain → Chain
  | .tail n odd z => .tail (n+1) odd z
  | .terminal n z => .terminal (n+1) z
  | .block n k rest => .block (n+1) k rest

def shift3 : Chain → Chain
  | .tail n false z => .tail (n+1) true z
  | .tail n true z => .tail (n+2) false z
  | .terminal n z => .terminal (n+2) z
  | .block n k rest => .block (n+2) k rest

theorem enc_shift2 (b : Bool) (xs : Chain) : enc b (shift2 xs)=(w "0101")++enc b xs := by cases xs <;> rfl

theorem odd_commute (n : Nat) : pairs n++(w "01")=(w "01")++pairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((w "0101")++pairs n)++(w "01")=(w "01")++((w "0101")++pairs n)
    rw [List.append_assoc,ih]
    rfl

theorem shift3_word (n : Nat) (R : List Bool) :
    (w "010101")++(pairs n++R)=pairs (n+1)++(w "01")++R := by
  have h : (w "010101") ++ pairs n = pairs (n+1) ++ (w "01") := by
    change (w "010101") ++ pairs n = ((w "0101") ++ pairs n) ++ (w "01")
    rw [List.append_assoc, odd_commute n]
    rfl
  rw [← List.append_assoc, h]

theorem shift3_even (n : Nat) (R : List Bool) :
    (w "010101")++(pairs n++(w "01")++R)=pairs (n+2)++R := by
  have H := shift3_word n ((w "01")++R)
  have K : pairs (n+1)++(w "0101")=pairs (n+2) := by unfold pairs; rw [rep_snoc]; rfl
  calc
    _ = (w "010101") ++ (pairs n ++ ((w "01")++R)) := by simp only [List.append_assoc]
    _ = pairs (n+1) ++ (w "01") ++ ((w "01")++R) := H
    _ = (pairs (n+1) ++ (w "0101")) ++ R := by simp only [List.append_assoc]; rfl
    _ = _ := by rw [K]

theorem enc_shift3 (xs : Chain) : enc false (shift3 xs)=(w "010101")++enc true xs := by
  cases xs with
  | tail n odd z =>
    cases odd with
    | false => simpa [enc,shift3,oddBit,List.append_assoc] using (shift3_word n (ztail z)).symm
    | true => simpa [enc,shift3,oddBit,List.append_assoc] using (shift3_even n (ztail z)).symm
  | terminal n z => simpa [enc,shift3,oddBit,List.append_assoc] using (shift3_even n ((w "001")++ztail z)).symm
  | block n k rest => simpa [enc,shift3,oddBit,List.append_assoc] using (shift3_even n (B k++enc true rest)).symm

theorem closed (p : Nat) (xs : Chain) : ∃ ys, Live (phase p (enc false xs)) (phase (p+1) (enc false ys)) := by
  cases xs with
  | tail n odd z =>
    cases n with
    | zero =>
      cases odd with
      | false => exact ⟨.tail 0 true true, rule_nil p z⟩
      | true => exact ⟨.terminal 1 true, rule_one p z⟩
    | succ n =>
      cases odd with
      | false =>
        refine ⟨.block 0 n (.tail 0 false true),?_⟩
        simpa [enc,oddBit,ztail,pairs,rep,List.append_assoc] using rule_pairs_nil p n z
      | true => exact ⟨.block 0 n (.terminal 0 true),rule_pairs_odd p n z⟩
  | terminal n z =>
    cases n with
    | zero => exact ⟨.tail 1 false false,rule_term p z⟩
    | succ n =>
      refine ⟨.block 0 n (.tail 0 true false),?_⟩
      simpa [enc,oddBit,ztail,pairs,rep,List.append_assoc] using rule_pairs_term p n z
  | block n k rest =>
    cases n with
    | zero =>
      cases k with
      | zero =>
        refine ⟨shift3 rest,?_⟩
        rw [enc_shift3]
        exact rule_two p ((w "01")++enc true rest)
      | succ k => exact ⟨.block 1 k rest,rule_two p (B k++enc true rest)⟩
    | succ n =>
      cases k with
      | zero =>
        refine ⟨.block 0 n (shift2 rest),?_⟩
        have h := rule_pairs_two p n ((w "01")++enc true rest)
        simp only [enc]
        rw [enc_shift2]
        simpa [oddBit,pairs,B,rep,List.append_assoc] using h
      | succ k =>
        refine ⟨.block 0 n (.block 0 k rest),?_⟩
        simpa [enc,oddBit,pairs,B,rep,List.append_assoc] using rule_pairs_two p n (B k++enc true rest)

theorem entry : run0 table 10 ⟨0,[],[]⟩=some (phase 0 (enc false (.tail 0 true true))) := rfl

theorem arbitrary (n : Nat) : ∃ t p xs, n≤t ∧ run0 table t ⟨0,[],[]⟩=some (phase p (enc false xs)) := by
  induction n with
  | zero => exact ⟨10,0,.tail 0 true true,by omega,entry⟩
  | succ n ih =>
    obtain ⟨t,p,xs,ht,h⟩ := ih
    obtain ⟨ys,u,hu,g⟩ := closed p xs
    exact ⟨t+u,p+1,ys,by omega,join0 h g⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,p,xs,ht,h⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project=some (phase p (enc false xs)) := (run_project table t start).trans h
  cases he : Agent50Zipper.zrun table t start with
  | none => simp [he] at hz
  | some zz =>
    have H := Agent50Zipper.zrun_sound table m hm t start zz he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl

#print axioms closed
#print axioms never
end BB6.Agent7D122GapGrammar
