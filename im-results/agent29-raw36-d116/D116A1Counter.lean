import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent7D116A1Counter
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => none
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨true,false,5⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨false,true,0⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,true,2⟩)
  | 4, true => some (some ⟨true,true,5⟩)
  | 5, false => some (some ⟨true,false,3⟩)
  | 5, true => some (some ⟨false,true,5⟩)
  | _, _ => none

abbrev P (n : Nat) := rep (w "1101") n
abbrev Q (n : Nat) := rep (w "1000") n
abbrev B (n : Nat) := rep (w "0001") n
abbrev S (n : Nat) := rep (w "0010") n
abbrev Z (n : Nat) := rep [false] n
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩

def inc : List Bool → List Bool
  | [] => [true]
  | false::T => true::T
  | true::T => false::inc T

private theorem rotate (a b : List Bool) (n : Nat) :
    rep (a++b) n ++ a = a ++ rep (b++a) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,List.append_assoc,ih]

private theorem prep (n : Nat) (R : List Bool) :
    run0 table 16 (E [true] (w "1000001"++(B n++R))) =
      some (E [] (true::(B (n+2)++R))) := by rfl

private theorem load (n : Nat) (R : List Bool) :
    run0 table (6+6*n) (E [] (true::(B (n+1)++R))) =
      some (E (false::P (n+1)) (true::R)) := by
  have h : run0 table 6 (E [] (true::(B (n+1)++R))) =
      some (E (false::P 1) (true::(B n++R))) := by rfl
  have hs := sweepR table 4 [false] [true] (w "0001") (w "1101") 6
      (by intro L R; rfl) n (P 1) R
  have hs' : run0 table (6*n) (E (false::P 1) (true::(B n++R))) =
      some (E (false::(P n++P 1)) (true::R)) := by
    simpa only [E,List.cons_append,List.nil_append] using hs
  rw [show P 1=w "1101" by rfl,rep_snoc] at hs'
  exact join0 h hs'

private theorem pop (n : Nat) (L R : List Bool) :
    run0 table (30*n) (E (true::(P n++L)) (w "1000"++R)) =
      some (E (true::L) (w "1000"++(S n++R))) := by
  simpa only [E,List.cons_append,List.nil_append] using
    sweepL table 4 [true] (w "1000") (w "1101") (w "0010") 30
      (by intro L R; rfl) n L R

private theorem popR (n : Nat) (R : List Bool) :
    w "1000"++(S (n+1)++R) = w "1000001"++(B n++false::R) := by
  have h := rotate (w "0") (w "001") n
  have hh := congrArg (fun x : List Bool => x++R) h
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hh
  change w "1000001"++(false::(S n++R)) = _
  rw [← hh]

private theorem dscan (n : Nat) (L R : List Bool) :
    run0 table n (D (Z n++L) R) = some (D L (Z n++R)) := by
  simpa only [D,List.nil_append,Nat.one_mul] using
    sweepL table 3 [] [] [false] [false] 1
      (by intro L R; rfl) n L R

private theorem carryFinish (n : Nat) (L R : List Bool) :
    run0 table (1+n+1) (F (false::(Z n++true::L)) R) =
      some (E L (true::(Z n++true::R))) := by
  have h : run0 table 1 (F (false::(Z n++true::L)) R) =
      some (D (Z n++true::L) (true::R)) := by rfl
  have hs := dscan n (true::L) (true::R)
  have he : run0 table 1 (D (true::L) (Z n++true::R)) =
      some (E L (true::(Z n++true::R))) := by rfl
  exact join0 (join0 h hs) he

private theorem carry (T L : List Bool) (n : Nat) :
    ∃ t, run0 table t (F (T.headD false::(Z n++true::L)) T.tail) =
      some (E L (true::(Z n++inc T))) := by
  induction T generalizing n with
  | nil => exact ⟨1+n+1,carryFinish n L []⟩
  | cons b T ih =>
    cases b with
    | false => exact ⟨1+n+1,carryFinish n L T⟩
    | true =>
      have h : run0 table 1 (F (true::(Z n++true::L)) T) =
          some (F (T.headD false::(Z (n+1)++true::L)) T.tail) := by rfl
      obtain ⟨t,ht⟩ := ih (n+1)
      have hh : Z (n+1) = Z n++[false] := by
        rw [rep_snoc]
        rfl
      have hout : true::(Z (n+1)++inc T) = true::(Z n++inc (true::T)) := by
        rw [hh,List.append_assoc]
        rfl
      rw [hout] at ht
      exact ⟨1+t,join0 h ht⟩

/-- Two E-section phases. The first carries a low zero bit, the second
    increments the remaining arbitrary binary suffix. -/
def root (n : Nat) (T : List Bool) : Z0 :=
  E [true] (w "1000001"++(B n++(w "010"++T)))
def phase (n : Nat) (T : List Bool) : Z0 :=
  E [true] (w "1000001"++(B n++(w "00101"++T)))

theorem first (n : Nat) (T : List Bool) :
    ∃ t, 0<t ∧ run0 table t (root n T) = some (phase n T) := by
  have hp := prep n (w "010"++T)
  have hl := load (n+1) (w "010"++T)
  have h1 : run0 table 11 (E (false::P (n+2)) (w "1010"++T)) =
      some (E (P (n+2)) (w "1000"++true::T)) := by rfl
  have h2 : run0 table 23 (E (P (n+2)) (w "1000"++true::T)) =
      some (E (true::P (n+1)) (w "1000"++(w "0101"++T))) := by rfl
  have h3 := pop (n+1) [] (w "0101"++T)
  rw [List.append_nil,popR] at h3
  exact ⟨_,by omega,join0 (join0 (join0 (join0 hp hl) h1) h2) h3⟩

theorem second (n : Nat) (T : List Bool) :
    ∃ t, 0<t ∧ run0 table t (phase n T) = some (root (n+1) (inc T)) := by
  have hp := prep n (w "00101"++T)
  have hl := load (n+1) (w "00101"++T)
  have h1 : run0 table 9 (E (false::P (n+2)) (w "100101"++T)) =
      some (F (T.headD false::(Z 3++true::(w "101"++P (n+2)))) T.tail) := by rfl
  obtain ⟨t,ht⟩ := carry T (w "101"++P (n+2)) 3
  have h2 : run0 table 16 (E (w "101"++P (n+2)) (w "1000"++inc T)) =
      some (E (true::P (n+2)) (w "1000"++(w "10"++inc T))) := by rfl
  have h3 := pop (n+2) [] (w "10"++inc T)
  rw [List.append_nil,popR (n+1)] at h3
  exact ⟨_,by omega,join0 (join0 (join0 (join0 (join0 hp hl) h1) ht) h2) h3⟩

theorem growth (n : Nat) (T : List Bool) :
    ∃ t, 0<t ∧ run0 table t (root n T) = some (root (n+1) (inc T)) := by
  obtain ⟨a,ha,h1⟩ := first n T
  obtain ⟨b,hb,h2⟩ := second n T
  exact ⟨a+b,by omega,join0 h1 h2⟩

private theorem entry : run0 table 292 ⟨0,[],[]⟩ = some (root 1 [true]) := by rfl

theorem arbitrary (k : Nat) : ∃ t n T, k≤t ∧
    run0 table t ⟨0,[],[]⟩ = some (root n T) := by
  induction k with
  | zero => exact ⟨292,1,[true],by omega,entry⟩
  | succ k ih =>
    obtain ⟨t,n,T,ht,hr⟩ := ih
    obtain ⟨j,hj,hg⟩ := growth n T
    exact ⟨t+j,n+1,inc T,by omega,join0 hr hg⟩

open BB6Coverage.Agent50Zipper in
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,T,ht,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (root k T) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl


#print axioms first
#print axioms second
#print axioms arbitrary
#print axioms never
end BB6.Agent7D116A1Counter
