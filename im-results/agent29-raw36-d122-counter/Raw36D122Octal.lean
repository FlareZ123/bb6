import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D122Octal
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB1LC_1RC---_0RD1RF_0LD1RE_1LA1RA_1RD0LA. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def A (n : Nat) (R : List Bool) : Z0 :=
  ⟨0,false::true::true::(rep [true] n++[false]),R⟩
def S (n : Nat) (R : List Bool) : Z0 :=
  ⟨0,true::(rep [true] n++[false]),R⟩

theorem rep_add (P : List Bool) (n k : Nat) (R : List Bool) :
    rep P (n+k)++R = rep P n++(rep P k++R) := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [rep,List.append_assoc,ih]

theorem one (L R : List Bool) :
    run0 table 3 ⟨0,[true,true]++L,R⟩ = some ⟨0,true::L,false::R⟩ := by rfl

theorem finish (n : Nat) (R : List Bool) :
    run0 table (3*(n+2)+8) (S (n+2) (true::R)) =
      some (A 0 (rep [false] n++true::R)) := by
  have h := sweepL table 0 [true] [] [true] [false] 3
    (by intro L R; exact one L R) (n+2) [false] (true::R)
  have h' : run0 table (3*(n+2)) (S (n+2) (true::R)) =
      some ⟨0,[true,false],false::false::(rep [false] n++true::R)⟩ := by
    simpa only [S,rep,List.cons_append,List.nil_append] using h
  have e : run0 table 8 ⟨0,[true,false],false::false::(rep [false] n++true::R)⟩ =
      some (A 0 (rep [false] n++true::R)) := by rfl
  exact join0 h' e

def Live (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 table t a = some b

theorem live_of_run {a b : Z0} {t : Nat} (ht : 0 < t)
    (h : run0 table t a = some b) : Live a b := ⟨t,ht,h⟩
theorem live_join {a b c : Z0} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩

theorem ret_even (n : Nat) (R : List Bool) :
    Live (A n (false::false::false::R)) (A 0 (rep [false] n++false::true::false::R)) := by
  have h : run0 table 7 (A n (false::false::false::R)) = some (S (n+3) (true::false::R)) := by rfl
  have g := finish (n+1) (false::R)
  refine ⟨7+(3*((n+1)+2)+8),by omega,?_⟩
  have H := join0 h g
  rw [rep_add] at H
  exact H

theorem ret_odd1 (n : Nat) (R : List Bool) :
    Live (A n ([false,true,false,false]++R)) (A 0 (rep [false] n++([false,false,false,true]++R))) := by
  have h : run0 table 7 (A n ([false,true,false,false]++R)) = some (S (n+5) (true::R)) := by rfl
  have g := finish (n+3) R
  refine ⟨7+(3*((n+3)+2)+8),by omega,?_⟩
  have H := join0 h g
  rw [rep_add] at H
  exact H

theorem ret_odd3 (n : Nat) (R : List Bool) :
    Live (A n ([false,true,false,true,false]++R)) (A 0 (rep [false] n++([false,false,false,false,true]++R))) := by
  have h : run0 table 6 (A n ([false,true,false,true,false]++R)) = some (S (n+6) (true::R)) := by rfl
  have g := finish (n+4) R
  refine ⟨6+(3*((n+4)+2)+8),by omega,?_⟩
  have H := join0 h g
  rw [rep_add] at H
  exact H

theorem carry (n : Nat) (R : List Bool) :
    run0 table 6 (A n ([false,true,false,true,true,false]++R)) = some (A (n+6) R) := by rfl

/-- Eight low-digit codewords, with a final scanned zero for carry. -/
inductive Oct where
  | z | o | t | th | f | fi | s | se
  | d0 : Oct → Oct | d1 : Oct → Oct | d2 : Oct → Oct | d3 : Oct → Oct
  | d4 : Oct → Oct | d5 : Oct → Oct | d6 : Oct → Oct | d7 : Oct → Oct

def enc : Oct → List Bool
  | .z => [false]
  | .o => [false,true,false]
  | .t => [false,false,false,true]
  | .th => [false,true,false,true]
  | .f => [false,false,false,false,true]
  | .fi => [false,true,false,false,true]
  | .s => [false,false,false,true,true]
  | .se => [false,true,false,true,true]
  | .d0 q => [false,false,false,false,false,false]++enc q
  | .d1 q => [false,true,false,false,false,false]++enc q
  | .d2 q => [false,false,false,true,false,false]++enc q
  | .d3 q => [false,true,false,true,false,false]++enc q
  | .d4 q => [false,false,false,false,true,false]++enc q
  | .d5 q => [false,true,false,false,true,false]++enc q
  | .d6 q => [false,false,false,true,true,false]++enc q
  | .d7 q => [false,true,false,true,true,false]++enc q

def inc : Oct → Oct
  | .z => .o | .o => .t | .t => .th | .th => .f
  | .f => .fi | .fi => .s | .s => .se | .se => .d0 .o
  | .d0 q => .d1 q | .d1 q => .d2 q | .d2 q => .d3 q | .d3 q => .d4 q
  | .d4 q => .d5 q | .d5 q => .d6 q | .d6 q => .d7 q | .d7 q => .d0 (inc q)

theorem term_z (n : Nat) : Live (A n (enc .z)) (A 0 (rep [false] n++enc .o)) := by
  have h : run0 table 7 (A n (enc .z)) = some (S (n+3) [true,false]) := by rfl
  refine ⟨7+(3*((n+1)+2)+8),by omega,?_⟩
  have H := join0 h (finish (n+1) [false])
  rw [rep_add] at H
  exact H

theorem term_o (n : Nat) : Live (A n (enc .o)) (A 0 (rep [false] n++enc .t)) := by
  have h : run0 table 7 (A n (enc .o)) = some (S (n+5) [true]) := by rfl
  refine ⟨7+(3*((n+3)+2)+8),by omega,?_⟩
  have H := join0 h (finish (n+3) [])
  rw [rep_add] at H
  exact H

theorem term_th (n : Nat) : Live (A n (enc .th)) (A 0 (rep [false] n++enc .f)) := by
  have h : run0 table 6 (A n (enc .th)) = some (S (n+6) [true]) := by rfl
  refine ⟨6+(3*((n+4)+2)+8),by omega,?_⟩
  have H := join0 h (finish (n+4) [])
  rw [rep_add] at H
  exact H

theorem term_se (n : Nat) : run0 table 6 (A n (enc .se)) = some (A (n+6) []) := by rfl

theorem empty (n : Nat) : Live (A n []) (A 0 (rep [false] n++enc .o)) := by
  have h : run0 table 7 (A n []) = some (S (n+3) [true,false]) := by rfl
  refine ⟨7+(3*((n+1)+2)+8),by omega,?_⟩
  have H := join0 h (finish (n+1) [false])
  rw [rep_add] at H
  exact H

theorem step (q : Oct) (n : Nat) : Live (A n (enc q)) (A 0 (rep [false] n++enc (inc q))) := by
  induction q generalizing n with
  | z => exact term_z n
  | o => exact term_o n
  | t => exact ret_even n [true]
  | th => exact term_th n
  | f => exact ret_even n [false,true]
  | fi => exact ret_odd1 n [true]
  | s => exact ret_even n [true,true]
  | se =>
    have h := live_join (live_of_run (by omega) (term_se n)) (empty (n+6))
    obtain ⟨t,ht,h⟩ := h
    rw [rep_add] at h
    exact ⟨t,ht,h⟩
  | d0 q => exact ret_even n ([false,false,false]++enc q)
  | d1 q => exact ret_odd1 n ([false,false]++enc q)
  | d2 q => exact ret_even n ([true,false,false]++enc q)
  | d3 q => exact ret_odd3 n (false::enc q)
  | d4 q => exact ret_even n ([false,true,false]++enc q)
  | d5 q => exact ret_odd1 n ([true,false]++enc q)
  | d6 q => exact ret_even n ([true,true,false]++enc q)
  | d7 q ih =>
    have h := live_join (live_of_run (by omega) (carry n (enc q))) (ih (n+6))
    obtain ⟨t,ht,h⟩ := h
    rw [rep_add] at h
    exact ⟨t,ht,h⟩

theorem entry : run0 table 32 ⟨0,[],[]⟩ = some (A 0 (enc .z)) := by rfl

def iter : Nat → Oct
  | 0 => .z
  | n+1 => inc (iter n)

theorem arbitrary (n : Nat) : ∃ t, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (A 0 (enc (iter n))) := by
  induction n with
  | zero => exact ⟨32,by omega,entry⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨u,hu,g⟩ := step (iter n) 0
    exact ⟨t+u,by omega,join0 h g⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,h⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (A 0 (enc (iter n))) :=
    (run_project table t start).trans h
  cases he : Agent50Zipper.zrun table t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound table m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl
#print axioms step
#print axioms never
end BB6.Agent29D122Octal
