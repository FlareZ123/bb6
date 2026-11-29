import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29D122LeftQuad
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨true,false,1⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def U (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n
def suf : List Bool := [false,true,false,false,false,false]
def base : List Bool := false::suf
def A (L : List Bool) : Z0 := ⟨0,false::L,base⟩
def B (c : Nat) (L : List Bool) : Z0 := ⟨1,L,U (3*c+2)++suf⟩
def Live (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 table t a = some b

theorem live_run {a b : Z0} {t : Nat} (ht : 0 < t) (h : run0 table t a = some b) : Live a b := ⟨t,ht,h⟩
theorem live_join {a b c : Z0} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩

theorem u_snoc (n : Nat) (R : List Bool) : U n++true::R = true::(U n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [U,rep,List.cons_append,List.nil_append] at *; rw [ih]

theorem z_snoc (n : Nat) (R : List Bool) : Z n++false::R = false::(Z n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Z,rep,List.cons_append,List.nil_append] at *; rw [ih]

theorem begin (L : List Bool) : run0 table 9 (A L) = some (B 0 L) := by rfl

theorem carry (c : Nat) (L : List Bool) : run0 table 3 (B c ([true,true,true]++L)) = some (B (c+1) L) := by
  unfold B
  rw [show 3*(c+1)+2=(3*c+2)+3 by omega]
  rfl

theorem c_one (L R : List Bool) : run0 table 1 ⟨2,true::L,true::R⟩ = some ⟨2,true::false::L,R⟩ := by rfl

theorem c_back (n : Nat) (L : List Bool) :
    Live ⟨2,true::L,U (n+1)++suf⟩ ⟨0,Z (n+1)++L,base⟩ := by
  have h := sweepR table 2 [true] [] [true] [false] 1 c_one (n+1) L suf
  have h' : run0 table (n+1) ⟨2,true::L,U (n+1)++suf⟩ = some ⟨2,true::false::(Z n++L),suf⟩ := by
    simpa only [U,Z,rep,Nat.one_mul,List.nil_append,List.cons_append] using h
  have g : run0 table 7 ⟨2,true::false::(Z n++L),suf⟩ = some ⟨0,Z (n+1)++L,base⟩ := by rfl
  exact live_join (live_run (by omega) h') (live_run (by omega) g)

theorem low_zero (c : Nat) (L : List Bool) : Live (B c (false::L)) ⟨0,Z (3*c+1)++true::L,base⟩ := by
  have h : run0 table 1 (B c (false::L)) = some ⟨2,[true,true]++L,U (3*c+1)++suf⟩ := by rfl
  exact live_join (live_run (by omega) h) (c_back (3*c) (true::L))

theorem low_empty (c : Nat) : Live (B c []) ⟨0,Z (3*c+1)++[true],base⟩ := by
  have h : run0 table 1 (B c []) = some ⟨2,[true,true],U (3*c+1)++suf⟩ := by rfl
  exact live_join (live_run (by omega) h) (c_back (3*c) [true])

theorem low_one (c : Nat) (L : List Bool) : Live (B c ([true,false,false]++L)) ⟨0,Z (3*c+2)++true::true::L,base⟩ := by
  have h : run0 table 4 (B c ([true,false,false]++L)) = some ⟨2,[true,true,true]++L,U (3*c+2)++suf⟩ := by rfl
  exact live_join (live_run (by omega) h) (by simpa only [List.cons_append,List.nil_append,show 3*c+1+1=3*c+2 by omega] using c_back (3*c+1) (true::true::L))

theorem low_one_end (c : Nat) : Live (B c [true]) ⟨0,Z (3*c+2)++[true,true],base⟩ := by
  have h : run0 table 4 (B c [true]) = some ⟨2,[true,true,true],U (3*c+2)++suf⟩ := by rfl
  exact live_join (live_run (by omega) h) (c_back (3*c+1) [true,true])

inductive Digits where
  | nil
  | one
  | two
  | three
  | d0 : Digits → Digits
  | d1 : Digits → Digits
  | d2 : Digits → Digits
  | d3 : Digits → Digits

def enc : Digits → List Bool
  | .nil => []
  | .one => [true]
  | .two => [false,true,true]
  | .three => [true,true,true]
  | .d0 xs => [false,false,false]++enc xs
  | .d1 xs => [true,false,false]++enc xs
  | .d2 xs => [false,true,true]++enc xs
  | .d3 xs => [true,true,true]++enc xs

def inc : Digits → Digits
  | .nil => .one
  | .one => .two
  | .two => .three
  | .three => .d0 .one
  | .d0 xs => .d1 xs
  | .d1 xs => .d2 xs
  | .d2 xs => .d3 xs
  | .d3 xs => .d0 (inc xs)

theorem z_add (n m : Nat) (R : List Bool) : Z (n+m)++R = Z n++(Z m++R) := by
  induction n with
  | zero => simp [Z,rep]
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega]
    change false::(Z (n+m)++R) = false::(Z n++(Z m++R))
    rw [ih]

theorem step_carry (c : Nat) (xs : Digits) :
    Live (B c (enc xs)) (A (Z (3*c)++enc (inc xs))) := by
  induction xs generalizing c with
  | nil => exact low_empty c
  | one =>
    have h := low_one_end c
    rw [z_add] at h
    simpa only [A,enc,inc,List.cons_append,List.nil_append,show Z 2=[false,false] by rfl,z_snoc] using h
  | two => exact low_zero c [true,true]
  | three =>
    have h := live_join (live_run (by omega) (carry c [])) (low_empty (c+1))
    rw [show 3*(c+1)+1=3*c+4 by omega,z_add] at h
    simpa only [A,enc,inc,List.cons_append,List.nil_append,show Z 4=[false,false,false,false] by rfl,z_snoc] using h
  | d0 xs => exact low_zero c (false::false::enc xs)
  | d1 xs =>
    have h := low_one c (enc xs)
    rw [z_add] at h
    simpa only [A,enc,inc,List.cons_append,List.nil_append,show Z 2=[false,false] by rfl,z_snoc] using h
  | d2 xs => exact low_zero c (true::true::enc xs)
  | d3 xs ih =>
    have h := live_join (live_run (by omega) (carry c (enc xs))) (ih (c+1))
    simp only [show 3*(c+1)=3*c+3 by omega,z_add] at h
    exact h

theorem step (xs : Digits) : Live (A (enc xs)) (A (enc (inc xs))) :=
  live_join (live_run (by omega) (begin (enc xs))) (step_carry 0 xs)

theorem entry : run0 table 40 ⟨0,[],[]⟩ = some (A (enc .one)) := by rfl

theorem arbitrary (n : Nat) : ∃ t xs, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (A (enc xs)) := by
  induction n with
  | zero => exact ⟨40,.one,by omega,entry⟩
  | succ n ih =>
    obtain ⟨t,xs,ht,h⟩ := ih
    obtain ⟨u,hu,g⟩ := step xs
    exact ⟨t+u,inc xs,by omega,join0 h g⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,xs,ht,h⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (A (enc xs)) := (run_project table t start).trans h
  cases he : Agent50Zipper.zrun table t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound table m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl
#print axioms step_carry
#print axioms never
end BB6.Agent29D122LeftQuad
