import SweepPumping
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw40.E00RA2482
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def P : List Bool := [false,false,false,true]
def O : List Bool := [true,true,true,true,true]
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def home (R : List Bool) : Z0 := cfg 0 [false] (P++R)

inductive Digit where
  | d0 -- 11110
  | d1 -- 11111
  | d2 -- 01110
  | d3 -- 01111
  | d4 -- 10110
  | d5 -- 10111
  | d6 -- 00110
  | d7 -- 00111
  | d8 -- 11000
  | d9 -- 11001
  | d10 -- 01000
  | d11 -- 01001
  | d12 -- 10000
  | d13 -- 10001
  | d14 -- 00000
  | d15 -- 00001
  deriving DecidableEq

def code : Digit → List Bool
  | .d0 => [true,true,true,true,false]
  | .d1 => [true,true,true,true,true]
  | .d2 => [false,true,true,true,false]
  | .d3 => [false,true,true,true,true]
  | .d4 => [true,false,true,true,false]
  | .d5 => [true,false,true,true,true]
  | .d6 => [false,false,true,true,false]
  | .d7 => [false,false,true,true,true]
  | .d8 => [true,true,false,false,false]
  | .d9 => [true,true,false,false,true]
  | .d10 => [false,true,false,false,false]
  | .d11 => [false,true,false,false,true]
  | .d12 => [true,false,false,false,false]
  | .d13 => [true,false,false,false,true]
  | .d14 => [false,false,false,false,false]
  | .d15 => [false,false,false,false,true]

def enc : List Digit → List Bool
  | [] => []
  | d::ds => code d ++ enc ds

theorem enc_append (a b : List Digit) : enc (a++b) = enc a++enc b := by
  induction a with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append,enc,ih,List.append_assoc]

theorem enc_repO (n : Nat) : enc (List.replicate n Digit.d1) = rep O n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change code Digit.d1 ++ enc (List.replicate n Digit.d1) = O++rep O n
    rw [ih]
    rfl

structure Info where
  b : Nat
  l : List Bool
  r : List Bool
  u : Digit
  v : Digit
  s : Digit
  c : Nat

def info : Digit → Info
  | .d0 => ⟨8,[true,true,true],[false,false,true,true,true,false],.d0,.d2,.d2,38⟩
  | .d1 => ⟨8,[true,true,true],[false,false,true,true,true,true],.d0,.d3,.d3,38⟩
  | .d2 => ⟨8,[true,true,true,true,true],[false,true,true,false],.d1,.d4,.d4,24⟩
  | .d3 => ⟨8,[true,true,true,true,true],[false,true,true,true],.d1,.d5,.d5,24⟩
  | .d4 => ⟨8,[true,true,true],[false,false,false,true,true,false],.d0,.d6,.d6,38⟩
  | .d5 => ⟨8,[true,true,true],[false,false,false,true,true,true],.d0,.d7,.d7,38⟩
  | .d6 => ⟨11,[true,true,true,true,true,true],[false,false,false],.d1,.d8,.d8,28⟩
  | .d7 => ⟨11,[true,true,true,true,true,true],[false,false,true],.d1,.d9,.d9,28⟩
  | .d8 => ⟨8,[true,true,true],[false,false,true,false,false,false],.d0,.d10,.d10,38⟩
  | .d9 => ⟨8,[true,true,true],[false,false,true,false,false,true],.d0,.d11,.d11,38⟩
  | .d10 => ⟨8,[true,true,true,true,true],[false,false,false,false],.d1,.d12,.d12,24⟩
  | .d11 => ⟨8,[true,true,true,true,true],[false,false,false,true],.d1,.d13,.d13,24⟩
  | .d12 => ⟨8,[true,true,true],[false,false,false,false,false,false],.d0,.d14,.d14,38⟩
  | .d13 => ⟨8,[true,true,true],[false,false,false,false,false,true],.d0,.d15,.d15,38⟩
  | .d14 => ⟨14,[true,true,true,true,true],[false,true,true,true],.d1,.d5,.d5,30⟩
  | .d15 => ⟨14,[true,true,true,true,true],[false,true,true,true],.d1,.d5,.d5,30⟩

theorem entry : run0 table 16 ⟨0,[],[]⟩ = some (home []) := rfl

theorem carryOne (L R : List Bool) :
    run0 table 7 (cfg 0 L (P++code Digit.d15++R)) =
      some (cfg 0 (O++L) (P++R)) := rfl

theorem body (d : Digit) (hd : d ≠ Digit.d15) (L R : List Bool) :
    run0 table (info d).b (cfg 0 L (P++code d++R)) =
      some ⟨4,(info d).l++L,(info d).r++R⟩ := by
  cases d <;> first | rfl | exact (hd rfl).elim

theorem bodyNil (L : List Bool) :
    run0 table 14 (cfg 0 L P) =
      some ⟨4,(info Digit.d14).l++L,(info Digit.d14).r⟩ := rfl

theorem direct (d : Digit) (hd : d ≠ Digit.d15) (R : List Bool) :
    run0 table (info d).c (home (code d++R)) = some (home (code (info d).s++R)) := by
  cases d <;> first | rfl | exact (hd rfl).elim

theorem directNil :
    run0 table 30 (home []) = some (home (code Digit.d5)) := rfl

theorem drainLocal (d : Digit) (L R : List Bool) :
    run0 table (info d).l.length ⟨4,(info d).l++L,(info d).r++R⟩ =
      some ⟨4,L,(info d).l++(info d).r++R⟩ := by
  cases d <;> rfl

theorem drainO (L R : List Bool) :
    run0 table 5 ⟨4,O++L,R⟩ = some ⟨4,L,O++R⟩ := rfl

theorem finish (R : List Bool) :
    run0 table 1 ⟨4,[false],R⟩ = some (cfg 0 [false] R) := by
  cases R <;> rfl

theorem reset (R : List Bool) :
    run0 table 10 (cfg 0 [false] ([true,true,true,true]++R)) =
      some (home R) := rfl

theorem one_comm (n : Nat) : [true]++rep O n = rep O n++[true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [true]++(O++rep O n) = (O++rep O n)++[true]
    calc
      _ = O++([true]++rep O n) := rfl
      _ = O++(rep O n++[true]) := by rw [ih]
      _ = _ := by rw [List.append_assoc]

theorem pair (d : Digit) :
    [true]++(info d).l++(info d).r = code (info d).u++code (info d).v := by
  cases d <;> rfl

/-- Nonempty left carry bank: the global E sweep and the four-bit reset. -/
theorem returnE (d : Digit) (n : Nat) (R : List Bool) :
    run0 table ((info d).l.length+5*(n+1)+1+10)
      ⟨4,(info d).l++(rep O (n+1)++[false]),(info d).r++R⟩ =
      some (home (rep O n++code (info d).u++code (info d).v++R)) := by
  have h1 := drainLocal d (rep O (n+1)++[false]) R
  have h2 := sweepL table 4 [] [] O O 5 drainO (n+1) [false] ((info d).l++(info d).r++R)
  simp only [List.nil_append] at h2
  have H := join0 h1 h2
  have h3 := finish (rep O (n+1)++((info d).l++(info d).r++R))
  have HH := join0 H h3
  have HH' : run0 table ((info d).l.length+5*(n+1)+1)
      ⟨4,(info d).l++(rep O (n+1)++[false]),(info d).r++R⟩ =
      some (cfg 0 [false] ([true,true,true,true]++([true]++rep O n++(info d).l++(info d).r++R))) := by
    simpa only [rep,O,List.append_assoc] using HH
  have HHH := join0 HH' (reset ([true]++rep O n++(info d).l++(info d).r++R))
  have hw : [true]++rep O n++(info d).l++(info d).r++R =
      rep O n++code (info d).u++code (info d).v++R := by
    calc
      _ = ([true]++rep O n)++((info d).l++(info d).r++R) := by simp only [List.append_assoc]
      _ = (rep O n++[true])++((info d).l++(info d).r++R) := by rw [one_comm]
      _ = rep O n++(([true]++(info d).l++(info d).r)++R) := by simp only [List.append_assoc]
      _ = _ := by rw [pair]; simp only [List.append_assoc]
  simpa only [hw] using HHH

def scan (k : Nat) (ds : List Digit) : Z0 :=
  cfg 0 (rep O k++[false]) (P++enc ds)

theorem next (ds : List Digit) (k : Nat) :
    ∃ t es, 0<t ∧ run0 table t (scan k ds) = some (home (enc es)) := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨30,[Digit.d5],by decide,by simpa only [scan,home,enc,rep,List.nil_append,List.append_nil] using directNil⟩
    | succ n =>
      have H := join0 (bodyNil (rep O (n+1)++[false])) (by
        simpa only [List.append_nil] using returnE Digit.d14 n [])
      refine ⟨_,List.replicate n Digit.d1++[Digit.d1,Digit.d5],by omega,?_⟩
      simpa only [scan,enc,enc_append,enc_repO,List.append_assoc,List.append_nil] using H
  | cons d ds ih =>
    by_cases hd : d = Digit.d15
    · subst d
      obtain ⟨t,es,ht,h2⟩ := ih (k+1)
      have h1 : run0 table 7 (scan k (Digit.d15::ds)) = some (scan (k+1) ds) := by
        simpa only [scan,enc,rep,List.append_assoc] using carryOne (rep O k++[false]) (enc ds)
      exact ⟨7+t,es,by omega,join0 h1 h2⟩
    · cases k with
      | zero =>
        refine ⟨(info d).c,(info d).s::ds,?_,?_⟩
        · cases d <;> decide
        · simpa only [scan,home,enc,rep,List.nil_append] using direct d hd (enc ds)
      | succ n =>
        have H := join0 (body d hd (rep O (n+1)++[false]) (enc ds)) (returnE d n (enc ds))
        refine ⟨_,List.replicate n Digit.d1++((info d).u::(info d).v::ds),by omega,?_⟩
        simpa only [scan,enc,enc_append,enc_repO,List.append_assoc] using H

theorem live (k : Nat) :
    ∃ t ds, k≤t ∧ run0 table t ⟨0,[],[]⟩ = some (home (enc ds)) := by
  induction k with
  | zero => exact ⟨16,[],by decide,entry⟩
  | succ k ih =>
    obtain ⟨t,ds,ht,hr⟩ := ih
    obtain ⟨u,es,hu,h2⟩ := next ds 0
    have h2' : run0 table u (home (enc ds)) = some (home (enc es)) := by
      simpa only [scan,home,rep,List.nil_append] using h2
    exact ⟨t+u,es,by omega,join0 hr h2'⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,ds,ht,hr⟩ := live n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home (enc ds)) :=
    (run_project table t start).trans hr
  cases he : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [he] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases hh : run m n blank with
    | none => simp [hh] at H
    | some z => rfl

#print axioms never
end BB6.Agent19Raw40.E00RA2482
