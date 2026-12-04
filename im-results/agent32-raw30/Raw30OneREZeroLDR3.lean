import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLDR3
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨false,false,3⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none
def Z (n : Nat) : List Bool := rep [false] n
def O (n : Nat) : List Bool := rep [true] n
def E (b : Bool) (m : Nat) (R : List Bool) : Z0 := ⟨4,b::(O m++[false]),R⟩
inductive Lang : List Bool → Prop
  | zeros (n : Nat) : Lang (Z n)
  | three (n : Nat) {R : List Bool} : Lang R → Lang (Z (3+5*n) ++ true::false::R)
  | four (n : Nat) {R : List Bool} : Lang R → Lang (Z (4+5*n) ++ true::R)
theorem zsucc (n : Nat) : Z (n+1)=false::Z n := rfl
theorem osucc (n : Nat) : O (n+1)=true::O n := rfl
theorem zadd (a b : Nat) : Z (a+b)=Z a++Z b := by
  induction a with
  | zero => simp [Z,rep]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,zsucc,ih,zsucc]
    rfl
theorem lang_head {R : List Bool} (h : Lang R) : R.headD false = false := by
  cases h with
  | zeros n => cases n <;> rfl
  | three n h => rw [show 3+5*n=(2+5*n)+1 by omega]; rfl
  | four n h => rw [show 4+5*n=(3+5*n)+1 by omega]; rfl
theorem lang_tail {R : List Bool} (h : Lang R) : Lang (false::R.tail) := by
  cases R with
  | nil => exact Lang.zeros 1
  | cons a R =>
    have hh := lang_head h
    change a=false at hh
    subst a
    exact h
theorem fsweep (n : Nat) (R : List Bool) :
    run0 table n ⟨5,O n++[false],R⟩ = some ⟨5,[false],Z n++R⟩ := by
  have H := sweepL table 5 [] [] [true] [false] 1 (by intro L R; rfl) n [false] R
  simpa only [Nat.one_mul,List.nil_append,O,Z] using H

theorem reset (k : Nat) (R : List Bool) :
    run0 table (k+6) (E false (k+4) R) = some ⟨0,[false,false],Z (k+2)++true::false::R⟩ := by
  have h1 : run0 table 2 (E false (k+4) R) =
      some ⟨5,O (k+3)++[false],true::false::R⟩ := rfl
  have h2 := fsweep (k+3) (true::false::R)
  have h3 : run0 table 1 ⟨5,[false],Z (k+3)++true::false::R⟩ =
      some ⟨0,[false,false],Z (k+2)++true::false::R⟩ := rfl
  have H := join0 (join0 h1 h2) h3
  simpa only [show 2+(k+3)+1=k+6 by omega] using H

theorem low4 (R : List Bool) :
    run0 table 17 (E false 4 R) = some (E (R.headD false) 5 R.tail) := by
  have h : run0 table 11 ⟨0,[false,false],Z 2++true::false::R⟩ =
      some (E (R.headD false) 5 R.tail) := rfl
  exact join0 (reset 0 R) h
theorem low5 (R : List Bool) :
    run0 table 13 (E false 5 R) = some (E true 4 (false::R)) := by
  have h : run0 table 6 ⟨0,[false,false],Z 3++true::false::R⟩ =
      some (E true 4 (false::R)) := rfl
  exact join0 (reset 1 R) h
theorem high (k : Nat) (R : List Bool) :
    run0 table (k+16) (E false (k+8) R) = some (E false 4 (Z (k+2)++true::false::R)) := by
  have h : run0 table 6 ⟨0,[false,false],Z (k+6)++true::false::R⟩ =
      some (E false 4 (Z (k+2)++true::false::R)) := rfl
  have H := join0 (reset (k+4) R) h
  simpa only [show k+4+6+6=k+16 by omega] using H

theorem scan5 (m : Nat) (R : List Bool) :
    run0 table 7 (E true m (Z 5++R)) = some (E false (m+5) R) := rfl
theorem scan3 (m : Nat) (R : List Bool) :
    run0 table 12 (E true m (Z 3++true::false::R)) =
      some (E (R.headD false) (m+6) R.tail) := rfl
theorem scan4 (m : Nat) (R : List Bool) :
    run0 table 7 (E true m (Z 4++true::R)) = some (E true (m+5) R) := rfl
theorem scanTail (m n : Nat) :
    run0 table 7 (E true m (Z n)) = some (E false (m+5) (Z (n-5))) := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n with
          | zero => rfl
          | succ n =>
            have H := scan5 m (Z n)
            rw [← zadd] at H
            simpa only [show 5+n=n+1+1+1+1+1 by omega,show n+1+1+1+1+1-5=n by omega] using H

inductive Shape : Z0 → Prop
  | a (k : Nat) (R : List Bool) : Lang R → Shape (E false (4+5*k) R)
  | b (k : Nat) (R : List Bool) : Lang (false::R) → Shape (E false (5+5*k) R)
  | c (k : Nat) (R : List Bool) : Lang R → Shape (E true (4+5*k) R)

theorem next {z : Z0} (hz : Shape z) :
    ∃ t z', 0<t ∧ run0 table t z = some z' ∧ Shape z' := by
  cases hz with
  | a k R h =>
    cases k with
    | zero =>
      have H := low4 R
      rw [lang_head h] at H
      exact ⟨17,_,by decide,H,Shape.b 0 R.tail (lang_tail h)⟩
    | succ k =>
      have H := high (1+5*k) R
      rw [show 1+5*k+8=4+5*(k+1) by omega,show 1+5*k+2=3+5*k by omega] at H
      exact ⟨_,_,by omega,H,Shape.a 0 _ (Lang.three k h)⟩
  | b k R h =>
    cases k with
    | zero => exact ⟨13,_,by decide,low5 R,Shape.c 0 _ h⟩
    | succ k =>
      have H := high (2+5*k) R
      rw [show 2+5*k+8=5+5*(k+1) by omega,show 2+5*k+2=4+5*k by omega] at H
      exact ⟨_,_,by omega,H,Shape.a 0 _ (Lang.four k h)⟩
  | c k R h =>
    cases h with
    | zeros n =>
      have H := scanTail (4+5*k) n
      rw [show 4+5*k+5=4+5*(k+1) by omega] at H
      exact ⟨7,_,by decide,H,Shape.a (k+1) _ (Lang.zeros _)⟩
    | @three n R h =>
      cases n with
      | zero =>
        have H := scan3 (4+5*k) R
        rw [lang_head h,show 4+5*k+6=5+5*(k+1) by omega] at H
        exact ⟨12,_,by decide,H,Shape.b (k+1) _ (lang_tail h)⟩
      | succ n =>
        have H := scan5 (4+5*k) (Z (3+5*n)++true::false::R)
        rw [← List.append_assoc,← zadd,show 5+(3+5*n)=3+5*(n+1) by omega,
          show 4+5*k+5=4+5*(k+1) by omega] at H
        exact ⟨7,_,by decide,H,Shape.a (k+1) _ (Lang.three n h)⟩
    | @four n R h =>
      cases n with
      | zero =>
        have H := scan4 (4+5*k) R
        rw [show 4+5*k+5=4+5*(k+1) by omega] at H
        exact ⟨7,_,by decide,H,Shape.c (k+1) _ h⟩
      | succ n =>
        have H := scan5 (4+5*k) (Z (4+5*n)++true::R)
        rw [← List.append_assoc,← zadd,show 5+(4+5*n)=4+5*(n+1) by omega,
          show 4+5*k+5=4+5*(k+1) by omega] at H
        exact ⟨7,_,by decide,H,Shape.a (k+1) _ (Lang.four n h)⟩

theorem seed : run0 table 23 ⟨0,[],[]⟩ = some (E false 5 []) := rfl
theorem prefixes (n : Nat) :
    ∃ t z, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Shape z := by
  induction n with
  | zero => exact ⟨23,_,by omega,seed,Shape.b 0 [] (Lang.zeros 1)⟩
  | succ n ih =>
    obtain ⟨t,z,ht,hr,hg⟩ := ih
    obtain ⟨s,z',hs,hr',hg'⟩ := next hg
    exact ⟨t+s,z',by omega,join0 hr hr',hg'⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro a
  obtain ⟨t,z,ha,hr,_⟩ := prefixes a
  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map project = some z :=
    (run_project table t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun table t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent32Raw30OneREZeroLDR3
