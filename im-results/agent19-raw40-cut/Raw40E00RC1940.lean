import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RC1940
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨true,true,1⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none
abbrev I : List Bool := [true,true,true]
abbrev Z : List Bool := [false,false,false]
abbrev O : List Bool := [false,false,true]
inductive Digits : List Bool → Prop where
  | nil : Digits [true]
  | zero {R} : Digits R → Digits (Z++R)
  | one {R} : Digits R → Digits (O++R)
def home (R : List Bool) : Z0 := ⟨0,[false,false],[true,true]++R⟩
def scan (n : Nat) (R : List Bool) : Z0 :=
  ⟨1,R.headD false::(I++rep I n++[false]),R.tail⟩
theorem entry : run0 table 10 ⟨0,[],[]⟩ = some (home [true]) := by rfl
theorem startScan (R : List Bool) : run0 table 3 (home R) = some (scan 0 R) := by cases R <;> rfl
theorem carry (n : Nat) (R : List Bool) :
    run0 table 5 (scan n (O++R)) = some (scan (n+1) R) := by
  cases R <;> rfl
theorem digitZero (n : Nat) (R : List Bool) :
    run0 table 5 (scan n (Z++R)) = some ⟨0,I++rep I n++[false],I++R⟩ := by rfl
theorem overflow (n : Nat) : run0 table 6 (scan n [true]) =
    some ⟨0,true::(I++rep I n++[false]),I⟩ := by rfl
theorem initZero (L R : List Bool) :
    run0 table 14 ⟨0,I++L,I++R⟩ = some ⟨0,true::L,[true,true]++O++R⟩ := by rfl
theorem initOverflow (L : List Bool) :
    run0 table 21 ⟨0,true::(I++L),I⟩ = some ⟨0,true::L,[true,true]++Z++[true]⟩ := by rfl
theorem drainOne (L R : List Bool) :
    run0 table 21 ⟨0,[true]++I++L,[true,true]++R⟩ =
    some ⟨0,[true]++L,[true,true]++Z++R⟩ := by rfl
theorem reset (R : List Bool) :
    run0 table 4 ⟨0,[true,false],[true,true]++R⟩ = some (home R) := by rfl
theorem drain (n : Nat) (R : List Bool) :
    run0 table (21*n+4) ⟨0,[true]++rep I n++[false],[true,true]++R⟩ =
    some (home (rep Z n++R)) := by
  have h := sweepL table 0 [true] [true,true] I Z 21 drainOne n [false] R
  exact join0 h (reset (rep Z n++R))
theorem zeros {R : List Bool} (h : Digits R) (n : Nat) : Digits (rep Z n++R) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [rep,List.append_assoc] using Digits.zero ih
theorem resume (n : Nat) {R : List Bool} (h : Digits R) :
    ∃ t S, 0<t ∧ Digits S ∧ run0 table t (scan n R) = some (home S) := by
  induction h generalizing n with
  | nil =>
    have h1 := overflow n
    have h2 := initOverflow (rep I n++[false])
    have h3 := join0 h1 h2
    have h4 := drain n (Z++[true])
    exact ⟨_,_,by omega,zeros (Digits.zero Digits.nil) n,join0 h3 h4⟩
  | @zero R h ih =>
    have h1 := digitZero n R
    have h2 := initZero (rep I n++[false]) R
    have h3 := join0 h1 h2
    have h4 := drain n (O++R)
    exact ⟨_,_,by omega,zeros (Digits.one h) n,join0 h3 h4⟩
  | @one R h ih =>
    obtain ⟨t,S,ht,hS,hs⟩ := ih (n+1)
    exact ⟨5+t,S,by omega,hS,join0 (carry n R) hs⟩
theorem arbitrary (k : Nat) : ∃ t R, k≤t ∧ Digits R ∧ run0 table t ⟨0,[],[]⟩ = some (home R) := by
  induction k with
  | zero => exact ⟨10,[true],by omega,Digits.nil,entry⟩
  | succ k ih =>
    obtain ⟨t,R,ht,hR,hr⟩ := ih
    obtain ⟨u,S,hu,hS,hs⟩ := resume 0 hR
    exact ⟨t+(3+u),S,by omega,hS,join0 hr (join0 (startScan R) hs)⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,_,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home R) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms arbitrary
#print axioms never
end BB6.Agent19Raw40.E00RC1940
