import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw40.E00LA1587
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,true,3⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

def P : List Bool := [false,false,true,true]
def Q : List Bool := [false,true,true,true]
def I : List Bool := [true,false,true,true,true]
def D0 : List Bool := [false,false,false,false]
def D1 : List Bool := [true,true,true,false]
def D2 : List Bool := [false,false,false,true]
def D3 : List Bool := [true,true,true,true]
def pair : List Bool := [true,false]
def zz : List Bool := [false,false]
def scan (L R : List Bool) : Z0 := ⟨1,R.headD false::L,R.tail⟩
def home (n : Nat) (R : List Bool) : Z0 := ⟨0,[],rep P (n+1)++R⟩

theorem setup (R : List Bool) :
    run0 table 4 ⟨0,[],P++R⟩ = some ⟨0,[false,true,true],[true,true]++R⟩ := by rfl
theorem forwardOne (L R : List Bool) :
    run0 table 6 ⟨0,[false,true,true]++L,[true,true]++P++R⟩ =
      some ⟨0,[false,true,true]++Q++L,[true,true]++R⟩ := by rfl
theorem begin (L R : List Bool) :
    run0 table 3 ⟨0,[false,true,true]++L,[true,true]++R⟩ = some (scan (I++L) R) := by cases R <;> rfl
theorem prepare (n : Nat) (R : List Bool) :
    run0 table (4+6*n+3) (home n R) = some (scan (I++rep Q n) R) := by
  have h1 := setup (rep P n++R)
  have h2 := sweepR table 0 [false,true,true] [true,true] P Q 6 forwardOne n [] R
  simp only [List.append_nil] at h2
  have h3 := join0 (join0 h1 h2) (begin (rep Q n) R)
  simpa only [home,rep,List.append_assoc] using h3

theorem carryPair (L R : List Bool) :
    run0 table 2 (scan L ([true,true]++R)) = some (scan (pair++L) R) := by cases R <;> rfl
theorem stopOne (L R : List Bool) :
    run0 table 3 (scan L ([true,false]++R)) = some ⟨0,L,[false,true]++R⟩ := by rfl
theorem stopShort (L : List Bool) :
    run0 table 3 (scan L [true]) = some ⟨0,L,[false,true]⟩ := by rfl
theorem stopZero (L R : List Bool) :
    run0 table 5 (scan L ([false,false,false]++R)) = some ⟨0,L,[true,true,true]++R⟩ := by rfl
theorem stopNil (L : List Bool) :
    run0 table 5 (scan L []) = some ⟨0,L,[true,true,true]⟩ := by rfl
theorem drainPair (L R : List Bool) :
    run0 table 2 ⟨0,pair++L,R⟩ = some ⟨0,L,zz++R⟩ := by rfl

inductive Digits : List Bool → Prop where
  | nil : Digits []
  | short : Digits [true,true,true]
  | d0 {R} : Digits R → Digits (D0++R)
  | d1 {R} : Digits R → Digits (D1++R)
  | d2 {R} : Digits R → Digits (D2++R)
  | d3 {R} : Digits R → Digits (D3++R)

theorem carryDigits {R} (h : Digits R) (L : List Bool) :
    ∃ t S, 0<t ∧ Digits S ∧ run0 table t (scan L R) = some ⟨0,L,S⟩ := by
  induction h generalizing L with
  | nil => exact ⟨5,_,by decide,Digits.short,stopNil L⟩
  | short =>
    have h1 := carryPair L [true]
    have h2 := stopShort (pair++L)
    have h3 := drainPair L [false,true]
    exact ⟨7,D2,by decide,Digits.d2 Digits.nil,join0 (join0 h1 h2) h3⟩
  | @d0 R h ih =>
    exact ⟨5,D1++R,by decide,Digits.d1 h,stopZero L (false::R)⟩
  | @d1 R h ih =>
    have h1 := carryPair L ([true,false]++R)
    have h2 := stopOne (pair++L) R
    have h3 := drainPair L ([false,true]++R)
    exact ⟨7,D2++R,by decide,Digits.d2 h,join0 (join0 h1 h2) h3⟩
  | @d2 R h ih =>
    exact ⟨5,D3++R,by decide,Digits.d3 h,stopZero L (true::R)⟩
  | @d3 R h ih =>
    have h1 := carryPair L ([true,true]++R)
    have h2 := carryPair (pair++L) R
    obtain ⟨t,S,ht,hS,h3⟩ := ih (pair++(pair++L))
    have h4 := drainPair (pair++L) S
    have h5 := drainPair L (zz++S)
    exact ⟨2+2+t+2+2,D0++S,by omega,Digits.d0 hS,join0 (join0 (join0 (join0 h1 h2) h3) h4) h5⟩

theorem backOne (L R : List Bool) :
    run0 table 6 ⟨0,[true,true,true]++Q++L,R⟩ = some ⟨0,[true,true,true]++L,P++R⟩ := by rfl
theorem finish (R : List Bool) :
    run0 table 6 ⟨0,[true,true,true],R⟩ = some ⟨0,[],P++R⟩ := by rfl
theorem restore (n : Nat) (R : List Bool) :
    run0 table (2+6*n+6) ⟨0,I++rep Q n,R⟩ = some (home n (zz++R)) := by
  have h1 := drainPair ([true,true,true]++rep Q n) R
  have h2 := sweepL table 0 [true,true,true] [] Q P 6 backOne n [] (zz++R)
  simp only [List.nil_append,List.append_nil] at h2
  have h3 := join0 (join0 h1 h2) (finish (rep P n++(zz++R)))
  simpa only [home,rep,I,pair,List.append_assoc,List.cons_append,List.nil_append] using h3

theorem homeGrow (n : Nat) (R : List Bool) : home n (P++R) = home (n+1) R := by
  unfold home
  rw [← List.append_assoc,rep_snoc]
  rfl

inductive GoodTail : List Bool → Prop where
  | short : GoodTail [true]
  | odd0 {R} : Digits R → GoodTail ([true,false]++R)
  | odd1 {R} : Digits R → GoodTail ([true,true]++R)
  | even0 {R} : Digits R → GoodTail (D0++R)
  | even2 {R} : Digits R → GoodTail (D2++R)

theorem stepGood (n : Nat) {R} (h : GoodTail R) :
    ∃ t n' S, 0<t ∧ GoodTail S ∧ run0 table t (home n R) = some (home n' S) := by
  have h1 := prepare n R
  cases h with
  | short =>
    have h2 := stopShort (I++rep Q n)
    have h3 := restore n [false,true]
    exact ⟨_,n,D2,by omega,GoodTail.even2 Digits.nil,join0 (join0 h1 h2) h3⟩
  | @odd0 R h =>
    have h2 := stopOne (I++rep Q n) R
    have h3 := restore n ([false,true]++R)
    exact ⟨_,n,D2++R,by omega,GoodTail.even2 h,join0 (join0 h1 h2) h3⟩
  | @odd1 R h =>
    have h2 := carryPair (I++rep Q n) R
    obtain ⟨t,S,ht,hS,h3⟩ := carryDigits h (pair++(I++rep Q n))
    have h4 := drainPair (I++rep Q n) S
    have h5 := restore n (zz++S)
    exact ⟨_,n,D0++S,by omega,GoodTail.even0 hS,join0 (join0 (join0 (join0 h1 h2) h3) h4) h5⟩
  | @even0 R h =>
    have h2 := stopZero (I++rep Q n) (false::R)
    have h3 := restore n (D1++R)
    have h4 := join0 (join0 h1 h2) h3
    change run0 table _ _ = some (home n (P++([true,false]++R))) at h4
    rw [homeGrow] at h4
    exact ⟨_,n+1,[true,false]++R,by omega,GoodTail.odd0 h,h4⟩
  | @even2 R h =>
    have h2 := stopZero (I++rep Q n) (true::R)
    have h3 := restore n (D3++R)
    have h4 := join0 (join0 h1 h2) h3
    change run0 table _ _ = some (home n (P++([true,true]++R))) at h4
    rw [homeGrow] at h4
    exact ⟨_,n+1,[true,true]++R,by omega,GoodTail.odd1 h,h4⟩

theorem entry : run0 table 8 ⟨0,[],[]⟩ = some (home 0 [true]) := by rfl

theorem arbitrary (k : Nat) :
    ∃ t n R, k≤t ∧ GoodTail R ∧ run0 table t ⟨0,[],[]⟩ = some (home n R) := by
  induction k with
  | zero => exact ⟨8,0,[true],by decide,GoodTail.short,entry⟩
  | succ k ih =>
    obtain ⟨t,n,R,ht,hR,hr⟩ := ih
    obtain ⟨u,n',S,hu,hS,hs⟩ := stepGood n hR
    exact ⟨t+u,n',S,by omega,hS,join0 hr hs⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,R,ht,_,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home k R) :=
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

#print axioms carryDigits
#print axioms stepGood
#print axioms never
end BB6.Agent19Raw40.E00LA1587
