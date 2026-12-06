import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E01LF658
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def D0 : List Bool := [true,true,true,false]
def D1 : List Bool := [false,true,true,false]
def D2 : List Bool := [true,false,false,false]
def D3 : List Bool := [false,false,false,false]
def D4 : List Bool := [true,true,true,true]
def D5 : List Bool := [false,true,true,true]
def D6 : List Bool := [true,false,false,true]
def D7 : List Bool := [false,false,false,true]
def M : List Bool := [false,true,true,true]
def A (L R : List Bool) : Z0 := ⟨0,R.headD false::L,R.tail⟩
def ret (L R : List Bool) : Z0 := ⟨4,L,R⟩
def home (R : List Bool) : Z0 := A [false,false] R

theorem inc0 (L R : List Bool) : run0 table 1 (A L (D0++R)) = some (ret L (D1++R)) := by rfl
theorem inc1 (L R : List Bool) : run0 table 7 (A L (D1++R)) = some (ret L (D2++R)) := by rfl
theorem inc2 (L R : List Bool) : run0 table 1 (A L (D2++R)) = some (ret L (D3++R)) := by rfl
theorem inc3 (L R : List Bool) : run0 table 7 (A L (D3++R)) = some (ret L (D5++R)) := by rfl
theorem inc4 (L R : List Bool) : run0 table 1 (A L (D4++R)) = some (ret L (D5++R)) := by rfl
theorem inc5 (L R : List Bool) : run0 table 7 (A L (D5++R)) = some (ret L (D6++R)) := by rfl
theorem inc6 (L R : List Bool) : run0 table 1 (A L (D6++R)) = some (ret L (D7++R)) := by rfl
theorem carry (L R : List Bool) : run0 table 6 (A L (D7++R)) = some (A (M++L) R) := by cases R <;> rfl
theorem endEmpty (L : List Bool) : run0 table 7 (A L []) = some (ret L D5) := by rfl
theorem pop (L R : List Bool) : run0 table 6 (ret (M++L) R) = some (ret L (D0++R)) := by rfl
theorem finish (R : List Bool) : run0 table 3 (ret [false,false] R) = some (home R) := by cases R <;> rfl

inductive Digits : List Bool → Prop where
  | nil : Digits []
  | d0 {R} : Digits R → Digits (D0++R)
  | d1 {R} : Digits R → Digits (D1++R)
  | d2 {R} : Digits R → Digits (D2++R)
  | d3 {R} : Digits R → Digits (D3++R)
  | d4 {R} : Digits R → Digits (D4++R)
  | d5 {R} : Digits R → Digits (D5++R)
  | d6 {R} : Digits R → Digits (D6++R)
  | d7 {R} : Digits R → Digits (D7++R)

theorem increment {R} (h : Digits R) (L : List Bool) :
    ∃ t S, 0<t ∧ Digits S ∧ run0 table t (A L R) = some (ret L S) := by
  induction h generalizing L with
  | nil => exact ⟨7,D5,by decide,Digits.d5 Digits.nil,endEmpty L⟩
  | @d0 R h ih => exact ⟨1,_,by decide,Digits.d1 h,inc0 L R⟩
  | @d1 R h ih => exact ⟨7,_,by decide,Digits.d2 h,inc1 L R⟩
  | @d2 R h ih => exact ⟨1,_,by decide,Digits.d3 h,inc2 L R⟩
  | @d3 R h ih => exact ⟨7,_,by decide,Digits.d5 h,inc3 L R⟩
  | @d4 R h ih => exact ⟨1,_,by decide,Digits.d5 h,inc4 L R⟩
  | @d5 R h ih => exact ⟨7,_,by decide,Digits.d6 h,inc5 L R⟩
  | @d6 R h ih => exact ⟨1,_,by decide,Digits.d7 h,inc6 L R⟩
  | @d7 R h ih =>
    obtain ⟨t,S,ht,hS,hs⟩ := ih (M++L)
    exact ⟨6+t+6,_,by omega,Digits.d0 hS,join0 (join0 (carry L R) hs) (pop L S)⟩

theorem stepGood {R} (h : Digits R) : ∃ t S, 0<t ∧ Digits S ∧ run0 table t (home R) = some (home S) := by
  obtain ⟨t,S,ht,hS,hs⟩ := increment h [false,false]
  exact ⟨t+3,S,by omega,hS,join0 hs (finish S)⟩

theorem entry : run0 table 10 ⟨0,[],[]⟩ = some (home D5) := by rfl

theorem arbitrary (k : Nat) : ∃ t R, k≤t ∧ Digits R ∧ run0 table t ⟨0,[],[]⟩ = some (home R) := by
  induction k with
  | zero => exact ⟨10,D5,by decide,Digits.d5 Digits.nil,entry⟩
  | succ k ih =>
    obtain ⟨t,R,ht,hR,hr⟩ := ih
    obtain ⟨u,S,hu,hS,hs⟩ := stepGood hR
    exact ⟨t+u,S,by omega,hS,join0 hr hs⟩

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

#print axioms increment
#print axioms arbitrary
#print axioms never
end BB6.Agent19Raw40.E01LF658
