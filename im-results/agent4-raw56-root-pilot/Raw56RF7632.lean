import SweepPumping

namespace BB6.Agent4Raw56.RF7632
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none

abbrev b0 : List Bool := [false,false,false,false]
abbrev b1 : List Bool := [true,true,true,false]
abbrev b2 : List Bool := [false,false,false,true]
abbrev b3 : List Bool := [true,true,true,true]
abbrev alt : List Bool := [false,true,false,true]
abbrev triple : List Bool := [true,true,true]
def sec (w : List Bool) : Z0 := ⟨4,[true],triple++w⟩

-- All finite computations are tail-parametric, with no assumptions on R or L.
theorem start (R : List Bool) :
    run0 p 2 (sec R) = some ⟨1,[true,false,false],true::R⟩ := by rfl

theorem scanOne (L R : List Bool) :
    run0 p 4 ⟨1,[true]++L,[true]++b3++R⟩ =
      some ⟨1,[true]++alt++L,[true]++R⟩ := by rfl

theorem scan (k : Nat) (R : List Bool) :
    run0 p (2+4*k) (sec (rep b3 k++R)) =
      some ⟨1,[true]++rep alt k++[false,false],[true]++R⟩ := by
  have h := sweepR p 1 [true] [true] b3 alt 4 scanOne k [false,false] R
  exact join0 (start (rep b3 k++R)) h

theorem turnEven (L R : List Bool) :
    run0 p 7 ⟨1,[true]++L,[true,false,false,false]++R⟩ =
      some ⟨4,[false,true]++L,triple++R⟩ := by rfl

theorem turnEnd (L : List Bool) :
    run0 p 7 ⟨1,[true]++L,[true]⟩ =
      some ⟨4,[false,true]++L,triple⟩ := by rfl

theorem turnOdd (L R : List Bool) :
    run0 p 9 ⟨1,[true]++L,[true,true,true,true,false]++R⟩ =
      some ⟨4,[false,true]++L,b2++R⟩ := by rfl

theorem turnOddEnd (L : List Bool) :
    run0 p 9 ⟨1,[true]++L,b3⟩ =
      some ⟨4,[false,true]++L,b2⟩ := by rfl

theorem backOne (L R : List Bool) :
    run0 p 4 ⟨4,[false,true]++alt++L,R⟩ =
      some ⟨4,[false,true]++L,b0++R⟩ := by rfl

theorem refill (R : List Bool) :
    run0 p 9 ⟨4,[false,true,false,false],R⟩ = some (sec R) := by rfl

theorem back (k : Nat) (R : List Bool) :
    run0 p (4*k+9) ⟨4,[false,true]++rep alt k++[false,false],R⟩ =
      some (sec (rep b0 k++R)) := by
  have h := sweepL p 4 [false,true] [] alt b0 4 backOne k [false,false] R
  exact join0 h (refill (rep b0 k++R))

-- Even carry ends on three zeros; odd carry ends on the fourth bit of b1.
theorem even (k : Nat) (R : List Bool) :
    run0 p (8*k+18) (sec (rep b3 k++[false,false,false]++R)) =
      some (sec (rep b0 k++triple++R)) := by
  have h1 := scan k ([false,false,false]++R)
  have h2 := turnEven (rep alt k++[false,false]) R
  have h3 := back k (triple++R)
  rw [show 8*k+18=(2+4*k)+7+(4*k+9) by omega]
  simpa only [List.append_assoc] using join0 (join0 h1 h2) h3

theorem odd (k : Nat) (R : List Bool) :
    run0 p (8*k+20) (sec (rep b3 k++b1++R)) =
      some (sec (rep b0 k++b2++R)) := by
  have h1 := scan k (b1++R)
  have h2 := turnOdd (rep alt k++[false,false]) R
  have h3 := back k (b2++R)
  rw [show 8*k+20=(2+4*k)+9+(4*k+9) by omega]
  simpa only [List.append_assoc] using join0 (join0 h1 h2) h3

theorem endEven (k : Nat) :
    run0 p (8*k+18) (sec (rep b3 k)) =
      some (sec (rep b0 k++triple)) := by
  have h1 := scan k []
  have h2 := turnEnd (rep alt k++[false,false])
  have h3 := back k triple
  rw [show 8*k+18=(2+4*k)+7+(4*k+9) by omega]
  simpa only [List.append_assoc,List.append_nil] using join0 (join0 h1 h2) h3

theorem endOdd (k : Nat) :
    run0 p (8*k+20) (sec (rep b3 k++triple)) =
      some (sec (rep b0 k++b2)) := by
  have h1 := scan k triple
  have h2 := turnOddEnd (rep alt k++[false,false])
  have h3 := back k b2
  rw [show 8*k+20=(2+4*k)+9+(4*k+9) by omega]
  simpa only [List.append_assoc] using join0 (join0 h1 h2) h3

/-- Little-endian base-four word, allowing one truncated final digit 1. -/
inductive Good : List Bool → Prop where
  | nil : Good []
  | oneEnd : Good triple
  | zero {R} : Good R → Good (b0++R)
  | one {R} : Good R → Good (b1++R)
  | two {R} : Good R → Good (b2++R)
  | three {R} : Good R → Good (b3++R)

theorem goodZeros {R : List Bool} (h : Good R) (k : Nat) : Good (rep b0 k++R) := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [rep,List.append_assoc] using Good.zero ih

theorem advanceAux {R : List Bool} (h : Good R) (k : Nat) :
    ∃ c w, 0 < c ∧ Good w ∧
      run0 p c (sec (rep b3 k++R)) = some (sec w) := by
  induction h generalizing k with
  | nil =>
    exact ⟨8*k+18,_,by omega,goodZeros Good.oneEnd k,by simpa using endEven k⟩
  | oneEnd => exact ⟨8*k+20,_,by omega,goodZeros (Good.two Good.nil) k,endOdd k⟩
  | @zero R h ih =>
    exact ⟨8*k+18,_,by omega,goodZeros (Good.one h) k,by simpa only [b0,b1,triple,List.append_assoc,List.cons_append,List.nil_append] using even k (false::R)⟩
  | @one R h ih =>
    exact ⟨8*k+20,_,by omega,goodZeros (Good.two h) k,by simpa only [List.append_assoc] using odd k R⟩
  | @two R h ih =>
    exact ⟨8*k+18,_,by omega,goodZeros (Good.three h) k,by simpa only [b2,b3,triple,List.append_assoc,List.cons_append,List.nil_append] using even k (true::R)⟩
  | @three R h ih =>
    obtain ⟨c,w,hc,hw,hr⟩ := ih (k+1)
    refine ⟨c,w,hc,hw,?_⟩
    rw [← List.append_assoc, rep_snoc]
    exact hr

theorem advance {R : List Bool} (h : Good R) :
    ∃ c w, 0 < c ∧ Good w ∧ run0 p c (sec R) = some (sec w) := by
  simpa only [rep,List.nil_append] using advanceAux h 0

theorem entry : run0 p 6 ⟨0,[],[]⟩ = some (sec []) := by rfl

theorem arbitrary : ∀ n : Nat, ∃ t, n ≤ t ∧ ∃ w, Good w ∧
    run0 p t ⟨0,[],[]⟩ = some (sec w) := by
  intro n
  induction n with
  | zero => exact ⟨6,by omega,[],Good.nil,entry⟩
  | succ n ih =>
    obtain ⟨t,ht,w,hw,hr⟩ := ih
    obtain ⟨c,v,hc,hv,hs⟩ := advance hw
    exact ⟨t+c,by omega,v,hv,join0 hr hs⟩

/-- No completion of the undefined C1 transition can halt from blank. -/
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,w,_,hr⟩ := arbitrary n
  have hz : (zrun p t Agent31Pump.start).map project = some (sec w) :=
    (run_project p t Agent31Pump.start).trans hr
  cases h : zrun p t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem cover_never : Cover NeverHalts p := Cover.leaf p never

#print axioms advance
#print axioms arbitrary
#print axioms never
#print axioms cover_never
end BB6.Agent4Raw56.RF7632
