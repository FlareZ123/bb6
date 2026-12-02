import SweepPumping
import WeightedBlankDelay
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent12Raw46.ZeroRECounter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | _,_ => none

def O : List Bool := [true,true,true,true]
def Q : List Bool := [false,false,false,false]
def I : List Bool := [true,false,false,false]
def J : List Bool := [false,true,true,true]

/-- Leading (far-left) zero padding need not be materialized. -/
inductive Good : List Bool → Prop
  | empty : Good []
  | highOne : Good [true]
  | zero (L : List Bool) : Good L → Good (Q++L)
  | one (L : List Bool) : Good L → Good (I++L)
  | two (L : List Bool) : Good L → Good (J++L)
  | three (L : List Bool) : Good L → Good (O++L)

theorem zeros_good (k : Nat) (L : List Bool) (h : Good L) :
    Good (rep Q k++L) := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [rep,List.append_assoc] using Good.zero _ ih

def atB (L R : List Bool) : Z0 := ⟨1,R.headD false::L,R.tail⟩

theorem clearOne (L R : List Bool) :
    run0 p 4 (atB L (O++R)) = some (atB (Q++L) R) := rfl

theorem clear (k : Nat) (L R : List Bool) :
    run0 p (4*k) (atB L (rep O k++R)) = some (atB (rep Q k++L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (clearOne L (rep O k++R)) (ih (Q++L))
    rw [show 4*(k+1)=4+4*k by omega]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q k) Q L,rep_snoc Q k] using h

theorem digitZero (L R : List Bool) :
    run0 p 1 ⟨0,false::L,R⟩ = some (atB (true::L) R) := rfl
theorem digitEmpty (R : List Bool) :
    run0 p 1 ⟨0,[],R⟩ = some (atB [true] R) := rfl
theorem digitOne (L R : List Bool) :
    run0 p 9 ⟨0,I++L,R⟩ = some (atB (J++L) R) := rfl
theorem digitHighOne (R : List Bool) :
    run0 p 9 ⟨0,[true],R⟩ = some (atB J R) := rfl
theorem digitThree (L R : List Bool) :
    run0 p 4 ⟨0,O++L,R⟩ = some ⟨0,L,O++R⟩ := rfl

/-- Sweep the carry left, increment the first nonmaximal digit, clear the
carried digits rightwards. The arbitrary suffix R is not inspected. -/
theorem finishCarry (L : List Bool) (g : Good L) (k : Nat) (R : List Bool) :
    ∃ t > 0, ∃ S, Good S ∧
      run0 p t ⟨0,L,rep O k++false::R⟩ = some ⟨1,false::S,R⟩ := by
  induction g generalizing k with
  | empty =>
    exact ⟨1+4*k,by omega,_,zeros_good k [true] Good.highOne,
      join0 (digitEmpty _) (clear k [true] (false::R))⟩
  | highOne =>
    exact ⟨9+4*k,by omega,_,zeros_good k J (Good.two [] Good.empty),
      join0 (digitHighOne _) (clear k J (false::R))⟩
  | zero L g ih =>
    have h := digitZero ([false,false,false]++L) (rep O k++false::R)
    exact ⟨1+4*k,by omega,_,zeros_good k (I++L) (Good.one L g),
      join0 h (clear k (I++L) (false::R))⟩
  | one L g ih =>
    exact ⟨9+4*k,by omega,_,zeros_good k (J++L) (Good.two L g),
      join0 (digitOne L _) (clear k (J++L) (false::R))⟩
  | two L g ih =>
    have h := digitZero ([true,true,true]++L) (rep O k++false::R)
    exact ⟨1+4*k,by omega,_,zeros_good k (O++L) (Good.three L g),
      join0 h (clear k (O++L) (false::R))⟩
  | three L g ih =>
    obtain ⟨t,ht,S,hS,h⟩ := ih (k+1)
    have h' : run0 p t ⟨0,L,O++(rep O k++false::R)⟩ =
        some ⟨1,false::S,R⟩ := by
      simpa only [rep,List.append_assoc] using h
    exact ⟨4+t,by omega,S,hS,join0 (digitThree L _) h'⟩

def bank (n : Nat) : List Bool := true::true::rep [true] n
def F (L : List Bool) (n : Nat) : Z0 := ⟨5,false::L,bank n⟩

theorem enterBank (L R : List Bool) :
    run0 p 4 ⟨1,false::L,true::true::R⟩ =
      some ⟨1,true::true::true::L,R⟩ := rfl

theorem bStep (L R : List Bool) :
    run0 p 1 ⟨1,[true]++L,[]++[true]++R⟩ =
      some ⟨1,[true]++[false]++L,[]++R⟩ := rfl

theorem turnBank (L : List Bool) :
    run0 p 8 ⟨1,true::L,[]⟩ = some ⟨3,false::L,[true,true,true]⟩ := rfl

theorem dStep (L R : List Bool) :
    run0 p 1 ⟨3,[]++[false]++L,[]++R⟩ =
      some ⟨3,[]++L,[]++[true]++R⟩ := rfl

theorem finishBank (L R : List Bool) :
    run0 p 3 ⟨3,true::true::L,R⟩ = some ⟨5,false::L,true::R⟩ := rfl

theorem rep_add (P : List Bool) (n m : Nat) :
    rep P (n+m) = rep P n++rep P m := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [rep,ih,List.append_assoc]

theorem bankReturn (L : List Bool) (n : Nat) :
    run0 p (2*n+16) ⟨1,false::L,bank n⟩ = some (F L (n+3)) := by
  have h1 := enterBank L (rep [true] n)
  have h2 := sweepR p 1 [true] [] [true] [false] 1 bStep n (true::true::L) []
  have h2' : run0 p (1*n) ⟨1,true::true::true::L,rep [true] n⟩ =
      some ⟨1,true::(rep [false] n++true::true::L),[]⟩ := by
    simpa only [List.nil_append,List.append_nil,List.cons_append] using h2
  have h3 := turnBank (rep [false] n++true::true::L)
  have h4 := sweepL p 3 [] [] [false] [true] 1 dStep (n+1)
      (true::true::L) [true,true,true]
  have h4' : run0 p (1*(n+1)) ⟨3,false::(rep [false] n++true::true::L),[true,true,true]⟩ =
      some ⟨3,true::true::L,rep [true] (n+1)++[true,true,true]⟩ := by
    simpa only [rep,List.nil_append,List.cons_append] using h4
  have h5 := finishBank L (rep [true] (n+1)++[true,true,true])
  have h := join0 (join0 (join0 (join0 h1 h2') h3) h4') h5
  rw [show 2*n+16 = 4+1*n+8+1*(n+1)+3 by omega]
  have hr : rep [true] (n+1)++[true,true,true] = rep [true] (n+4) := by
    rw [show n+4=(n+1)+3 by omega,rep_add]
    rfl
  rw [hr] at h
  exact h

theorem returnF (L : List Bool) (g : Good L) (n : Nat) :
    ∃ t > 0, ∃ S, Good S ∧ run0 p t (F L n) = some (F S (n+3)) := by
  have h0 : run0 p 1 (F L n) = some ⟨0,L,false::bank n⟩ := rfl
  obtain ⟨t,ht,S,hS,h⟩ := finishCarry L g 0 (bank n)
  exact ⟨1+t+(2*n+16),by omega,S,hS,join0 (join0 h0 h) (bankReturn S n)⟩

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t ≥ k, ∃ L n, Good L ∧
      run0 p t ⟨0,[],[]⟩ = some (F L n) := by
    intro k
    induction k with
    | zero => exact ⟨8,by omega,[],1,Good.empty,rfl⟩
    | succ k ih =>
      obtain ⟨t,ht,L,n,g,h⟩ := ih
      obtain ⟨s,hs,S,hS,hr⟩ := returnF L g n
      exact ⟨t+s,by omega,S,n+3,hS,join0 h hr⟩
  intro n
  obtain ⟨t,ht,L,k,g,hr⟩ := arbitrary n
  have hz : (zrun p t BB6Coverage.Agent31Pump.start).map project = some (F L k) :=
    (run_project p t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun p t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem safe (B : Nat) (m : Machine) (hm : compatible p m) : WeightedBound B m :=
    weighted_never _ m (never m hm)

#print axioms finishCarry
#print axioms bankReturn
#print axioms never
#print axioms safe
end BB6.Agent12Raw46.ZeroRECounter
