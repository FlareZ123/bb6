import Agent46CounterCheck
import FARCheck
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44StackCounters
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6Coverage.Agent31Pump.Auto

/-- An invariant of live sections need not have affine return times. -/
theorem invariant_never (p : PartialMachine) (Inv : Z0 → Prop)
    (entry : Nat) (z : Z0) (first : run0 p entry ⟨0,[],[]⟩ = some z)
    (initial : Inv z)
    (closed : ∀ z, Inv z → ∃ t z', 0 < t ∧ run0 p t z = some z' ∧ Inv z')
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t z', k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some z' ∧ Inv z' := by
    intro k
    induction k with
    | zero => exact ⟨entry,z,by omega,first,initial⟩
    | succ k ih =>
      obtain ⟨t,z',ht,hr,hi⟩ := ih
      obtain ⟨d,z'',hd,hs,hi'⟩ := closed z' hi
      exact ⟨t+d,z'',by omega,join0 hr hs,hi'⟩
  intro n
  obtain ⟨t,z',ht,hr,_⟩ := arbitrary n
  have hz : (zrun p t start).map project = some z' := (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some c =>
    have H := zrun_sound p m hm t start c h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

inductive PairStack : List Bool → Prop where
  | nil : PairStack []
  | single (b : Bool) : PairStack [b]
  | pair (b : Bool) {L : List Bool} : PairStack L → PairStack (b::false::L)

theorem zeroPrefix (n : Nat) {L : List Bool} (h : PairStack L) : PairStack (rep [false] (2*n) ++ L) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    exact PairStack.pair false ih

def frame (L : List Bool) (n : Nat) (marker : List Bool) : Z0 := ⟨0,L,rep [true] (2*n)++marker⟩

namespace M118

def table : PartialMachine := FAR.fromCodes [7,22,11,5,13,19,14,6,24,1,2,0]
def marker : List Bool := [false,true,true,true]

theorem rightOne (L R : List Bool) : run0 table 1 ⟨1,[true]++L,[true]++R⟩ = some ⟨1,[true,false]++L,R⟩ := by
  exact Auto.knownRun_sound table 1 (z := ⟨1,[true],[true]⟩) (z' := ⟨1,[true,false],[]⟩) (by decide +kernel) L R

theorem setZero (L : List Bool) (n : Nat) :
    run0 table (2*n+8) (frame (false::L) n marker) = some (frame (rep [false] (2*n)++true::L) 0 marker) := by
  cases n with
  | zero =>
    exact Auto.knownRun_sound table 8 (z := ⟨0,[false],marker⟩) (z' := ⟨0,[true],marker⟩) (by decide +kernel) L []
  | succ n =>
    have h1 := Auto.knownRun_sound table 1 (z := ⟨0,[false],[true]⟩) (z' := ⟨1,[true,true],[]⟩) (by decide +kernel) L (rep [true] (2*n+1)++marker)
    have h2 := sweepR table 1 [true] [] [true] [false] 1 (fun l r => rightOne l r) (2*n+1) (true::L) marker
    have h3 := Auto.knownRun_sound table 8 (z := ⟨1,[true],marker⟩) (z' := ⟨0,[false],marker⟩) (by decide +kernel) (rep [false] (2*n+1)++true::L) []
    have h1' : run0 table 1 (frame (false::L) (n+1) marker) = some ⟨1,true::true::L,rep [true] (2*n+1)++marker⟩ := by
      unfold frame
      rw [show 2*(n+1)=2*n+1+1 by omega]
      exact h1
    have h2' : run0 table (2*n+1) ⟨1,true::true::L,rep [true] (2*n+1)++marker⟩ = some ⟨1,true::(rep [false] (2*n+1)++true::L),marker⟩ := by
      simpa [Nat.one_mul,List.append_assoc] using h2
    have H := join0 (join0 h1' h2') h3
    rw [show 2*(n+1)+8=1+(2*n+1)+8 by omega]
    simpa only [Auto.extend,frame,show 2*(n+1)=2*n+1+1 by omega,rep,List.singleton_append,List.nil_append,List.append_nil,List.cons_append, Nat.mul_zero] using H

theorem popPair (L : List Bool) (n : Nat) : run0 table 2 (frame (true::false::L) n marker) = some (frame L (n+1) marker) := by
  have H := Auto.knownRun_sound table 2 (z := ⟨0,[true,false],[]⟩) (z' := ⟨0,[],[true,true]⟩) (by decide +kernel) L (rep [true] (2*n)++marker)
  unfold frame
  rw [show 2*(n+1)=2*n+2 by omega]
  exact H

theorem popSingle (n : Nat) : run0 table 2 (frame [true] n marker) = some (frame [] (n+1) marker) := by
  unfold frame
  rw [show 2*(n+1)=2*n+2 by omega]
  rfl

theorem emptyStep (n : Nat) : run0 table (2*n+8) (frame [] n marker) = some (frame (rep [false] (2*n)++[true]) 0 marker) := by
  have H := setZero [] n
  rw [show 2*n+8=(2*n+7)+1 by omega] at H ⊢
  exact H

def Inv (z : Z0) : Prop := ∃ L n, PairStack L ∧ z = frame L n marker

theorem closed (z : Z0) (h : Inv z) : ∃ t z', 0 < t ∧ run0 table t z = some z' ∧ Inv z' := by
  obtain ⟨L,n,hL,rfl⟩ := h
  cases hL with
  | nil => exact ⟨_,_,by omega,emptyStep n,_,_,zeroPrefix n (PairStack.single true),rfl⟩
  | single b =>
    cases b
    · exact ⟨_,_,by omega,setZero [] n,_,_,zeroPrefix n (PairStack.single true),rfl⟩
    · exact ⟨_,_,by omega,popSingle n,_,_,PairStack.nil,rfl⟩
  | @pair b L hL =>
    cases b
    · exact ⟨_,_,by omega,setZero (false::L) n,_,_,zeroPrefix n (PairStack.pair true hL),rfl⟩
    · exact ⟨_,_,by omega,popPair L n,_,_,hL,rfl⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply invariant_never table Inv 32 (frame [false] 1 marker) (by decide +kernel) _ closed m hm
  exact ⟨_,_,PairStack.single false,rfl⟩
#print axioms never
end M118

namespace M124

def table : PartialMachine := FAR.fromCodes [7,18,11,5,13,19,14,6,2,23,24,0]
def marker : List Bool := [false,false,false]

theorem rightOne (L R : List Bool) : run0 table 1 ⟨1,[true]++L,[true]++R⟩ = some ⟨1,[true,false]++L,R⟩ := by
  exact Auto.knownRun_sound table 1 (z := ⟨1,[true],[true]⟩) (z' := ⟨1,[true,false],[]⟩) (by decide +kernel) L R

theorem setZero (L : List Bool) (n : Nat) :
    run0 table (2*(n+1)+16) (frame (false::L) (n+1) marker) = some (frame (true::false::(rep [false] (2*n)++true::L)) 0 marker) := by
  have h1 := Auto.knownRun_sound table 1 (z := ⟨0,[false],[true]⟩) (z' := ⟨1,[true,true],[]⟩) (by decide +kernel) L (rep [true] (2*n+1)++marker)
  have h2 := sweepR table 1 [true] [] [true] [false] 1 (fun l r => rightOne l r) (2*n+1) (true::L) marker
  have h3 := Auto.knownRun_sound table 16 (z := ⟨1,[true],marker⟩) (z' := ⟨0,[true],marker⟩) (by decide +kernel) (rep [false] (2*n+1)++true::L) []
  have h1' : run0 table 1 (frame (false::L) (n+1) marker) = some ⟨1,true::true::L,rep [true] (2*n+1)++marker⟩ := by
    unfold frame
    rw [show 2*(n+1)=2*n+1+1 by omega]
    exact h1
  have h2' : run0 table (2*n+1) ⟨1,true::true::L,rep [true] (2*n+1)++marker⟩ = some ⟨1,true::(rep [false] (2*n+1)++true::L),marker⟩ := by
    simpa [Nat.one_mul,List.append_assoc] using h2
  have H := join0 (join0 h1' h2') h3
  rw [show 2*(n+1)+16=1+(2*n+1)+16 by omega]
  simpa only [Auto.extend,frame,show 2*(n+1)=2*n+1+1 by omega,rep,List.singleton_append,List.nil_append,List.append_nil,List.cons_append, Nat.mul_zero] using H

theorem popPair (L : List Bool) (n : Nat) : run0 table 2 (frame (true::false::L) n marker) = some (frame L (n+1) marker) := by
  have H := Auto.knownRun_sound table 2 (z := ⟨0,[true,false],[]⟩) (z' := ⟨0,[],[true,true]⟩) (by decide +kernel) L (rep [true] (2*n)++marker)
  unfold frame
  rw [show 2*(n+1)=2*n+2 by omega]
  exact H

theorem popSingle (n : Nat) : run0 table 2 (frame [true] n marker) = some (frame [] (n+1) marker) := by
  unfold frame
  rw [show 2*(n+1)=2*n+2 by omega]
  rfl

theorem emptyStep (n : Nat) : run0 table (2*(n+1)+16) (frame [] (n+1) marker) = some (frame (true::false::(rep [false] (2*n)++[true])) 0 marker) := by
  have H := setZero [] n
  rw [show 2*(n+1)+16=(2*(n+1)+15)+1 by omega] at H ⊢
  exact H

def Inv (z : Z0) : Prop := ∃ L n, PairStack L ∧ (n=0 → L.headD false = true) ∧ z = frame L n marker

theorem closed (z : Z0) (h : Inv z) : ∃ t z', 0 < t ∧ run0 table t z = some z' ∧ Inv z' := by
  obtain ⟨L,n,hL,hN,rfl⟩ := h
  cases hL with
  | nil =>
    cases n with
    | zero => have h := hN rfl; contradiction
    | succ n => exact ⟨_,_,by omega,emptyStep n,_,_,PairStack.pair true (zeroPrefix n (PairStack.single true)),by simp,rfl⟩
  | single b =>
    cases b
    · cases n with
      | zero => have h := hN rfl; contradiction
      | succ n => exact ⟨_,_,by omega,setZero [] n,_,_,PairStack.pair true (zeroPrefix n (PairStack.single true)),by simp,rfl⟩
    · exact ⟨_,_,by omega,popSingle n,_,_,PairStack.nil,by omega,rfl⟩
  | @pair b L hL =>
    cases b
    · cases n with
      | zero => have h := hN rfl; contradiction
      | succ n => exact ⟨_,_,by omega,setZero (false::L) n,_,_,PairStack.pair true (zeroPrefix n (PairStack.pair true hL)),by simp,rfl⟩
    · exact ⟨_,_,by omega,popPair L n,_,_,hL,by omega,rfl⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply invariant_never table Inv 27 (frame [false,false] 1 marker) (by decide +kernel) _ closed m hm
  exact ⟨_,_,PairStack.pair false PairStack.nil,by omega,rfl⟩
#print axioms never
end M124

namespace M70

def table : PartialMachine := FAR.fromCodes [7,16,11,5,13,2,14,6,20,18,3,24]
def marker : List Bool := [false,true,true,true]

def encode : List Bool → List Bool
  | [] => []
  | b::bs => b::b::encode bs

theorem encode_append (bs cs : List Bool) : encode (bs++cs) = encode bs ++ encode cs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encode,ih]

theorem encode_rep (b : Bool) (n : Nat) : encode (rep [b] n) = rep [b] (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    simp [rep,encode,ih]

def phase (bs : List Bool) (n : Nat) : Z0 := frame (false::true::encode bs) n marker

theorem rightOne (L R : List Bool) : run0 table 1 ⟨1,[true]++L,[true]++R⟩ = some ⟨1,[true,false]++L,R⟩ := by
  exact Auto.knownRun_sound table 1 (z := ⟨1,[true],[true]⟩) (z' := ⟨1,[true,false],[]⟩) (by decide +kernel) L R

theorem fill (bs : List Bool) (n : Nat) :
    run0 table (2*(n+1)+6) (phase bs (n+1)) = some (phase (rep [false] n++true::bs) 0) := by
  let L := encode bs
  have h1 := Auto.knownRun_sound table 1 (z := ⟨0,[false,true],[true]⟩) (z' := ⟨1,[true,true,true],[]⟩) (by decide +kernel) L (rep [true] (2*n+1)++marker)
  have h2 := sweepR table 1 [true] [] [true] [false] 1 (fun l r => rightOne l r) (2*n+1) (true::true::L) marker
  have h3 := Auto.knownRun_sound table 6 (z := ⟨1,[true,false],marker⟩) (z' := ⟨0,[false,true],marker⟩) (by decide +kernel) (rep [false] (2*n)++true::true::L) []
  have h1' : run0 table 1 (phase bs (n+1)) = some ⟨1,true::true::true::L,rep [true] (2*n+1)++marker⟩ := by
    unfold phase frame
    rw [show 2*(n+1)=2*n+1+1 by omega]
    exact h1
  have h2' : run0 table (2*n+1) ⟨1,true::true::true::L,rep [true] (2*n+1)++marker⟩ = some ⟨1,true::false::(rep [false] (2*n)++true::true::L),marker⟩ := by
    simpa [Nat.one_mul,rep,List.append_assoc] using h2
  have H := join0 (join0 h1' h2') h3
  rw [show 2*(n+1)+6=1+(2*n+1)+6 by omega]
  simpa only [Auto.extend,phase,frame,encode_append,encode_rep,encode,rep,List.singleton_append,List.nil_append,List.append_nil,List.cons_append,Nat.mul_zero,L] using H

theorem leftOne (L R : List Bool) : run0 table 1 ⟨4,[true]++L,R⟩ = some ⟨4,L,[true]++R⟩ := by
  exact Auto.knownRun_sound table 1 (z := ⟨4,[true],[]⟩) (z' := ⟨4,[],[true]⟩) (by decide +kernel) L R

theorem beginClear (L : List Bool) : run0 table 4 ⟨0,false::true::L,marker⟩ = some ⟨4,true::true::L,marker⟩ := by
  exact Auto.knownRun_sound table 4 (z := ⟨0,[false,true],marker⟩) (z' := ⟨4,[true,true],marker⟩) (by decide +kernel) L []

theorem endClear (L R : List Bool) : run0 table 2 ⟨4,false::false::L,R⟩ = some ⟨0,false::true::L,R⟩ := by
  exact Auto.knownRun_sound table 2 (z := ⟨4,[false,false],[]⟩) (z' := ⟨0,[false,true],[]⟩) (by decide +kernel) L R

theorem endBlank (R : List Bool) : run0 table 2 ⟨4,[],R⟩ = some ⟨0,[false,true],R⟩ := by rfl

theorem clear (bs : List Bool) : ∃ t cs n, 0 < t ∧ run0 table t (phase bs 0) = some (phase cs n) := by
  obtain ⟨k,h⟩ := Counter.split_next [] bs
  rcases h with ⟨h,_⟩ | ⟨rest,h,_⟩
  · subst bs
    have h1 : run0 table 4 (phase (rep [true] k) 0) = some ⟨4,rep [true] (2*(k+1)),marker⟩ := by
      rw [show 2*(k+1)=2*k+2 by omega]
      simpa [phase,frame,encode_rep,rep] using beginClear (rep [true] (2*k))
    have h2 := sweepL table 4 [] [] [true] [true] 1 (fun l r => leftOne l r) (2*(k+1)) [] marker
    have h2' : run0 table (2*(k+1)) ⟨4,rep [true] (2*(k+1)),marker⟩ = some ⟨4,[],rep [true] (2*(k+1))++marker⟩ := by
      simpa using h2
    exact ⟨4+2*(k+1)+2,[],k+1,by omega,join0 (join0 h1 h2') (endBlank _)⟩
  · subst bs
    have h1 : run0 table 4 (phase (rep [true] k++false::rest) 0) = some ⟨4,rep [true] (2*(k+1))++false::false::encode rest,marker⟩ := by
      rw [show 2*(k+1)=2*k+2 by omega]
      simpa [phase,frame,encode_append,encode_rep,encode,rep] using beginClear (rep [true] (2*k)++false::false::encode rest)
    have h2 := sweepL table 4 [] [] [true] [true] 1 (fun l r => leftOne l r) (2*(k+1)) (false::false::encode rest) marker
    have h2' : run0 table (2*(k+1)) ⟨4,rep [true] (2*(k+1))++false::false::encode rest,marker⟩ = some ⟨4,false::false::encode rest,rep [true] (2*(k+1))++marker⟩ := by
      simpa using h2
    exact ⟨4+2*(k+1)+2,rest,k+1,by omega,join0 (join0 h1 h2') (endClear _ _)⟩

def Inv (z : Z0) : Prop := ∃ bs n, z = phase bs n

theorem closed (z : Z0) (h : Inv z) : ∃ t z', 0 < t ∧ run0 table t z = some z' ∧ Inv z' := by
  obtain ⟨bs,n,rfl⟩ := h
  cases n with
  | zero => obtain ⟨t,cs,n,ht,hr⟩ := clear bs; exact ⟨t,_,ht,hr,cs,n,rfl⟩
  | succ n => exact ⟨_,_,by omega,fill bs n,_,_,rfl⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply invariant_never table Inv 28 (phase [] 1) (by decide +kernel) _ closed m hm
  exact ⟨[],1,rfl⟩
#print axioms never
end M70

end BB6.Agent16Raw44StackCounters
