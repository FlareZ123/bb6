import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D12V17NestedF
open BB6Coverage BB6Coverage.Agent31Pump

def p (b : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨b,true,1⟩)
  | 2,_ => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,true,2⟩)
  | 3,true => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,false,3⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

def Q : List Bool := [true,false]
def P : List Bool := Q++Q
def U : List Bool := [true,true,true,true]
def M : List Bool := [false,true]
def cap : List Bool := [true,false,false,false]
def ret (j : Nat) (R : List Bool) : Z0 := ⟨5,[],cap++rep Q j++M++R⟩
def prepInnerCost (b : Bool) : Nat := if b then 9 else 11
def innerCost (b : Bool) (n : Nat) : Nat := 9+prepInnerCost b+8*n

theorem enter (b : Bool) (R : List Bool) :
    run0 (p b) 1 ⟨5,[],P++R⟩ = some ⟨0,[true,true],[false,true,false]++R⟩ := by cases b <;> rfl

theorem rightAtom (b : Bool) (L R : List Bool) :
    run0 (p b) 4 ⟨0,[true]++L,[false,true,false]++P++R⟩ = some ⟨0,[true]++U++L,[false,true,false]++R⟩ := by cases b <;> rfl

theorem turnInner (b : Bool) (L R : List Bool) :
    run0 (p b) (prepInnerCost b) ⟨0,[true]++L,[false,true,false]++M++Q++R⟩ = some ⟨3,[true,true,true,true,true,true]++L,M++R⟩ := by cases b <;> rfl

theorem leftInner (b : Bool) (L R : List Bool) :
    run0 (p b) 4 ⟨3,[true,true,true,true,true,true]++U++L,[]++R⟩ = some ⟨3,[true,true,true,true,true,true]++L,[]++P++R⟩ := by cases b <;> rfl

theorem finishInner (b : Bool) (R : List Bool) :
    run0 (p b) 8 ⟨3,[true,true,true,true,true,true,true],R⟩ = some ⟨5,[],P++P++R⟩ := by cases b <;> rfl

theorem inner (b : Bool) (n : Nat) (R : List Bool) :
    run0 (p b) (innerCost b n) ⟨5,[],rep P (n+1)++M++Q++R⟩ = some ⟨5,[],rep P (n+2)++M++R⟩ := by
  have h1 := enter b (rep P n++M++Q++R)
  have h2 := sweepR (p b) 0 [true] [false,true,false] P U 4 (rightAtom b) n [true] (M++Q++R)
  have h3 := turnInner b (rep U n++[true]) R
  have h4 := sweepL (p b) 3 [true,true,true,true,true,true] [] U P 4 (leftInner b) n [true] (M++R)
  have h5 := finishInner b (rep P n++M++R)
  simp only [List.nil_append,List.append_assoc,List.cons_append] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  simpa only [innerCost,rep,List.append_assoc,List.cons_append,show 1+4*n+prepInnerCost b+4*n+8=9+prepInnerCost b+8*n by omega] using H

theorem turnOuter (b : Bool) (L R : List Bool) :
    run0 (p b) 8 ⟨0,[true]++L,[false,true,false]++M++M++R⟩ = some ⟨3,[true,true,true,true,true]++L,[false,true,true]++R⟩ := by cases b <;> rfl

theorem leftOuter (b : Bool) (L R : List Bool) :
    run0 (p b) 4 ⟨3,[true,true,true,true,true]++U++L,[]++R⟩ = some ⟨3,[true,true,true,true,true]++L,[]++P++R⟩ := by cases b <;> rfl

theorem finishOuter (b : Bool) (R : List Bool) :
    run0 (p b) 10 ⟨3,[true,true,true,true,true,true],R⟩ = some ⟨5,[],cap++P++R⟩ := by cases b <;> rfl

theorem outer (b : Bool) (n : Nat) (R : List Bool) :
    run0 (p b) (19+8*n) ⟨5,[],rep P (n+1)++M++M++R⟩ = some ⟨5,[],cap++rep P (n+1)++[false,true,true]++R⟩ := by
  have h1 := enter b (rep P n++M++M++R)
  have h2 := sweepR (p b) 0 [true] [false,true,false] P U 4 (rightAtom b) n [true] (M++M++R)
  have h3 := turnOuter b (rep U n++[true]) R
  have h4 := sweepL (p b) 3 [true,true,true,true,true] [] U P 4 (leftOuter b) n [true] ([false,true,true]++R)
  have h5 := finishOuter b (rep P n++[false,true,true]++R)
  simp only [List.nil_append,List.append_assoc,List.cons_append] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append,show 1+4*n+8+4*n+10=19+8*n by omega] using H

theorem prepare (b : Bool) (R : List Bool) :
    run0 (p b) 10 ⟨5,[],cap++R⟩ = some ⟨5,[],P++M++R⟩ := by cases b <;> rfl

def walkCost (b : Bool) (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => innerCost b n+walkCost b (n+1) j

theorem walk (b : Bool) (n j : Nat) (R : List Bool) :
    run0 (p b) (walkCost b n j) ⟨5,[],rep P (n+1)++M++rep Q j++R⟩ = some ⟨5,[],rep P (n+j+1)++M++R⟩ := by
  induction j generalizing n with
  | zero => simp [walkCost,rep,run0]
  | succ j ih =>
    have h := inner b n (rep Q j++R)
    have h' : run0 (p b) (innerCost b n) ⟨5,[],rep P (n+1)++M++rep Q (j+1)++R⟩ = some ⟨5,[],rep P (n+1+1)++M++rep Q j++R⟩ := by simpa only [rep,List.append_assoc] using h
    have H := join0 h' (ih (n+1))
    simpa only [walkCost,show n+1+j+1=n+(j+1)+1 by omega] using H

theorem doubleRep (n : Nat) : rep P n = rep Q (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    rw [rep,ih]
    simp only [rep,P,List.append_assoc]

theorem first (b : Bool) : run0 (p b) 22 ⟨0,[],[]⟩ = some (ret 1 []) := by cases b <;> rfl

theorem returnStep (b : Bool) (j : Nat) (R : List Bool) :
    run0 (p b) (10+walkCost b 0 j+(19+8*j)) (ret j R) = some (ret (2*(j+1)) (true::R)) := by
  have h1 : run0 (p b) 10 (ret j R) = some ⟨5,[],rep P (0+1)++M++rep Q j++M++R⟩ := by
    simpa only [ret,rep,List.append_assoc,List.append_nil] using prepare b (rep Q j++M++R)
  have h2 : run0 (p b) (walkCost b 0 j) ⟨5,[],rep P (0+1)++M++rep Q j++M++R⟩ = some ⟨5,[],rep P (j+1)++M++M++R⟩ := by
    simpa only [Nat.zero_add,List.append_assoc] using walk b 0 j (M++R)
  have H := join0 (join0 h1 h2) (outer b j R)
  simpa only [ret,doubleRep,M,List.append_assoc,List.cons_append,List.nil_append] using H

theorem never (b : Bool) (m : Machine) (hm : compatible (p b) m) : NeverHalts m := by
  apply never_of_return (p b) (fun z => ∃ j R, z=ret j R) 22 ?_ ?_ m hm
  · exact ⟨ret 1 [],⟨1,[],rfl⟩,first b⟩
  · intro z hz
    obtain ⟨j,R,rfl⟩ := hz
    exact ⟨_,ret (2*(j+1)) (true::R),by omega,⟨_,_,rfl⟩,returnStep b j R⟩

#print axioms returnStep
#print axioms never
end BB6.Agent49.Box27D12V17NestedF
