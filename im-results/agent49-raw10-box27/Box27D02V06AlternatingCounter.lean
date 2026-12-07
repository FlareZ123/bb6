import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D02V06AlternatingCounter
open BB6Coverage BB6Coverage.Agent31Pump

-- [8,3,11,6,13,13,2,23,3+v,12,19,0].
def table (v : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,0⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,v,0⟩)
  | 4,true => some (some ⟨true,true,2⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some none
  | _,_ => none

def front (L : List Bool) (n m : Nat) : Z0 :=
  ⟨0,L,[true,true,true] ++ rep [true] n ++ rep [false,true] m⟩

theorem entry (v : Bool) :
    run0 (table v) (if v then 13 else 11) ⟨0,[],[]⟩ =
      some (front [] 0 1) := by cases v <;> rfl
theorem startZero (v : Bool) (L R : List Bool) :
    run0 (table v) 3 ⟨0,false::L,true::true::true::R⟩ =
      some ⟨1,true::false::false::true::L,R⟩ := by cases v <;> rfl
theorem startEmpty (v : Bool) (R : List Bool) :
    run0 (table v) 3 ⟨0,[],true::true::true::R⟩ =
      some ⟨1,[true,false,false,true],R⟩ := by cases v <;> rfl
theorem startOne (v : Bool) (L : List Bool) (n m : Nat) :
    run0 (table v) 1 (front (true::L) n m) =
      some (front L (n+1) m) := by cases v <;> rfl
theorem bAtom (v : Bool) (L R : List Bool) :
    run0 (table v) 1 ⟨1,[true,false,false]++L,[true]++R⟩ =
      some ⟨1,[true,false,false]++[false]++L,R⟩ := by cases v <;> rfl
theorem bSweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨1,[true,false,false]++L,rep [true] n++R⟩ =
      some ⟨1,[true,false,false]++rep [false] n++L,R⟩ := by
  simpa only [List.nil_append,Nat.one_mul] using
    (sweepR (table v) 1 [true,false,false] [] [true] [false] 1 (bAtom v) n L R)
theorem turn (v : Bool) (L R : List Bool) :
    run0 (table v) 4 ⟨1,[true,false,false]++L,false::true::R⟩ =
      some ⟨0,false::false::false::L,true::true::R⟩ := by cases v <;> rfl
theorem turnEmpty (v : Bool) (L : List Bool) :
    run0 (table v) 4 ⟨1,[true,false,false]++L,[]⟩ =
      some ⟨0,false::false::false::L,[true]⟩ := by cases v <;> rfl
theorem aAtom (v : Bool) (L R : List Bool) :
    run0 (table v) 6 ⟨0,[false,false]++L,[true,true]++[false,true]++R⟩ =
      some ⟨0,[false,false]++[true,false]++L,[true,true]++R⟩ := by cases v <;> rfl
theorem aSweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (6*n) ⟨0,[false,false]++L,[true,true]++rep [false,true] n++R⟩ =
      some ⟨0,[false,false]++rep [true,false] n++L,[true,true]++R⟩ :=
  sweepR (table v) 0 [false,false] [true,true] [false,true] [true,false] 6 (aAtom v) n L R
theorem aLast (v : Bool) (L : List Bool) :
    run0 (table v) 6 ⟨0,[false,false]++L,[true,true]⟩ =
      some ⟨0,[false,false]++[true,false]++L,[true]⟩ := by cases v <;> rfl
theorem aPhase (v : Bool) (m : Nat) (L : List Bool) :
    run0 (table v) (4+6*m) ⟨1,[true,false,false]++L,rep [false,true] m⟩ =
      some ⟨0,[false,false]++rep [true,false] m++false::L,[true]⟩ := by
  cases m with
  | zero => exact turnEmpty v L
  | succ k =>
    have H1 := turn v L (rep [false,true] k)
    have H2 := aSweep v k (false::L) []
    simp only [List.append_nil] at H2
    have H3 := aLast v (rep [true,false] k ++ false::L)
    have H := join0 (join0 H1 H2) H3
    rw [show 4+6*k+6=4+6*(k+1) by omega] at H
    exact H
theorem terminal (v : Bool) (L : List Bool) :
    run0 (table v) 4 ⟨0,[false,false]++L,[true]⟩ =
      some ⟨3,[true,false]++L,[false,true]⟩ := by cases v <;> rfl
theorem dAtom (v : Bool) (L R : List Bool) :
    run0 (table v) 4 ⟨3,[true,false]++[true,false]++L,R⟩ =
      some ⟨3,[true,false]++L,[false,true]++R⟩ := by cases v <;> rfl
theorem dSweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (4*n) ⟨3,[true,false]++rep [true,false] n++L,R⟩ =
      some ⟨3,[true,false]++L,rep [false,true] n++R⟩ := by
  simpa only [List.nil_append] using
    (sweepL (table v) 3 [true,false] [] [true,false] [false,true] 4 (dAtom v) n L R)
theorem finish (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 5 else 3) ⟨3,[true,false,false]++L,R⟩ =
      some ⟨0,L,[true,true,true]++R⟩ := by cases v <;> rfl
theorem fromB (v : Bool) (L : List Bool) (n m : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t
      ⟨1,[true,false,false]++L,rep [true] n++rep [false,true] m⟩ =
        some (front (rep [false] n++L) 0 (m+1)) := by
  have H1 := bSweep v n L (rep [false,true] m)
  have H2 := aPhase v m (rep [false] n++L)
  have H3 := terminal v (rep [true,false] m++false::(rep [false] n++L))
  have H4 := dSweep v m (false::(rep [false] n++L)) [false,true]
  have H5 := finish v (rep [false] n++L) (rep [false,true] m++[false,true])
  have H := join0 (join0 (join0 (join0 H1 H2) H3) H4) H5
  have HR : rep [false,true] m++[false,true] = rep [false,true] (m+1) :=
    rep_snoc _ _
  refine ⟨n+(4+6*m)+4+4*m+(if v then 5 else 3),?_,?_⟩
  · cases v <;> simp <;> omega
  · rw [HR] at H
    exact H

theorem next (v : Bool) (L : List Bool) (n m : Nat) :
    ∃ t L' n' m', 0<t ∧ run0 (table v) t (front L n m) =
      some (front L' n' m') := by
  cases L with
  | nil =>
    obtain ⟨t,ht,H⟩ := fromB v [true] n m
    exact ⟨3+t,_,0,m+1,by omega,join0 (startEmpty v _) H⟩
  | cons b L =>
    cases b with
    | false =>
      obtain ⟨t,ht,H⟩ := fromB v (true::L) n m
      exact ⟨3+t,_,0,m+1,by omega,join0 (startZero v L _) H⟩
    | true => exact ⟨1,L,n+1,m,by omega,startOne v L n m⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  apply never_of_return (table v) (fun z => ∃ L n k, z = front L n k)
    (if v then 13 else 11) _ _ m hm
  · exact ⟨front [] 0 1,⟨[],0,1,rfl⟩,entry v⟩
  · intro z hz
    obtain ⟨L,n,k,rfl⟩ := hz
    obtain ⟨t,L',n',k',ht,H⟩ := next v L n k
    exact ⟨t,front L' n' k',ht,⟨L',n',k',rfl⟩,H⟩
#print axioms fromB
#print axioms next
#print axioms never
end BB6.Agent49.Box27D02V06AlternatingCounter
