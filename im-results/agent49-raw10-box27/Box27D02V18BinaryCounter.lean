import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D02V18BinaryCounter
open BB6Coverage BB6Coverage.Agent31Pump

-- [8,3,11,18,13,13,2,23,4,18,1,0]
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,0⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some none
  | _,_ => none

def p100 : List Bool := [true,false,false]
def p101 : List Bool := [true,false,true]
def p001 : List Bool := [false,false,true]
def front (k : Nat) (L : List Bool) : Z0 :=
  ⟨0,false::(rep p100 k++p101++L),[]⟩

theorem entry : run0 table 7 ⟨0,[],[]⟩ = some (front 0 [false]) := by rfl
theorem leftAtom (L R : List Bool) :
    run0 table 5 ⟨0,[false]++p100++L,[false]++R⟩ =
      some ⟨0,[false]++L,[false]++p101++R⟩ := by rfl
theorem leftSweep (k : Nat) (L R : List Bool) :
    run0 table (5*k) ⟨0,false::(rep p100 k++L),false::R⟩ =
      some ⟨0,false::L,false::(rep p101 k++R)⟩ :=
  sweepL table 0 [false] [false] p100 p101 5 leftAtom k L R
theorem leftCap (L R : List Bool) :
    run0 table 5 ⟨0,false::(p101++L),false::R⟩ =
      some ⟨0,true::L,false::(p101++R)⟩ := by rfl
theorem leftBlank (L : List Bool) :
    run0 table 5 ⟨0,false::(p100++L),[]⟩ =
      some ⟨0,false::L,false::p101⟩ := by rfl
theorem capBlank (L : List Bool) :
    run0 table 5 ⟨0,false::(p101++L),[]⟩ =
      some ⟨0,true::L,false::p101⟩ := by rfl
theorem leftStage (k : Nat) (L R : List Bool) :
    run0 table (5*k+5) ⟨0,false::(rep p100 k++p101++L),false::R⟩ =
      some ⟨0,true::L,false::(rep p101 (k+1)++R)⟩ := by
  simpa only [rep,List.append_assoc] using
    join0 (leftSweep k (p101++L) R) (leftCap L (rep p101 k++R))
theorem leftReturn (k : Nat) (L : List Bool) :
    run0 table (5*(k+1)) (front k L) =
      some ⟨0,true::L,false::rep p101 (k+1)⟩ := by
  cases k with
  | zero => exact capBlank L
  | succ k =>
    have H := join0 (leftBlank (rep p100 k++p101++L)) (leftStage k L p101)
    rw [rep_snoc p101 (k+1)] at H
    rw [show 5+(5*k+5)=5*(k+1+1) by omega] at H
    exact H

theorem splitOnes (L : List Bool) :
    ∃ n S, L=rep [true] n++S ∧ S.headD false=false := by
  induction L with
  | nil => exact ⟨0,[],rfl,rfl⟩
  | cons b L ih =>
    cases b with
    | false => exact ⟨0,false::L,rfl,rfl⟩
    | true =>
      obtain ⟨n,S,h,hS⟩ := ih
      exact ⟨n+1,S,by rw [h]; rfl,hS⟩
theorem onesAtom (L R : List Bool) :
    run0 table 1 ⟨0,[true]++L,R⟩ = some ⟨0,L,[true]++R⟩ := by rfl
theorem onesSweep (n : Nat) (L R : List Bool) :
    run0 table n ⟨0,rep [true] n++L,R⟩ =
      some ⟨0,L,rep [true] n++R⟩ := by
  simpa only [List.nil_append,Nat.one_mul] using
    (sweepL table 0 [] [] [true] [true] 1 onesAtom n L R)
theorem rightStartZero (S R : List Bool) (hS : S.headD false=false) :
    run0 table 5 ⟨0,S,true::false::true::false::true::R⟩ =
      some ⟨0,false::true::S.tail,true::true::false::true::R⟩ := by
  cases S with
  | nil => rfl
  | cons b S =>
    cases b with
    | false => rfl
    | true => simp at hS
theorem enterE (S R : List Bool) (hS : S.headD false=false) :
    run0 table 2 ⟨0,S,true::true::R⟩ =
      some ⟨4,true::false::true::S.tail,R⟩ := by
  cases S with
  | nil => rfl
  | cons b S =>
    cases b with
    | false => rfl
    | true => simp at hS
theorem eAtom (L R : List Bool) :
    run0 table 1 ⟨4,[true]++L,[true]++R⟩ =
      some ⟨4,[true]++[false]++L,R⟩ := by rfl
theorem eSweep (n : Nat) (L R : List Bool) :
    run0 table n ⟨4,true::L,rep [true] n++R⟩ =
      some ⟨4,true::(rep [false] n++L),R⟩ := by
  simpa only [List.nil_append,Nat.one_mul,List.append_assoc,List.cons_append] using
    (sweepR table 4 [true] [] [true] [false] 1 eAtom n L R)
theorem eExit (L R : List Bool) :
    run0 table 4 ⟨4,true::L,false::true::false::true::R⟩ =
      some ⟨0,false::L,true::true::false::true::R⟩ := by rfl
theorem rightStart (n : Nat) (S R : List Bool) (hS : S.headD false=false) :
    run0 table (n+5)
      ⟨0,S,true::(rep [true] n++false::true::false::true::R)⟩ =
      some ⟨0,false::(rep [false] n++true::S.tail),true::true::false::true::R⟩ := by
  cases n with
  | zero => exact rightStartZero S R hS
  | succ k =>
    have H1 := enterE S (rep [true] k++false::true::false::true::R) hS
    have H2 := eSweep k (false::true::S.tail) (false::true::false::true::R)
    have H3 := eExit (rep [false] k++false::true::S.tail) R
    have H := join0 (join0 H1 H2) H3
    have he : rep [false] k++false::true::S.tail = rep [false] (k+1)++true::S.tail := by
      simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using
        congrArg (fun w => w++true::S.tail) (rep_snoc [false] k)
    rw [he,show 2+k+4=k+1+5 by omega] at H
    exact H

theorem rightFirst (L R : List Bool) :
    run0 table 6 ⟨0,false::L,true::true::false::true::R⟩ =
      some ⟨0,false::false::true::L,true::true::R⟩ := by rfl
theorem rightAtom (L R : List Bool) :
    run0 table 7 ⟨0,[false]++L,[true,true]++p101++R⟩ =
      some ⟨0,[false]++p001++L,[true,true]++R⟩ := by rfl
theorem rightSweep (k : Nat) (L R : List Bool) :
    run0 table (7*k) ⟨0,false::L,[true,true]++rep p101 k++R⟩ =
      some ⟨0,false::(rep p001 k++L),[true,true]++R⟩ :=
  sweepR table 0 [false] [true,true] p101 p001 7 rightAtom k L R
theorem finish (L : List Bool) :
    run0 table 4 ⟨0,false::L,[true,true]⟩ =
      some ⟨0,false::true::false::false::true::L,[]⟩ := by rfl
theorem rightReturn (k : Nat) (L : List Bool) :
    run0 table (6+7*k+4) ⟨0,false::L,true::true::false::true::rep p101 k⟩ =
      some (front (k+1) L) := by
  have H1 := rightFirst L (rep p101 k)
  have H2 := rightSweep k (false::true::L) []
  simp only [List.append_nil] at H2
  have H3 := finish (rep p001 k++false::true::L)
  have H := join0 (join0 H1 H2) H3
  have hrot : [true]++rep p001 k = rep p100 k++[true] :=
    rotate true [false,false] k
  have he : true::(rep p001 k++false::true::L) = rep p100 k++p101++L := by
    simpa only [p101,List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (fun w => w++false::true::L) hrot
  -- Rotate 1(001)^k to (100)^k1 before restoring the cap.
  have he' : false::true::false::false::true::(rep p001 k++false::true::L) =
      false::(rep p100 (k+1)++p101++L) := by
    change false::true::false::false::(true::(rep p001 k++false::true::L)) = _
    rw [he]
    rfl
  change run0 table (6+7*k+4) _ = some ⟨0,_,[]⟩
  rw [← he']
  exact H

theorem next (k : Nat) (L : List Bool) :
    ∃ t L', 0<t ∧ run0 table t (front k L) = some (front (k+1) L') := by
  obtain ⟨n,S,hL,hS⟩ := splitOnes L
  have H1 := leftReturn k L
  have H2 := onesSweep (n+1) S (false::rep p101 (k+1))
  have H3 := rightStart n S (rep p101 k) hS
  have H4 := rightReturn k (rep [false] n++true::S.tail)
  have H1' : run0 table (5*(k+1)) (front k L) =
      some ⟨0,rep [true] (n+1)++S,false::rep p101 (k+1)⟩ := by
    rw [hL] at H1
    rw [hL]
    exact H1
  have H := join0 (join0 (join0 H1' H2) H3) H4
  exact ⟨_,_,by omega,H⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_return table (fun z => ∃ k L, z = front k L) 7 _ _ m hm
  · exact ⟨front 0 [false],⟨0,[false],rfl⟩,entry⟩
  · intro z hz
    obtain ⟨k,L,rfl⟩ := hz
    obtain ⟨t,L',ht,H⟩ := next k L
    exact ⟨t,front (k+1) L',ht,⟨k+1,L',rfl⟩,H⟩
#print axioms next
#print axioms never
end BB6.Agent49.Box27D02V18BinaryCounter
