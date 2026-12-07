import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D03V06FourResidue
open BB6Coverage BB6Coverage.Agent31Pump

-- Literal [8,20,11,6,13,13,3,15,24,20,-1,12]; F0 is arbitrary.
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,0⟩)
  | 3,true => some (some ⟨true,false,3⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨true,true,2⟩)
  | _,_ => none
def U : List Bool := [true]
def Z : List Bool := [false]
def W (n m : Nat) (R : List Bool) := rep U n ++ false::(rep U m ++ R)

theorem rep_add (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    simp only [Nat.succ_add,rep,ih,List.append_assoc]

theorem bOne (L R : List Bool) :
    run0 table 1 ⟨1,[true]++L,[]++U++R⟩ =
      some ⟨1,[true]++Z++L,[]++R⟩ := by rfl

-- Read the first unary run and leave its pending zeros to the left.
theorem init (n m : Nat) (L R : List Bool) :
    run0 table (1+n+3) ⟨0,false::L,W (n+1) m R⟩ =
      some ⟨3,rep Z n++true::L,false::true::(rep U m++R)⟩ := by
  have H1 : run0 table 1 ⟨0,false::L,W (n+1) m R⟩ =
      some ⟨1,true::true::L,rep U n++false::(rep U m++R)⟩ := by rfl
  have H2 := sweepR table 1 [true] [] U Z 1 bOne n (true::L) (false::(rep U m++R))
  have H2' : run0 table n ⟨1,true::true::L,rep U n++false::(rep U m++R)⟩ =
      some ⟨1,true::(rep Z n++true::L),false::(rep U m++R)⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc,Nat.one_mul] using H2
  have H3 : run0 table 3 ⟨1,true::(rep Z n++true::L),false::(rep U m++R)⟩ =
      some ⟨3,rep Z n++true::L,false::true::(rep U m++R)⟩ := by rfl
  exact join0 (join0 H1 H2') H3

theorem eOne (L R : List Bool) :
    run0 table 1 ⟨4,[true]++L,[]++U++R⟩ =
      some ⟨4,[true]++U++L,[]++R⟩ := by rfl
theorem dOne (L R : List Bool) :
    run0 table 1 ⟨3,[]++U++L,[]++R⟩ =
      some ⟨3,[]++L,[]++U++R⟩ := by rfl

-- A1/E/F1/C/D restores the first run, transfers three extra ones into it,
-- and spends two ones of the second run, stopping at D on the untouched tail.
theorem secondCore (n m : Nat) (L R : List Bool) :
    run0 table (1+n+4+(n+4)) ⟨0,true::L,W (n+1) (m+2) R⟩ =
      some ⟨3,L,W (n+4) m R⟩ := by
  have H1 : run0 table 1 ⟨0,true::L,W (n+1) (m+2) R⟩ =
      some ⟨4,true::true::L,rep U n++false::true::true::(rep U m++R)⟩ := by rfl
  have H2 := sweepR table 4 [true] [] U U 1 eOne n (true::L) (false::true::true::(rep U m++R))
  have H2' : run0 table n ⟨4,true::true::L,rep U n++false::true::true::(rep U m++R)⟩ =
      some ⟨4,true::(rep U n++true::L),false::true::true::(rep U m++R)⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc,Nat.one_mul] using H2
  have H3 : run0 table 4 ⟨4,true::(rep U n++true::L),false::true::true::(rep U m++R)⟩ =
      some ⟨3,rep U (n+4)++L,false::(rep U m++R)⟩ := by
    have H : run0 table 4 ⟨4,true::(rep U n++true::L),false::true::true::(rep U m++R)⟩ =
        some ⟨3,true::true::true::(rep U n++true::L),false::(rep U m++R)⟩ := by rfl
    have he : rep U n++true::L = true::(rep U n++L) := by
      simpa only [U,List.cons_append,List.nil_append,List.append_assoc] using
        congrArg (fun x => x++L) (rep_snoc U n)
    have hr : true::true::true::(rep U n++true::L) = rep U (n+4)++L := by
      rw [he]
      rfl
    rw [hr] at H
    exact H
  have H4 := sweepL table 3 [] [] U U 1 dOne (n+4) L (false::(rep U m++R))
  have H4' : run0 table (n+4) ⟨3,rep U (n+4)++L,false::(rep U m++R)⟩ =
      some ⟨3,L,W (n+4) m R⟩ := by
    simpa only [W,List.nil_append,List.append_assoc,Nat.one_mul] using H4
  exact join0 (join0 (join0 H1 H2') H3) H4'

theorem second (n m : Nat) (b : Bool) (L R : List Bool) :
    run0 table (1+n+4+(n+4)+1) ⟨0,true::b::L,W (n+1) (m+2) R⟩ =
      some ⟨if b then 3 else 0,L,W (n+5) m R⟩ := by
  have H1 := secondCore n m (b::L) R
  have H2 : run0 table 1 ⟨3,b::L,W (n+4) m R⟩ =
      some ⟨if b then 3 else 0,L,W (n+5) m R⟩ := by cases b <;> rfl
  exact join0 H1 H2

def R1 (j : Nat) : Prop :=
  ∀ (m : Nat) (L R : List Bool), ∃ t, 0<t ∧
    run0 table t ⟨0,false::L,W (4*j+1) (m+1) R⟩ =
      some ⟨3,L,W (4*j+1) (m+2) R⟩
def R2 (j : Nat) : Prop :=
  ∀ (m : Nat) (L R : List Bool), ∃ t, 0<t ∧
    run0 table t ⟨0,false::L,W (4*j+2) (m+1) R⟩ =
      some ⟨0,true::L,W (4*j+1) (m+2) R⟩
def Blocks (j : Nat) : Prop :=
  ∀ (m : Nat) (L R : List Bool), ∃ t,
    run0 table t ⟨0,rep Z (4*j)++L,W 1 (m+1) R⟩ =
      some ⟨0,L,W (4*j+1) (m+1) R⟩

theorem r1Zero : R1 0 := by
  intro m L R
  have H1 := init 0 (m+1) L R
  have H2 : run0 table 1 ⟨3,true::L,false::true::(rep U (m+1)++R)⟩ =
      some ⟨3,L,W 1 (m+2) R⟩ := by rfl
  exact ⟨5,by decide,join0 H1 H2⟩

theorem r2OfBlocks (j : Nat) (hb : Blocks j) : R2 j := by
  intro m L R
  have H1 := init (4*j+1) (m+1) L R
  have H2 : run0 table 1 ⟨3,rep Z (4*j+1)++true::L,false::true::(rep U (m+1)++R)⟩ =
      some ⟨0,rep Z (4*j)++true::L,W 1 (m+2) R⟩ := by rfl
  obtain ⟨t,H3⟩ := hb (m+1) (true::L) R
  exact ⟨1+(4*j+1)+3+1+t,by omega,join0 (join0 H1 H2) H3⟩

-- A four-zero block uses the odd and even return at the same smaller
-- index, then the second sweep. This is the induction-enabling rule.
theorem block (j : Nat) (h1 : R1 j) (h2 : R2 j) (m : Nat) (L R : List Bool) :
    ∃ t, run0 table t ⟨0,false::false::false::false::L,W (4*j+1) (m+1) R⟩ =
      some ⟨0,L,W (4*j+5) (m+1) R⟩ := by
  obtain ⟨t,_,H1⟩ := h1 m (false::false::false::L) R
  have H2 : run0 table 1 ⟨3,false::false::false::L,W (4*j+1) (m+2) R⟩ =
      some ⟨0,false::false::L,W (4*j+2) (m+2) R⟩ := by rfl
  obtain ⟨u,_,H3⟩ := h2 (m+1) (false::L) R
  have H4 := second (4*j) (m+1) false L R
  exact ⟨t+1+u+(1+4*j+4+(4*j+4)+1),join0 (join0 (join0 H1 H2) H3) H4⟩

theorem blocksSucc (j : Nat) (hb : Blocks j) (h1 : R1 j) (h2 : R2 j) :
    Blocks (j+1) := by
  intro m L R
  obtain ⟨t,H1⟩ := hb m (false::false::false::false::L) R
  obtain ⟨u,H2⟩ := block j h1 h2 m L R
  have he : 4*(j+1)=4*j+4 := by omega
  have he' : 4*(j+1)+1=4*j+5 := by omega
  refine ⟨t+u,?_⟩
  rw [he',he,rep_add]
  simpa only [Z,rep,List.cons_append,List.nil_append,List.append_assoc] using join0 H1 H2

theorem r1Succ (j : Nat) (hb : Blocks j) (h1 : R1 j) (h2 : R2 j) : R1 (j+1) := by
  intro m L R
  have H1 := init (4*j+4) (m+1) L R
  have H2 : run0 table 1 ⟨3,rep Z (4*j+4)++true::L,false::true::(rep U (m+1)++R)⟩ =
      some ⟨0,rep Z (4*j+3)++true::L,W 1 (m+2) R⟩ := by rfl
  obtain ⟨t,H3⟩ := hb (m+1) (false::false::false::true::L) R
  have H3' : run0 table t ⟨0,rep Z (4*j+3)++true::L,W 1 (m+2) R⟩ =
      some ⟨0,false::false::false::true::L,W (4*j+1) (m+2) R⟩ := by
    rw [rep_add]
    simpa only [Z,rep,List.cons_append,List.nil_append,List.append_assoc] using H3
  obtain ⟨u,_,H4⟩ := h1 (m+1) (false::false::true::L) R
  have H5 : run0 table 1 ⟨3,false::false::true::L,W (4*j+1) (m+3) R⟩ =
      some ⟨0,false::true::L,W (4*j+2) (m+3) R⟩ := by rfl
  obtain ⟨v,_,H6⟩ := h2 (m+2) (true::L) R
  have H7 := second (4*j) (m+2) true L R
  have J := join0 (join0 (join0 (join0 (join0 (join0 H1 H2) H3') H4) H5) H6) H7
  refine ⟨1+(4*j+4)+3+1+t+u+1+v+(1+4*j+4+(4*j+4)+1),by omega,?_⟩
  simpa [show 4*(j+1)+1=4*j+5 by omega, show 4*j+4+1=4*j+5 by omega] using J

theorem allRules (j : Nat) : Blocks j ∧ R1 j ∧ R2 j := by
  induction j with
  | zero =>
    have hb : Blocks 0 := by intro m L R; exact ⟨0,rfl⟩
    exact ⟨hb,r1Zero,r2OfBlocks 0 hb⟩
  | succ j ih =>
    obtain ⟨hb,h1,h2⟩ := ih
    have hn := blocksSucc j hb h1 h2
    exact ⟨hn,r1Succ j hb h1 h2,r2OfBlocks (j+1) hn⟩

-- The two other residue classes follow from the same block theorem.
theorem r3 (j m : Nat) (L R : List Bool) :
    ∃ t, 0<t ∧ run0 table t ⟨0,false::L,W (4*j+3) (m+1) R⟩ =
      some ⟨3,L,W (4*j+2) (m+3) R⟩ := by
  obtain ⟨hb,h1,_⟩ := allRules j
  have H1 := init (4*j+2) (m+1) L R
  have H2 : run0 table 1 ⟨3,rep Z (4*j+2)++true::L,false::true::(rep U (m+1)++R)⟩ =
      some ⟨0,rep Z (4*j+1)++true::L,W 1 (m+2) R⟩ := by rfl
  obtain ⟨t,H3⟩ := hb (m+1) (false::true::L) R
  have H3' : run0 table t ⟨0,rep Z (4*j+1)++true::L,W 1 (m+2) R⟩ =
      some ⟨0,false::true::L,W (4*j+1) (m+2) R⟩ := by
    rw [rep_add]
    simpa only [Z,rep,List.cons_append,List.nil_append,List.append_assoc] using H3
  obtain ⟨u,_,H4⟩ := h1 (m+1) (true::L) R
  have H5 : run0 table 1 ⟨3,true::L,W (4*j+1) (m+3) R⟩ =
      some ⟨3,L,W (4*j+2) (m+3) R⟩ := by rfl
  exact ⟨1+(4*j+2)+3+1+t+u+1,by omega,join0 (join0 (join0 (join0 H1 H2) H3') H4) H5⟩

theorem r4 (j m : Nat) (L R : List Bool) :
    ∃ t, 0<t ∧ run0 table t ⟨0,false::L,W (4*j+4) (m+1) R⟩ =
      some ⟨0,true::L,W (4*j+2) (m+3) R⟩ := by
  obtain ⟨hb,h1,_⟩ := allRules j
  have H1 := init (4*j+3) (m+1) L R
  have H2 : run0 table 1 ⟨3,rep Z (4*j+3)++true::L,false::true::(rep U (m+1)++R)⟩ =
      some ⟨0,rep Z (4*j+2)++true::L,W 1 (m+2) R⟩ := by rfl
  obtain ⟨t,H3⟩ := hb (m+1) (false::false::true::L) R
  have H3' : run0 table t ⟨0,rep Z (4*j+2)++true::L,W 1 (m+2) R⟩ =
      some ⟨0,false::false::true::L,W (4*j+1) (m+2) R⟩ := by
    rw [rep_add]
    simpa only [Z,rep,List.cons_append,List.nil_append,List.append_assoc] using H3
  obtain ⟨u,_,H4⟩ := h1 (m+1) (false::true::L) R
  have H5 : run0 table 1 ⟨3,false::true::L,W (4*j+1) (m+3) R⟩ =
      some ⟨0,true::L,W (4*j+2) (m+3) R⟩ := by rfl
  exact ⟨1+(4*j+3)+3+1+t+u+1,by omega,join0 (join0 (join0 (join0 H1 H2) H3') H4) H5⟩

def front (j : Nat) : Z0 := ⟨0,[],W (4*j+1) 1 []⟩
theorem entry : run0 table 4 ⟨0,[],[]⟩ = some (front 0) := by rfl
theorem next (j : Nat) :
    ∃ t, 0<t ∧ run0 table t (front j) = some (front (j+1)) := by
  obtain ⟨_,h1,h2⟩ := allRules j
  obtain ⟨t,ht,H1⟩ := h1 0 [] []
  have H1' : run0 table t (front j) = some ⟨3,[],W (4*j+1) 2 []⟩ := by
    cases t with
    | zero => omega
    | succ t => exact H1
  have H2 : run0 table 1 ⟨3,[],W (4*j+1) 2 []⟩ =
      some ⟨0,[],W (4*j+2) 2 []⟩ := by rfl
  obtain ⟨u,hu,H3⟩ := h2 1 [] []
  have H3' : run0 table u ⟨0,[],W (4*j+2) 2 []⟩ =
      some ⟨0,[true],W (4*j+1) 3 []⟩ := by
    cases u with
    | zero => omega
    | succ u => exact H3
  have H4 := secondCore (4*j) 1 [] []
  have H5 : run0 table 1 ⟨3,[],W (4*j+4) 1 []⟩ =
      some ⟨0,[],W (4*j+5) 1 []⟩ := by rfl
  refine ⟨t+1+u+(1+4*j+4+(4*j+4))+1,by omega,?_⟩
  simpa only [front,show 4*(j+1)+1=4*j+5 by omega] using
    join0 (join0 (join0 (join0 H1' H2) H3') H4) H5

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_return table (fun z => ∃ j, z=front j) 4
  · exact ⟨front 0,⟨0,rfl⟩,entry⟩
  · intro z hz
    obtain ⟨j,rfl⟩ := hz
    obtain ⟨t,ht,H⟩ := next j
    exact ⟨t,front (j+1),ht,⟨j+1,rfl⟩,H⟩
  · exact hm
#print axioms allRules
#print axioms r3
#print axioms r4
#print axioms next
#print axioms never
end BB6.Agent49.Box27D03V06FourResidue
