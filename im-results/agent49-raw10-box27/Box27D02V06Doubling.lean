import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D02V06Doubling
open BB6Coverage BB6Coverage.Agent31Pump

-- [8,3,11,6,13,13,2,19,23,0,f,12], f=3 or 4.
def table (v : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,0⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some none
  | 5,false => some (some ⟨true,v,0⟩)
  | 5,true => some (some ⟨true,true,2⟩)
  | _,_ => none

def U : List Bool := [true]
def Z : List Bool := [false]
def P : List Bool := [false,true]
def word (a m : Nat) := rep U (a+3) ++ rep P m
def front (a m : Nat) : Z0 := ⟨0,[],word a m⟩

theorem bOne (v : Bool) (L R : List Bool) :
    run0 (table v) 1 ⟨1,[true]++L,[]++U++R⟩ =
      some ⟨1,[true]++Z++L,[]++R⟩ := by rfl

theorem bStart (v : Bool) (a : Nat) (L R : List Bool) :
    run0 (table v) (a+3) ⟨0,false::L,rep U (a+3)++R⟩ =
      some ⟨1,true::(rep Z (a+2)++true::L),R⟩ := by
  have H1 : run0 (table v) 1 ⟨0,false::L,rep U (a+3)++R⟩ =
      some ⟨1,true::true::L,rep U (a+2)++R⟩ := by rfl
  have H2 := sweepR (table v) 1 [true] [] U Z 1 (bOne v) (a+2) (true::L) R
  have J := join0 H1 H2
  simpa only [List.nil_append,List.cons_append,List.append_assoc,Nat.one_mul,
    show 1+(a+2)=a+3 by omega] using J

theorem bCap (v : Bool) (L R : List Bool) :
    run0 (table v) 4 ⟨1,true::false::false::L,P++R⟩ =
      some ⟨0,false::false::false::L,true::true::R⟩ := by rfl
theorem bBlank (v : Bool) (L : List Bool) :
    run0 (table v) 4 ⟨1,true::false::false::L,[]⟩ =
      some ⟨0,false::false::false::L,[true]⟩ := by rfl
theorem pairStep (v : Bool) (L R : List Bool) :
    run0 (table v) 6 ⟨0,false::L,true::true::(P++R)⟩ =
      some ⟨0,false::(P++L),true::true::R⟩ := by rfl
theorem pairCap (v : Bool) (L : List Bool) :
    run0 (table v) 6 ⟨0,false::L,[true,true]⟩ =
      some ⟨0,false::(P++L),[true]⟩ := by rfl

theorem scanPairs (v : Bool) (m : Nat) (L : List Bool) :
    run0 (table v) (6*(m+1)) ⟨0,false::L,true::true::rep P m⟩ =
      some ⟨0,false::(rep P (m+1)++L),[true]⟩ := by
  induction m generalizing L with
  | zero => exact pairCap v L
  | succ m ih =>
    have H1 := pairStep v L (rep P m)
    have H2 := ih (P++L)
    have J := join0 H1 H2
    have hr : rep P (m+1+1)++L = rep P (m+1)++(P++L) := by
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [hr]
    simpa only [rep,List.append_assoc,show 6*(m+1+1)=6+6*(m+1) by omega] using J

theorem scanRight (v : Bool) (a m : Nat) (L : List Bool) :
    run0 (table v) (a+7+6*m) ⟨0,false::L,word a m⟩ =
      some ⟨0,false::(rep P m++rep Z (a+2)++true::L),[true]⟩ := by
  have H1 := bStart v a L (rep P m)
  cases m with
  | zero =>
    have H2 := bBlank v (rep Z a++true::L)
    have J := join0 H1 H2
    simpa only [word,rep,List.nil_append,List.cons_append,List.append_assoc,Z,
      Nat.mul_zero,Nat.add_zero,show a+3+4=a+7 by omega] using J
  | succ m =>
    have H2 := bCap v (rep Z a++true::L) (rep P m)
    have H3 := scanPairs v m (rep Z (a+2)++true::L)
    have J := join0 (join0 H1 H2) H3
    simpa only [word,List.append_assoc,show a+3+4+6*(m+1)=a+7+6*(m+1) by omega] using J

theorem dStart (v : Bool) (L : List Bool) :
    run0 (table v) 4 ⟨0,false::L,[true]⟩ =
      some ⟨3,true::L,P⟩ := by rfl
theorem dPair (v : Bool) (L R : List Bool) :
    run0 (table v) 4 ⟨3,true::(P++L),P++R⟩ =
      some ⟨3,true::L,P++P++R⟩ := by rfl
theorem dCap (v : Bool) (L R : List Bool) :
    run0 (table v) (if v then 5 else 3) ⟨3,true::false::false::L,P++R⟩ =
      some ⟨0,L,rep U 3++P++R⟩ := by cases v <;> rfl

theorem scanLeft (v : Bool) (m : Nat) (L R : List Bool) :
    run0 (table v) (4*m) ⟨3,true::(rep P m++L),P++R⟩ =
      some ⟨3,true::L,P++rep P m++R⟩ := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
    have H1 := dPair v (rep P m++L) R
    have H2 := ih (P++R)
    have J := join0 H1 H2
    have hr : P++rep P (m+1)++R = P++rep P m++(P++R) := by
      have h : rep P (m+1)=rep P m++P := by rw [rep_snoc]; rfl
      rw [h]
      simp only [List.append_assoc]
    rw [hr]
    simpa only [rep,List.append_assoc,show 4*(m+1)=4+4*m by omega] using J

-- One phase moves k surplus unary ones to left zeros; it increments
-- the number of alternating right blocks by one, for arbitrary left tail.
theorem phase (v : Bool) (a m : Nat) (L : List Bool) :
    ∃ t, 0<t ∧
      run0 (table v) t ⟨0,false::L,word a m⟩ =
        some ⟨0,rep Z a++true::L,word 0 (m+1)⟩ := by
  have H1 := scanRight v a m L
  have H2 := dStart v (rep P m++rep Z (a+2)++true::L)
  have H3 := scanLeft v m (rep Z (a+2)++true::L) []
  have H3' : run0 (table v) (4*m)
      ⟨3,true::(rep P m++rep Z (a+2)++true::L),P⟩ =
      some ⟨3,true::(rep Z (a+2)++true::L),P++rep P m⟩ := by
    simpa only [List.append_nil,List.append_assoc] using H3
  have H4 := dCap v (rep Z a++true::L) (rep P m)
  have J := join0 (join0 (join0 H1 H2) H3') H4
  refine ⟨a+7+6*m+4+4*m+(if v then 5 else 3),by cases v <;> omega,?_⟩
  simpa only [word,rep,List.append_nil,List.append_assoc] using J

theorem aOne (v : Bool) (a m : Nat) (L : List Bool) :
    run0 (table v) 1 ⟨0,true::L,word a m⟩ =
      some ⟨0,L,word (a+1) m⟩ := by rfl

def Rule (v : Bool) (a : Nat) : Prop :=
  ∀ (m : Nat) (L : List Bool), ∃ t, 0<t ∧
    run0 (table v) t ⟨0,false::L,word a m⟩ =
      some ⟨0,true::L,word a (m+2^a)⟩

-- Pop n pending zero cells, restoring one unary right bit at each pop.
-- The i-th pending cell uses a strictly smaller nested rule i<n.
theorem restore (v : Bool) (N : Nat) (small : ∀ i, i<N → Rule v i)
    (n : Nat) (h : n≤N) (m : Nat) (L : List Bool) :
    ∃ t, run0 (table v) t ⟨0,rep Z n++L,word 0 (m+1)⟩ =
      some ⟨0,L,word n (m+2^n)⟩ := by
  induction n generalizing L with
  | zero => exact ⟨0,by rfl⟩
  | succ n ih =>
    obtain ⟨t,H1⟩ := ih (by omega) (false::L)
    have H1' : run0 (table v) t ⟨0,rep Z (n+1)++L,word 0 (m+1)⟩ =
        some ⟨0,false::L,word n (m+2^n)⟩ := by
      have he : rep Z (n+1)++L = rep Z n++false::L := by
        have h : rep Z (n+1)=rep Z n++Z := by rw [rep_snoc]; rfl
        rw [h]
        simp only [List.append_assoc,Z,List.cons_append,List.nil_append]
      rw [he]
      exact H1
    obtain ⟨u,_,H2⟩ := small n (by omega) (m+2^n) L
    have hp : (m+2^n)+2^n=m+2^(n+1) := by rw [Nat.pow_succ]; omega
    rw [hp] at H2
    have H3 := aOne v n (m+2^(n+1)) L
    exact ⟨t+u+1,join0 (join0 H1' H2) H3⟩

theorem ruleStep (v : Bool) (a : Nat) (small : ∀ i, i<a → Rule v i) : Rule v a := by
  intro m L
  obtain ⟨t,ht,H1⟩ := phase v a m L
  obtain ⟨u,H2⟩ := restore v a small a (by omega) m (true::L)
  exact ⟨t+u,by omega,join0 H1 H2⟩

theorem nestedRule (v : Bool) (a : Nat) : Rule v a := by
  have all : ∀ N i, i≤N → Rule v i := by
    intro N
    induction N with
    | zero =>
      intro i hi
      apply ruleStep v i
      intro j hj
      omega
    | succ N ih =>
      intro i hi
      apply ruleStep v i
      intro j hj
      exact ih j (by omega)
  exact all a a (by omega)

theorem entry (v : Bool) :
    run0 (table v) (if v then 13 else 11) ⟨0,[],[]⟩ =
      some (front 0 1) := by cases v <;> rfl

theorem next (v : Bool) (a m : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t (front a m) =
      some (front (a+1) (m+2^a)) := by
  obtain ⟨t,ht,H1⟩ := nestedRule v a m []
  have H1' : run0 (table v) t (front a m) =
      some ⟨0,[true],word a (m+2^a)⟩ := by
    cases t with
    | zero => omega
    | succ t => exact H1
  have H2 := aOne v a (m+2^a) []
  exact ⟨t+1,by omega,join0 H1' H2⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  apply never_of_return (table v) (fun z => ∃ a b, z=front a b)
    (if v then 13 else 11) _ _ m hm
  · exact ⟨front 0 1,⟨0,1,rfl⟩,entry v⟩
  · intro z hz
    obtain ⟨a,b,rfl⟩ := hz
    obtain ⟨t,ht,H⟩ := next v a b
    exact ⟨t,front (a+1) (b+2^a),ht,⟨a+1,b+2^a,rfl⟩,H⟩

#print axioms never
#print axioms phase
#print axioms nestedRule
#print axioms next
end BB6.Agent49.Box27D02V06Doubling
