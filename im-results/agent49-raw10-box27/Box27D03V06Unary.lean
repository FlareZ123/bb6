import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D03V06Unary
open BB6Coverage BB6Coverage.Agent31Pump
def table (v : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,0⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,true,if v then 4 else 3⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none
def I : List Bool := [true,true]
def Z : List Bool := [false,false]
def P : List Bool := [true,false]
def Q : List Bool := [false,true]
def W (k : Nat) (R : List Bool) := true::(rep I k ++ false::true::R)
theorem wSucc (k : Nat) (R : List Bool) : W (k+1) R = true::true::W k R := by rfl
def Rule (v : Bool) (k : Nat) := ∀ L R : List Bool,
  ∃ t, 0<t ∧ run0 (table v) t ⟨0,false::L,W k R⟩ = some ⟨0,true::L,W k R⟩

theorem bPair (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨1,[true]++L,[]++I++R⟩ =
      some ⟨1,[true]++Z++L,[]++R⟩ := by rfl
theorem init (v : Bool) (k : Nat) (L R : List Bool) :
    run0 (table v) (1+2*k+3) ⟨0,false::L,W k R⟩ =
      some ⟨3,rep Z k ++ true::L,false::true::true::R⟩ := by
  have H1 : run0 (table v) 1 ⟨0,false::L,W k R⟩ =
      some ⟨1,true::true::L,rep I k ++ false::true::R⟩ := by rfl
  have H2 := sweepR (table v) 1 [true] [] I Z 2 (bPair v) k (true::L) (false::true::R)
  have H3 : run0 (table v) 3 ⟨1,true::(rep Z k ++ true::L),false::true::R⟩ =
      some ⟨3,rep Z k ++ true::L,false::true::true::R⟩ := by rfl
  exact join0 (join0 H1 H2) H3

theorem aPair (v : Bool) (i : Nat) (L R : List Bool) :
    run0 (table v) 2 ⟨0,true::false::L,W i R⟩ =
      some ⟨0,L,W (i+1) R⟩ := by rfl
theorem fill (v : Bool) (k : Nat) (small : ∀ i, i<k → Rule v i)
    (j i : Nat) (h : i+j≤k) (L R : List Bool) :
    ∃ t, run0 (table v) t ⟨0,rep Z j++L,W i R⟩ =
      some ⟨0,L,W (i+j) R⟩ := by
  induction j generalizing i L with
  | zero => exact ⟨0,by simp [rep,run0]⟩
  | succ j ih =>
    obtain ⟨t,_,H1⟩ := small i (by omega) (false::(rep Z j++L)) R
    have H2 := aPair v i (rep Z j++L) R
    obtain ⟨u,H3⟩ := ih (i+1) (by omega) L
    have H := join0 (join0 H1 H2) H3
    refine ⟨t+2+u,?_⟩
    simpa only [rep,Z,List.cons_append,List.nil_append,List.append_assoc,
      show i+1+j=i+(j+1) by omega] using H

theorem emit (v : Bool) (j i : Nat) (L R : List Bool) :
    run0 (table v) (2*j) ⟨0,rep P j++L,W i R⟩ =
      some ⟨0,L,W (i+j) R⟩ := by
  induction j generalizing i L with
  | zero => simp [rep,run0]
  | succ j ih =>
    have H1 := aPair v i (rep P j++L) R
    have H2 := ih (i+1) L
    have H := join0 H1 H2
    simpa only [rep,P,List.cons_append,List.nil_append,List.append_assoc,
      show 2*(j+1)=2+2*j by omega,show i+1+j=i+(j+1) by omega] using H

theorem ePairF (L R : List Bool) :
    run0 (table false) 2 ⟨4,[true,true]++L,[]++I++R⟩ =
      some ⟨4,[true,true]++Q++L,[]++R⟩ := by rfl
theorem ePairT (L R : List Bool) :
    run0 (table true) 2 ⟨4,[true]++L,[]++I++R⟩ =
      some ⟨4,[true]++Z++L,[]++R⟩ := by rfl
theorem shiftQ (k : Nat) (L : List Bool) :
    true::(rep Q k++L) = rep P k++true::L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,Q,P,List.cons_append,List.nil_append]
    exact congrArg (fun x => true::false::x) ih

theorem wTail (k : Nat) (R : List Bool) : W k (true::R) = rep I k ++ ([true,false,true,true] ++ R) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wSucc,ih]; rfl

theorem returnAux (v : Bool) (k : Nat) (small : ∀ i, i<k+1 → Rule v i)
    (L R : List Bool) :
    ∃ t, run0 (table v) t ⟨3,true::L,true::W k (true::R)⟩ =
      some ⟨0,true::L,W (k+1) R⟩ := by
  cases v
  · have H0 : run0 (table false) 1 ⟨3,true::L,true::W k (true::R)⟩ =
        some ⟨4,true::true::L,W k (true::R)⟩ := by rfl
    have hw := wTail k R
    rw [hw] at H0
    have H1 := sweepR (table false) 4 [true,true] [] I Q 2 ePairF k L ([true,false,true,true]++R)
    have H2 : run0 (table false) 5 ⟨4,[true,true]++rep Q k++L,[true,false,true,true]++R⟩ =
        some ⟨0,true::false::true::(rep Q k++L),W 0 R⟩ := by rfl
    simp only [List.nil_append,List.append_assoc] at H1 H0 H2
    have H := join0 (join0 H0 H1) H2
    rw [shiftQ] at H
    have H3 := emit false (k+1) 0 (true::L) R
    have H' : run0 (table false) (1+2*k+5) ⟨3,true::L,true::W k (true::R)⟩ =
        some ⟨0,rep P (k+1)++true::L,W 0 R⟩ := by simpa only [rep,P,List.cons_append,List.nil_append,wTail,List.append_assoc] using H
    exact ⟨1+2*k+5+2*(k+1),by simpa only [Nat.zero_add] using join0 H' H3⟩
  · have H0 : run0 (table true) 1 ⟨3,true::L,true::W k (true::R)⟩ =
        some ⟨4,true::true::L,W k (true::R)⟩ := by rfl
    have hw := wTail k R
    rw [hw] at H0
    have H1 := sweepR (table true) 4 [true] [] I Z 2 ePairT k (true::L) ([true,false,true,true]++R)
    have H2 : run0 (table true) 5 ⟨4,true::(rep Z k++true::L),[true,false,true,true]++R⟩ =
        some ⟨0,rep Z (k+1)++true::L,W 0 R⟩ := by rfl
    obtain ⟨t,H3⟩ := fill true (k+1) small (k+1) 0 (by omega) (true::L) R
    simp only [List.nil_append,List.append_assoc] at H1 H0 H2
    exact ⟨1+2*k+5+t,by simpa only [Nat.zero_add,wTail,List.append_assoc] using join0 (join0 (join0 H0 H1) H2) H3⟩

theorem shiftZ (k : Nat) (L : List Bool) :
    false::(rep Z k++true::L) = rep Z k++false::true::L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,Z,List.cons_append,List.nil_append]
    exact congrArg (fun x => false::false::x) ih

theorem nestedStep (v : Bool) (k : Nat) (ih : ∀ i, i<k → Rule v i) : Rule v k := by
  intro L R
  have H0 := init v k L R
  cases k with
  | zero =>
    have H1 : run0 (table v) 4 ⟨3,true::L,false::true::true::R⟩ =
        some ⟨0,true::L,W 0 R⟩ := by cases v <;> rfl
    exact ⟨8,by decide,join0 H0 H1⟩
  | succ k =>
    have H1 : run0 (table v) 1 ⟨3,rep Z (k+1)++true::L,false::true::true::R⟩ =
        some ⟨0,false::(rep Z k++true::L),W 0 (true::R)⟩ := by rfl
    -- Consume the first k zero pairs, then the remaining odd zero.
    have H1' : run0 (table v) 1 ⟨3,rep Z (k+1)++true::L,false::true::true::R⟩ =
        some ⟨0,rep Z k++false::true::L,W 0 (true::R)⟩ := by
      rw [← shiftZ]; exact H1
    obtain ⟨t,H2⟩ := fill v (k+1) ih k 0 (by omega) (false::true::L) (true::R)
    have H2' : run0 (table v) t ⟨0,rep Z k++false::true::L,W 0 (true::R)⟩ =
        some ⟨0,false::true::L,W k (true::R)⟩ := by simpa only [Nat.zero_add] using H2
    obtain ⟨u,_,H3⟩ := ih k (by omega) (true::L) (true::R)
    have H4 : run0 (table v) 1 ⟨0,true::true::L,W k (true::R)⟩ =
        some ⟨3,true::L,true::W k (true::R)⟩ := by rfl
    obtain ⟨s,H5⟩ := returnAux v k ih L R
    exact ⟨1+2*(k+1)+3+1+t+u+1+s,by omega,join0 (join0 (join0 (join0 (join0 H0 H1') H2') H3) H4) H5⟩

theorem nested (v : Bool) (k : Nat) : Rule v k := by
  have all : ∀ n i, i≤n → Rule v i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      apply nestedStep v i
      intro j hj
      omega
    | succ n ih =>
      intro i hi
      apply nestedStep v i
      intro j hj
      exact ih j (by omega)
  exact all k k (by omega)

theorem front (v : Bool) (k : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t ⟨0,[],W k []⟩ = some ⟨0,[],W (k+1) []⟩ := by
  obtain ⟨t,ht,H⟩ := nested v k [] []
  cases t with
  | zero => omega
  | succ t =>
    have H' : run0 (table v) (t+1) ⟨0,[],W k []⟩ = some ⟨0,[true],W k []⟩ := by exact H
    have H2 : run0 (table v) 2 ⟨0,[true],W k []⟩ = some ⟨0,[],W (k+1) []⟩ := by rfl
    exact ⟨t+1+2,by omega,join0 H' H2⟩
theorem entry (v : Bool) : run0 (table v) 4 ⟨0,[],[]⟩ = some ⟨0,[],W 0 []⟩ := by rfl

/-- Both partial tables never query F0, for every completion of that slot. -/
theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  apply never_of_return (table v) (fun z => ∃ k, z = ⟨0,[],W k []⟩) 4
  · exact ⟨⟨0,[],W 0 []⟩,⟨0,rfl⟩,entry v⟩
  · intro z hz
    obtain ⟨k,rfl⟩ := hz
    obtain ⟨t,ht,h⟩ := front v k
    exact ⟨t,⟨0,[],W (k+1) []⟩,ht,⟨k+1,rfl⟩,h⟩
  · exact hm
#print axioms nested
#print axioms front
#print axioms never
end BB6.Agent49.Box27D03V06Unary
