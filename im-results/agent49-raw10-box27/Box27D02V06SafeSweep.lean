import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D02V06SafeSweep
open BB6Coverage BB6Coverage.Agent31Pump

-- [8,24,11,6,13,13,2,17,15,e,4,0], e=2 or 10.
def table (variant : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,0⟩)
  | 3,true => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨false,true,if variant then 2 else 0⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some none
  | _,_ => none

-- B scans right until the next zero (including the implicit blank).
theorem bScan (v : Bool) (R : List Bool) (b : Bool) (L : List Bool) :
    ∃ t K S, run0 (table v) t ⟨1,b::L,R⟩ =
      some ⟨2,K,true::S⟩ := by
  induction R generalizing b L with
  | nil =>
    cases b
    · exact ⟨1,L,[],rfl⟩
    · exact ⟨2,false::L,[],rfl⟩
  | cons c R ih =>
    cases b
    · exact ⟨1,L,c::R,rfl⟩
    · have h : run0 (table v) 1 ⟨1,true::L,c::R⟩ =
          some ⟨1,c::false::L,R⟩ := by rfl
      obtain ⟨t,K,S,H⟩ := ih c (false::L)
      exact ⟨1+t,K,S,join0 h H⟩

theorem cToD (v : Bool) (L R : List Bool) :
    run0 (table v) 1 ⟨2,L,true::R⟩ =
      some ⟨3,L.tail,false::true::R⟩ := by
  cases L with
  | nil => rfl
  | cons b L => cases b <;> rfl

-- The only possible halting transition is F1. A1 is entered by a
-- controlled right sweep with a zero immediately to its right.
def pair : List Bool := [true,false]
def aRead (L R : List Bool) : Z0 := ⟨0,R.headD false::L,R.tail⟩

theorem aPair (v : Bool) (L R : List Bool) :
    run0 (table v) 2 (aRead L (pair++R)) =
      some (aRead (true::true::L) R) := by rfl

theorem pairScan (v : Bool) (k : Nat) (L R : List Bool) :
    ∃ t K, run0 (table v) t (aRead L (rep pair k++false::R)) =
      some ⟨0,false::K,R⟩ := by
  induction k generalizing L with
  | zero => exact ⟨0,L,rfl⟩
  | succ k ih =>
    have H1 := aPair v L (rep pair k++false::R)
    obtain ⟨t,K,H2⟩ := ih (true::true::L)
    have H1' : run0 (table v) 2 (aRead L (rep pair (k+1)++false::R)) =
        some (aRead (true::true::L) (rep pair k++false::R)) := by rfl
    exact ⟨2+t,K,join0 H1' H2⟩

theorem dZero (v : Bool) (L R : List Bool) (k : Nat) :
    ∃ t K S, run0 (table v) t ⟨3,false::L,rep pair k++false::R⟩ =
      some ⟨0,false::K,S⟩ := by
  have H1 : run0 (table v) 1 ⟨3,false::L,rep pair k++false::R⟩ =
      some (aRead (false::L) (rep pair k++false::R)) := by rfl
  obtain ⟨t,K,H2⟩ := pairScan v k (false::L) R
  exact ⟨1+t,K,R,join0 H1 H2⟩

theorem dBlank (v : Bool) (R : List Bool) (k : Nat) :
    ∃ t K S, run0 (table v) t ⟨3,[],rep pair k++false::R⟩ =
      some ⟨0,false::K,S⟩ := by
  have H1 : run0 (table v) 1 ⟨3,[],rep pair k++false::R⟩ =
      some (aRead [false] (rep pair k++false::R)) := by rfl
  obtain ⟨t,K,H2⟩ := pairScan v k [false] R
  exact ⟨1+t,K,R,join0 H1 H2⟩

theorem ePair (v : Bool) (L R : List Bool) (k : Nat) :
    run0 (table v) 2 ⟨3,true::false::L,rep pair k++false::R⟩ =
      some ⟨3,L,rep pair (k+1)++false::R⟩ := by rfl

theorem eBlank (v : Bool) (R : List Bool) (k : Nat) :
    run0 (table v) 2 ⟨3,[true],rep pair k++false::R⟩ =
      some ⟨3,[],rep pair (k+1)++false::R⟩ := by rfl

-- E1 selects A or C; the latter variant takes a two-step C0,D0 detour
-- and reaches exactly the same A0 configuration.
theorem eOne (v : Bool) (L R : List Bool) (k : Nat) :
    run0 (table v) (if v then 4 else 2) ⟨3,true::true::L,rep pair k++false::R⟩ =
      some ⟨0,false::false::L,rep pair k++false::R⟩ := by cases v <;> rfl

-- D/E scans left over pairs 10, pushing the same pairs onto the right.
-- Induction on the unprocessed finite left list suffices for termination.
theorem dReturn (v : Bool) (L R : List Bool) (k : Nat) :
    ∃ t K S, run0 (table v) t ⟨3,L,rep pair k++false::R⟩ =
      some ⟨0,false::K,S⟩ := by
  cases L with
  | nil => exact dBlank v R k
  | cons b L =>
    cases b
    · exact dZero v L R k
    · cases L with
      | nil =>
        have H1 := eBlank v R k
        obtain ⟨t,K,S,H2⟩ := dBlank v R (k+1)
        exact ⟨2+t,K,S,join0 H1 H2⟩
      | cons c L =>
        cases c
        · have H1 := ePair v L R k
          obtain ⟨t,K,S,H2⟩ := dReturn v L R (k+1)
          exact ⟨2+t,K,S,join0 H1 H2⟩
        · exact ⟨if v then 4 else 2,false::L,rep pair k++false::R,eOne v L R k⟩
termination_by L.length
decreasing_by simp; omega

-- Every A0 configuration, on arbitrary finite tape, has a positive
-- live return to another A0 configuration. No orbit grammar is needed.
theorem advance (v : Bool) (L R : List Bool) (h : L.headD false=false) :
    ∃ t K S, 0<t ∧ run0 (table v) t ⟨0,L,R⟩ =
      some ⟨0,false::K,S⟩ := by
  have H0 : run0 (table v) 1 ⟨0,L,R⟩ =
      some ⟨1,R.headD false::true::L.tail,R.tail⟩ := by
    cases L with
    | nil => rfl
    | cons b L => cases b <;> simp_all [run0,step0,table,move0]
  obtain ⟨t,K,S,H1⟩ := bScan v R.tail (R.headD false) (true::L.tail)
  have H2 := cToD v K S
  obtain ⟨u,K',S',H3⟩ := dReturn v K.tail (true::S) 0
  have H3' : run0 (table v) u ⟨3,K.tail,false::true::S⟩ =
      some ⟨0,false::K',S'⟩ := H3
  exact ⟨1+t+1+u,K',S',by omega,join0 (join0 (join0 H0 H1) H2) H3'⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  apply never_of_return (table v)
    (fun z => ∃ L R : List Bool, L.headD false=false ∧ z=⟨0,L,R⟩) 0 _ _ m hm
  · exact ⟨⟨0,[],[]⟩,⟨[],[],rfl,rfl⟩,rfl⟩
  · intro z hz
    obtain ⟨L,R,h,rfl⟩ := hz
    obtain ⟨t,K,S,ht,H⟩ := advance v L R h
    exact ⟨t,⟨0,false::K,S⟩,ht,⟨false::K,S,rfl,rfl⟩,H⟩

#print axioms advance
#print axioms never
end BB6.Agent49.Box27D02V06SafeSweep
