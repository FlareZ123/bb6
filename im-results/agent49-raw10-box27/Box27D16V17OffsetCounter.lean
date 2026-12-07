import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D16V17OffsetCounter
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0, false => some (some ⟨true,true,1⟩)
  | 1, false => some (some ⟨true,false,2⟩)
  | 1, true => some (some ⟨true,true,5⟩)
  | 2, false => some (some ⟨false,false,3⟩)
  | 2, true => some (some ⟨false,false,3⟩)
  | 3, false => some (some ⟨true,true,3⟩)
  | 3, true => some (some ⟨false,false,4⟩)
  | 4, false => some (some ⟨false,true,5⟩)
  | 4, true => some (some ⟨false,false,4⟩)
  | 5, false => some (some ⟨true,false,4⟩)
  | 5, true => some (some ⟨true,true,0⟩)
  | _,_ => none

def one (n : Nat) := List.replicate n true
def zero (n : Nat) := List.replicate n false
def base : List Bool := [true,false]
def cap : List Bool := [false,true]
def front (S : List Bool) : Z0 := ⟨3,base,cap++S⟩
def stack (k : Nat) : List Bool := one (3*k+1)++[false]
def phase (k : Nat) (R : List Bool) : Z0 := ⟨5,stack k,R⟩
def pad (k : Nat) (R : List Bool) := zero (3*k)++R

inductive Good : List Bool → Prop
  | empty : Good []
  | short : Good [false,true]
  | cap (b : Bool) : Good [false,b,true]
  | digit (a b : Bool) (R : List Bool) : Good R → Good (false::a::b::R)
inductive FrontGood : List Bool → Prop
  | empty : FrontGood []
  | bit (b : Bool) (R : List Bool) : Good R → FrontGood (b::R)

theorem entry : run0 table 15 ⟨0,[],[]⟩ = some (front []) := by rfl
theorem enter (S : List Bool) :
    run0 table 4 (front S) = some (phase 0 (cap++S)) := by rfl
theorem pushAtom (L R : List Bool) :
    run0 table 3 ⟨5,true::L,false::true::true::R⟩ =
      some ⟨5,true::true::true::true::L,R⟩ := by rfl
theorem stop0Atom (L R : List Bool) :
    run0 table 4 ⟨5,true::L,false::false::R⟩ =
      some ⟨3,true::L,cap++R⟩ := by rfl
theorem stopEmptyAtom (L : List Bool) :
    run0 table 4 ⟨5,true::L,[]⟩ =
      some ⟨3,true::L,cap⟩ := by rfl
theorem stop1Atom (L R : List Bool) :
    run0 table 4 ⟨5,true::L,false::true::false::R⟩ =
      some ⟨4,true::true::true::L,true::R⟩ := by rfl
theorem stopShortAtom (L : List Bool) :
    run0 table 4 ⟨5,true::L,[false,true]⟩ =
      some ⟨4,true::true::true::L,[true]⟩ := by rfl
theorem dAtom (L R : List Bool) :
    run0 table 1 ⟨3,true::L,R⟩ = some ⟨4,L,false::R⟩ := by rfl
theorem eAtom (L R : List Bool) :
    run0 table 1 ⟨4,true::L,R⟩ = some ⟨4,L,false::R⟩ := by rfl
theorem rebuild (R : List Bool) :
    run0 table 7 ⟨4,[false],false::false::false::R⟩ =
      some (front R) := by rfl

theorem zero_snoc (n : Nat) (L : List Bool) :
    zero (n+1) ++ L = zero n ++ false::L := by
  unfold zero
  rw [List.replicate_succ']
  simp [List.append_assoc]

theorem eSweep (n : Nat) (R : List Bool) :
    run0 table n ⟨4,one n++[false],R⟩ =
      some ⟨4,[false],zero n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have H := join0 (eAtom (one n++[false]) R) (ih (false::R))
    rw [← zero_snoc] at H
    simpa [one,List.replicate_succ,Nat.add_comm] using H

theorem carrySat (k : Nat) (R : List Bool) :
    run0 table 3 (phase k (false::true::true::R)) =
      some (phase (k+1) R) := by
  have H := pushAtom (one (3*k)++[false]) R
  have he : 3*(k+1)+1 = 3*k+1+1+1+1 := by omega
  simpa [phase,stack,one,he,List.replicate_succ] using H

theorem padGood (k : Nat) (R : List Bool) (h : Good R) : Good (pad k R) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have he : 3*(k+1) = 3*k+1+1+1 := by omega
    simpa [pad,zero,he,List.replicate_succ] using Good.digit false false (pad k R) ih

theorem retD (k : Nat) (R : List Bool) :
    run0 table (1+3*(k+1)+7) ⟨3,stack (k+1),cap++R⟩ =
      some (front (false::pad k (false::true::R))) := by
  have h1 := dAtom (one (3*(k+1))++[false]) (cap++R)
  have h2 := eSweep (3*(k+1)) (false::cap++R)
  have H := join0 h1 h2
  have he : zero (3*(k+1)) ++ (false::cap++R) =
      false::false::false::false::pad k (false::true::R) := by
    have h : 3*(k+1) = 3*k+1+1+1 := by omega
    rw [h]
    change zero (3*k+1+1+1) ++ (false::false::true::R) = _
    rw [← zero_snoc (3*k+1+1+1) (false::true::R)]
    simp [pad,zero,List.replicate_succ]
  rw [he] at H
  exact join0 H (rebuild _)

theorem ret0 (k : Nat) (R : List Bool) :
    run0 table (4+(1+3*(k+1)+7)) (phase (k+1) (false::false::R)) =
      some (front (false::pad k (false::true::R))) := by
  have h := stop0Atom (one (3*(k+1))++[false]) R
  exact join0 h (retD k R)

theorem retEmpty (k : Nat) :
    run0 table (4+(1+3*(k+1)+7)) (phase (k+1) []) =
      some (front (false::pad k [false,true])) := by
  have h := stopEmptyAtom (one (3*(k+1))++[false])
  exact join0 h (retD k [])

theorem retE (k : Nat) (R : List Bool) :
    run0 table (3*(k+1)+3+7) ⟨4,one (3*(k+1)+3)++[false],true::R⟩ =
      some (front (false::pad k (false::false::true::R))) := by
  have H := eSweep (3*(k+1)+3) (true::R)
  have he : zero (3*(k+1)+3)++true::R =
      false::false::false::false::pad k (false::false::true::R) := by
    have h : 3*(k+1)+3 = 3*k+1+1+1+1+1+1 := by omega
    rw [h]
    rw [zero_snoc,zero_snoc]
    simp [pad,zero,List.replicate_succ]
  rw [he] at H
  exact join0 H (rebuild _)

theorem ret1 (k : Nat) (R : List Bool) :
    run0 table (4+(3*(k+1)+3+7)) (phase (k+1) (false::true::false::R)) =
      some (front (false::pad k (false::false::true::R))) := by
  have h := stop1Atom (one (3*(k+1))++[false]) R
  exact join0 h (retE k R)
theorem retShort (k : Nat) :
    run0 table (4+(3*(k+1)+3+7)) (phase (k+1) [false,true]) =
      some (front (false::pad k [false,false,true])) := by
  have h := stopShortAtom (one (3*(k+1))++[false])
  exact join0 h (retE k [])

theorem carryReturn (k : Nat) (R : List Bool) (h : Good R) :
    ∃ t S, 0<t ∧ FrontGood S ∧ run0 table t (phase (k+1) R) = some (front S) := by
  induction h generalizing k with
  | empty => exact ⟨_,_,by omega,FrontGood.bit false _ (padGood k _ Good.short),retEmpty k⟩
  | short => exact ⟨_,_,by omega,FrontGood.bit false _ (padGood k _ (Good.cap false)),retShort k⟩
  | cap b =>
    cases b
    · exact ⟨_,_,by omega,FrontGood.bit false _ (padGood k _ (Good.cap true)),ret0 k [true]⟩
    · exact ⟨3+(4+(1+3*(k+1+1)+7)),_,by omega,
        FrontGood.bit false _ (padGood (k+1) _ Good.short),
        join0 (carrySat (k+1) []) (retEmpty (k+1))⟩
  | digit a b R h ih =>
    cases a
    · exact ⟨_,_,by omega,FrontGood.bit false _ (padGood k _ (Good.digit true b R h)),ret0 k (b::R)⟩
    · cases b
      · exact ⟨_,_,by omega,FrontGood.bit false _ (padGood k _ (Good.digit false true R h)),ret1 k R⟩
      · obtain ⟨t,S,ht,hg,hr⟩ := ih (k+1)
        exact ⟨3+t,S,by omega,hg,join0 (carrySat (k+1) R) hr⟩

theorem lowEmpty : run0 table 14 (phase 0 cap) = some (front [true]) := by rfl
theorem lowZero (R : List Bool) :
    run0 table 14 (phase 0 (cap++false::R)) = some (front (true::R)) := by rfl

theorem next (S : List Bool) (h : FrontGood S) :
    ∃ t S', 0<t ∧ FrontGood S' ∧ run0 table t (front S) = some (front S') := by
  cases h with
  | empty => exact ⟨18,_,by omega,FrontGood.bit true _ Good.empty,join0 (enter []) lowEmpty⟩
  | bit b R h =>
    cases b
    · exact ⟨18,_,by omega,FrontGood.bit true _ h,join0 (enter (false::R)) (lowZero R)⟩
    · obtain ⟨t,S',ht,hg,hr⟩ := carryReturn 0 R h
      exact ⟨4+(3+t),S',by omega,hg,join0 (enter (true::R)) (join0 (carrySat 0 R) hr)⟩

theorem arbitrary (n : Nat) :
    ∃ t S, n≤t ∧ FrontGood S ∧ run0 table t ⟨0,[],[]⟩ = some (front S) := by
  induction n with
  | zero => exact ⟨15,[],by omega,FrontGood.empty,entry⟩
  | succ n ih =>
    obtain ⟨t,S,ht,hg,hr⟩ := ih
    obtain ⟨a,S',ha,hg',hs⟩ := next S hg
    exact ⟨t+a,S',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,hg,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (front R) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms carryReturn
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D16V17OffsetCounter
