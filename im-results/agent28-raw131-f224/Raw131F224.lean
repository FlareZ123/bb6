import SweepPumping

namespace BB6Coverage.Agent28Raw131F224
open BB6Coverage Agent31Pump
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true  => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true  => some (some ⟨true,false,2⟩)
  | _,_ => none

abbrev ones (n : Nat) := List.replicate n true
abbrev zeros (n : Nat) := List.replicate n false
abbrev P : List Bool := [false,true]

inductive Tail : List Bool → Prop
  | blank (k : Nat) : Tail (zeros k)
  | group {L : List Bool} (n : Nat) : Tail L → Tail (false::true::true::(ones n ++ L))

/-- The entire leftward sweep consumes pairs of ones, producing 01 on the right. -/
theorem pairs (n : Nat) (L R : List Bool) :
    run0 table (2*n) ⟨2,ones (2*n) ++ L,R⟩ = some ⟨2,L,rep P n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have a : run0 table 2 ⟨2,true::true::(ones (2*n)++L),R⟩ =
        some ⟨2,ones (2*n)++L,P++R⟩ := by rfl
    have b := ih (P++R)
    have h := join0 a b
    rw [show 2*(n+1)=2+2*n by omega]
    rw [show 2+2*n=2*n+2 by omega]
    rw [show 2*n+2=(2*n+1)+1 by omega]
    simp only [List.replicate_succ,List.cons_append]
    rw [show 2*n+1+1=2+2*n by omega]
    rw [show rep P (n+1) ++ R = rep P n ++ (P++R) by rw [← List.append_assoc,rep_snoc]; rfl]
    exact h

/-- The odd end of a unary run is completed by E0. -/
theorem oddEnd (L R : List Bool) :
    run0 table 2 ⟨2,true::false::L,R⟩ = some ⟨5,L,true::true::R⟩ := by rfl

theorem evenEnd (L R : List Bool) :
    run0 table 3 ⟨2,false::L,false::R⟩ = some ⟨5,L,true::false::R⟩ := by rfl

theorem oddEndNil (R : List Bool) :
    run0 table 2 ⟨2,[true],R⟩ = some ⟨5,[],true::true::R⟩ := by rfl

theorem evenEndNil (R : List Bool) :
    run0 table 3 ⟨2,[],false::R⟩ = some ⟨5,[],true::false::R⟩ := by rfl

/-- Exact unary-run transfer with an explicit following separator. -/
theorem oneRun (n : Nat) (L R : List Bool) :
    ∃ t V, 0<t ∧ V.headD false = true ∧
      run0 table t ⟨2,ones (n+1)++false::L,R⟩ = some ⟨5,L,V⟩ := by
  obtain h | h : n+1 = 2*((n+1)/2) ∨ n+1 = 2*((n+1)/2)+1 := by omega
  · let k := (n+1)/2
    have hk : k>0 := by dsimp [k]; omega
    obtain ⟨j,hj⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
    have a := pairs k (false::L) R
    rw [hj] at a
    have b := evenEnd L (true::(rep P j++R))
    refine ⟨2*k+3,true::false::true::(rep P j++R),by omega,rfl,?_⟩
    rw [h,← show k=(n+1)/2 by rfl,hj]
    exact join0 a b
  · let k := (n+1)/2
    have a := pairs k (true::false::L) R
    have b := oddEnd L (rep P k++R)
    have hh := join0 a b
    refine ⟨2*k+2,true::true::(rep P k++R),by omega,rfl,?_⟩
    rw [h]
    change run0 table (2*k+2) ⟨2,ones (2*k+1)++false::L,R⟩ = _
    change run0 table (2*k+2) ⟨2,List.replicate (2*k+1) true++false::L,R⟩ = _
    rw [List.replicate_succ',List.append_assoc]
    exact hh

theorem oneRunNil (n : Nat) (R : List Bool) :
    ∃ t V, 0<t ∧ V.headD false = true ∧
      run0 table t ⟨2,ones (n+1),R⟩ = some ⟨5,[],V⟩ := by
  obtain h | h : n+1 = 2*((n+1)/2) ∨ n+1 = 2*((n+1)/2)+1 := by omega
  · let k := (n+1)/2
    have hk : k>0 := by dsimp [k]; omega
    obtain ⟨j,hj⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
    have a := pairs k [] R
    rw [hj] at a
    have b := evenEndNil (true::(rep P j++R))
    refine ⟨2*k+3,true::false::true::(rep P j++R),by omega,rfl,?_⟩
    rw [h,← show k=(n+1)/2 by rfl,hj]
    simpa only [List.append_nil] using join0 a b
  · let k := (n+1)/2
    have a := pairs k [true] R
    have b := oddEndNil (rep P k++R)
    refine ⟨2*k+2,true::true::(rep P k++R),by omega,rfl,?_⟩
    rw [h]
    change run0 table (2*k+2) ⟨2,List.replicate (2*k+1) true,R⟩ = _
    rw [List.replicate_succ']
    exact join0 a b

theorem finishF (L V : List Bool) (hL : L.headD false=false) (hV : V.headD false=true) :
    run0 table 1 ⟨5,L,V⟩ = some ⟨0,true::false::L.tail,V.tail⟩ := by
  simp only [run0,step0,hL,table,move0,hV]
  rfl

/-- From C at the start of any positive unary run followed by a Tail, the
    whole left sweep always returns to A1. The old right tail is unrestricted. -/
theorem sweep (T : List Bool) (hT : Tail T) (n : Nat) (R : List Bool) :
    ∃ t k V, 0<t ∧ run0 table t ⟨2,ones (n+1)++T,R⟩ = some ⟨0,true::zeros (k+1),V⟩ := by
  induction hT generalizing n R with
  | blank k =>
    cases k with
    | zero =>
      obtain ⟨t,V,ht,hV,h⟩ := oneRunNil n R
      have f := finishF [] V rfl hV
      refine ⟨t+1,0,V.tail,by omega,?_⟩
      change run0 table (t+1) ⟨2,ones (n+1)++[],R⟩ = some ⟨0,[true,false],V.tail⟩
      rw [List.append_nil]
      exact join0 h f
    | succ k =>
      obtain ⟨t,V,ht,hV,h⟩ := oneRun n (zeros k) R
      have hl : (zeros k).headD false = false := by cases k <;> rfl
      have f := finishF (zeros k) V hl hV
      cases k with
      | zero => exact ⟨t+1,0,V.tail,by omega,join0 h f⟩
      | succ k => exact ⟨t+1,k,V.tail,by omega,join0 h f⟩
  | @group L a hL ih =>
    obtain ⟨t,V,ht,hV,h⟩ := oneRun n (true::true::(ones a++L)) R
    have f : run0 table 1 ⟨5,true::true::(ones a++L),V⟩ =
        some ⟨2,ones (a+1)++L,true::V⟩ := by rfl
    obtain ⟨u,k,W,hu,h'⟩ := ih a (true::V)
    exact ⟨t+1+u,k,W,by omega,join0 (join0 h f) h'⟩

/-- A1 runs right over its entire next run of ones and reaches A0. -/
theorem scanA (R L : List Bool) :
    ∃ t j V, 0<t ∧ run0 table t ⟨0,true::L,R⟩ = some ⟨0,false::ones (j+1)++L,V⟩ := by
  induction R generalizing L with
  | nil => exact ⟨1,0,[],by decide,rfl⟩
  | cons b R ih =>
    cases b with
    | false => exact ⟨1,0,R,by decide,rfl⟩
    | true =>
      obtain ⟨t,j,V,ht,h⟩ := ih (true::L)
      have a : run0 table 1 ⟨0,true::L,true::R⟩ = some ⟨0,true::true::L,R⟩ := by rfl
      refine ⟨1+t,j+1,V,by omega,?_⟩
      have h' := join0 a h
      change run0 table (1+t) ⟨0,true::L,true::R⟩ = some ⟨0,false::(List.replicate (j+1+1) true++L),V⟩
      rw [List.replicate_succ',List.append_assoc]
      exact h'

def Section (z : Z0) : Prop := ∃ n T, Tail T ∧ z.q=0 ∧ z.l=false::ones (n+1)++T

def Bad (r : List Bool) : Prop := ∃ V, r=false::false::true::V

theorem sweepReturn (T : List Bool) (hT : Tail T) (n : Nat) (R : List Bool) :
    ∃ t z, 0<t ∧ Section z ∧ run0 table t ⟨2,ones (n+1)++T,R⟩ = some z := by
  obtain ⟨t,k,V,ht,h⟩ := sweep T hT n R
  obtain ⟨u,j,W,hu,g⟩ := scanA V (zeros (k+1))
  exact ⟨t+u,⟨0,false::ones (j+1)++zeros (k+1),W⟩,by omega,⟨j,_,Tail.blank _,rfl,rfl⟩,join0 h g⟩

theorem rightReturn (T : List Bool) (hT : Tail T) (n : Nat) (R : List Bool) :
    ∃ t z, 0<t ∧ Section z ∧ run0 table t ⟨0,true::false::true::(ones (n+1)++T),R⟩ = some z := by
  obtain ⟨t,j,V,ht,h⟩ := scanA R (false::true::(ones (n+1)++T))
  exact ⟨t,_,ht,⟨j,_,Tail.group n hT,rfl,rfl⟩,h⟩

theorem prependReturn {a b : Z0} {k : Nat} (h : run0 table k a = some b)
    (h' : ∃ t z, 0<t ∧ Section z ∧ run0 table t b = some z) :
    ∃ t z, 0<t ∧ Section z ∧ run0 table t a = some z := by
  obtain ⟨t,z,ht,hz,g⟩ := h'
  exact ⟨k+t,z,by omega,hz,join0 h g⟩

/-- The complete safe return domain of A0 for the left grammar is exactly
    the complement of the right prefix 001. Every safe case returns to
    the same left grammar, in finitely many positive primitive moves. -/
theorem sectionReturn (n : Nat) (T R : List Bool) (hT : Tail T) (hR : ¬ Bad R) :
    ∃ t z, 0<t ∧ Section z ∧ run0 table t ⟨0,false::ones (n+1)++T,R⟩ = some z := by
  let L := ones (n+1)++T
  have hL : true::L = ones (n+2)++T := by rfl
  have ret0 (V : List Bool) : ∃ t z, 0<t ∧ Section z ∧ run0 table t ⟨2,true::L,true::true::false::V⟩ = some z := by
    rw [hL]
    exact sweepReturn T hT (n+1) _
  have ret1 (V : List Bool) : ∃ t z, 0<t ∧ Section z ∧ run0 table t ⟨2,true::L,false::true::V⟩ = some z := by
    rw [hL]
    exact sweepReturn T hT (n+1) _
  change ∃ t z, 0<t ∧ Section z ∧ run0 table t ⟨0,false::L,R⟩ = some z
  cases R with
  | nil => exact prependReturn (show run0 table 6 ⟨0,false::L,[]⟩ = some ⟨2,true::L,[true,true,false]⟩ by rfl) (ret0 [])
  | cons b R =>
    cases b with
    | true =>
      cases R with
      | nil => exact prependReturn (show run0 table 4 ⟨0,false::L,[true]⟩ = some ⟨0,true::false::true::L,[]⟩ by rfl) (rightReturn T hT n [])
      | cons b R =>
        cases b with
        | false => exact prependReturn (show run0 table 4 ⟨0,false::L,true::false::R⟩ = some ⟨0,true::false::true::L,R⟩ by rfl) (rightReturn T hT n R)
        | true => exact prependReturn (show run0 table 7 ⟨0,false::L,true::true::R⟩ = some ⟨2,L,true::true::false::R⟩ by rfl) (sweepReturn T hT n _)
    | false =>
      cases R with
      | nil => exact prependReturn (show run0 table 6 ⟨0,false::L,[false]⟩ = some ⟨2,true::L,[true,true,false]⟩ by rfl) (ret0 [])
      | cons b R =>
        cases b with
        | true => exact prependReturn (show run0 table 4 ⟨0,false::L,false::true::R⟩ = some ⟨2,true::L,false::true::R⟩ by rfl) (ret1 R)
        | false =>
          cases R with
          | nil => exact prependReturn (show run0 table 6 ⟨0,false::L,[false,false]⟩ = some ⟨2,true::L,[true,true,false]⟩ by rfl) (ret0 [])
          | cons b R =>
            cases b with
            | false => exact prependReturn (show run0 table 6 ⟨0,false::L,false::false::false::R⟩ = some ⟨2,true::L,true::true::false::R⟩ by rfl) (ret0 R)
            | true => exact False.elim (hR ⟨R,rfl⟩)

theorem badHalts (L R : List Bool) :
    run0 table 4 ⟨0,false::L,false::false::true::R⟩ = none := by rfl

theorem seed : run0 table 13 ⟨0,[],[]⟩ = some ⟨0,[false,true,true,true,true,false],[]⟩ := by rfl

theorem seedSection : Section ⟨0,[false,true,true,true,true,false],[]⟩ :=
  ⟨3,zeros 1,Tail.blank 1,rfl,rfl⟩

/-- It suffices to prove that no reachable section has the right prefix 001.
    The left-run grammar is already closed, and all intermediate moves are
    certified by sectionReturn. -/
theorem never_of_no_bad_section
    (hSafe : ∀ k z, run0 table k ⟨0,[],[]⟩ = some z → Section z → ¬ Bad z.r)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have all : ∀ k, ∃ t z, k≤t ∧ Section z ∧ run0 table t ⟨0,[],[]⟩ = some z := by
    intro k
    induction k with
    | zero => exact ⟨13,_,by omega,seedSection,seed⟩
    | succ k ih =>
      obtain ⟨t,z,ht,hz,hr⟩ := ih
      have hs := hSafe t z hr hz
      obtain ⟨n,T,hT,hq,hl⟩ := hz
      cases z with
      | mk q l r =>
        dsimp at hq hl hs
        subst q l
        obtain ⟨u,w,hu,hw,h⟩ := sectionReturn n T r hT hs
        exact ⟨t+u,w,by omega,hw,join0 hr h⟩
  intro n
  obtain ⟨t,z,ht,_,hr⟩ := all n
  have hz : (Agent50Zipper.zrun table t start).map project = some z :=
    (run_project table t start).trans hr
  cases h : Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound table m hm t start w h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never_of_no_bad_section
#print axioms sectionReturn
#print axioms badHalts
#print axioms sweep
#print axioms scanA
end BB6Coverage.Agent28Raw131F224
