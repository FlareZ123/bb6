import SweepPumping

namespace BB6.Agent4Raw56.RF9708
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

abbrev Z (n : Nat) := List.replicate n false
abbrev O (n : Nat) := List.replicate n true

theorem rep_single (b : Bool) (n : Nat) : rep [b] n = List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rep,ih,List.replicate_succ]

-- Z0.l includes the head cell; Z0.r begins immediately to its right.
inductive GoodL : List Bool → Prop where
  | nil : GoodL []
  | z1 : GoodL [false]
  | z2 : GoodL [false,false]
  | z3 {L} : GoodL L → GoodL (false::false::false::L)
  | o2 {L} : GoodL L → GoodL (true::true::L)

inductive Left0 : List Bool → Prop where
  | nil : Left0 []
  | z1 : Left0 [false]
  | z2 : Left0 [false,false]
  | z3 {L} : GoodL L → Left0 (false::false::false::L)

inductive GoodR : List Bool → Prop where
  | last (a : Nat) : GoodR (O (a+1))
  | more (i j : Nat) {R} : GoodR R → GoodR (O (3*i+1) ++ Z (2*j+1) ++ R)

def sec (L R : List Bool) : Z0 := ⟨4,L,R⟩

-- Four initial moves, with explicit finite blank-left boundary cases.
theorem setup (L R : List Bool) :
    run0 p 4 (sec (false::false::false::L) R) = some ⟨2,[true,true,true]++L,R⟩ := by rfl

theorem setup_nil (R : List Bool) :
    run0 p 4 (sec [] R) = some ⟨2,[true,true,true],R⟩ := by rfl

theorem setup_z1 (R : List Bool) :
    run0 p 4 (sec [false] R) = some ⟨2,[true,true,true],R⟩ := by rfl

theorem setup_z2 (R : List Bool) :
    run0 p 4 (sec [false,false] R) = some ⟨2,[true,true,true],R⟩ := by rfl

-- Sweep C to the right, including the head cell in the run.
theorem cOne (L R : List Bool) :
    run0 p 1 ⟨2,true::L,R⟩ = some ⟨2,R.headD false::false::L,R.tail⟩ := by rfl

-- Use a right-side frame with the current symbol known to be 1.
theorem cLoop (L R : List Bool) :
    run0 p 1 ⟨2,true::L,true::R⟩ = some ⟨2,true::false::L,R⟩ := by rfl

theorem cScan (a : Nat) (L R : List Bool) :
    run0 p a ⟨2,true::L,O a++R⟩ = some ⟨2,true::Z a++L,R⟩ := by
  have h := sweepR p 2 [true] [] [true] [false] 1 cLoop a L R
  simpa only [rep_single,Nat.one_mul,List.nil_append,List.cons_append] using h

-- Gap one: C clears the last one, crosses a zero, then D immediately turns.
theorem oneTail (L R : List Bool) :
    run0 p 3 ⟨2,true::L,false::true::R⟩ = some ⟨4,false::false::L,true::R⟩ := by rfl

-- Gap at least two: after C crosses it, D erases the traversed zero-run to ones.
theorem longTurn (L R : List Bool) :
    run0 p 2 ⟨2,true::L,false::false::R⟩ = some ⟨3,false::false::false::L,R⟩ := by rfl

theorem longTurnEnd (L : List Bool) :
    run0 p 2 ⟨2,true::L,[]⟩ = some ⟨3,false::false::false::L,[]⟩ := by rfl

theorem dLoop (L R : List Bool) :
    run0 p 1 ⟨3,false::false::L,R⟩ = some ⟨3,false::L,true::R⟩ := by rfl

theorem dScan (a : Nat) (L R : List Bool) :
    run0 p a ⟨3,false::Z a++L,R⟩ = some ⟨3,false::L,O a++R⟩ := by
  have h := sweepL p 3 [false] [] [false] [true] 1 dLoop a L R
  simpa only [rep_single,Nat.one_mul,List.nil_append,List.cons_append] using h

theorem dFinish (L R : List Bool) :
    run0 p 2 ⟨3,false::true::true::L,R⟩ = some ⟨4,true::L,true::true::R⟩ := by rfl

-- E1 shifts left across a one, depositing one zero behind a leading one.
theorem eOne (L R : List Bool) :
    run0 p 5 ⟨4,true::true::L,true::R⟩ = some ⟨4,true::L,true::false::R⟩ := by rfl

theorem eZero (L R : List Bool) :
    run0 p 5 ⟨4,true::false::L,true::R⟩ = some ⟨4,false::L,true::false::R⟩ := by rfl

theorem eEnd (R : List Bool) :
    run0 p 5 ⟨4,[true],true::R⟩ = some ⟨4,[],true::false::R⟩ := by rfl

theorem eScan (k : Nat) (L R : List Bool) :
    run0 p (5*k) ⟨4,true::O k++L,true::R⟩ = some ⟨4,true::L,true::Z k++R⟩ := by
  have h := sweepL p 4 [true] [true] [true] [false] 5 eOne k L R
  simpa only [rep_single,List.cons_append,List.nil_append] using h

-- A right block with a positive one run before an odd zero gap.
theorem eReturn {L R : List Bool} (hL : GoodL L) (hR : GoodR R) (k : Nat) :
    ∃ t L' R', 0 < t ∧ Left0 L' ∧ GoodR R' ∧
      run0 p t ⟨4,true::L,true::Z (2*k)++R⟩ = some (sec L' R') := by
  induction hL generalizing k with
  | nil =>
    refine ⟨5,[],true::Z (2*k+1)++R,by omega,Left0.nil,?_,?_⟩
    · simpa [List.replicate_succ] using GoodR.more 0 k hR
    · simpa [show 2*k+1=2*k+1 by omega,List.replicate_succ,sec] using eEnd (Z (2*k)++R)
  | z1 =>
    refine ⟨5,[false],true::Z (2*k+1)++R,by omega,Left0.z1,?_,?_⟩
    · simpa [List.replicate_succ] using GoodR.more 0 k hR
    · simpa [List.replicate_succ,sec] using eZero [] (Z (2*k)++R)
  | z2 =>
    refine ⟨5,[false,false],true::Z (2*k+1)++R,by omega,Left0.z2,?_,?_⟩
    · simpa [List.replicate_succ] using GoodR.more 0 k hR
    · simpa [List.replicate_succ,sec] using eZero [false] (Z (2*k)++R)
  | @z3 L hL ih =>
    refine ⟨5,false::false::false::L,true::Z (2*k+1)++R,by omega,Left0.z3 hL,?_,?_⟩
    · simpa [List.replicate_succ] using GoodR.more 0 k hR
    · simpa [List.replicate_succ,sec] using eZero (false::false::L) (Z (2*k)++R)
  | @o2 L hL ih =>
    obtain ⟨t,L',R',ht,hl,hr,hs⟩ := ih (k+1)
    refine ⟨10+t,L',R',by omega,hl,hr,?_⟩
    have h1 := eOne (true::L) (Z (2*k)++R)
    have h2 := eOne L (false::Z (2*k)++R)
    have h3 := join0 h1 h2
    have hh : Z (2*(k+1)) = false::false::Z (2*k) := by
      rw [show 2*(k+1)=(2*k+1)+1 by omega]
      simp only [List.replicate_succ]
    rw [hh] at hs
    exact join0 h3 hs

-- Collapse the three explicit left-boundary forms to a common post-setup state.
theorem setupGood {L : List Bool} (h : Left0 L) (R : List Bool) :
    ∃ L', GoodL L' ∧ run0 p 4 (sec L R) = some ⟨2,true::true::true::L',R⟩ := by
  cases h with
  | nil => exact ⟨[],GoodL.nil,setup_nil R⟩
  | z1 => exact ⟨[],GoodL.nil,setup_z1 R⟩
  | z2 => exact ⟨[],GoodL.nil,setup_z2 R⟩
  | @z3 L h => exact ⟨L,h,setup L R⟩

-- A multiple of three leading zeros is admissible, including the head.
theorem addZeros {L : List Bool} (h : GoodL L) (i : Nat) : GoodL (Z (3*i)++L) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [show 3*(i+1)=((3*i+1)+1)+1 by omega]
    simpa only [List.replicate_succ,List.cons_append] using GoodL.z3 ih

theorem leftZeros {L : List Bool} (h : GoodL L) (i : Nat) : Left0 (Z (3*i+3)++L) := by
  rw [show 3*i+3=((3*i+1)+1)+1 by omega]
  simpa only [List.replicate_succ,List.cons_append] using Left0.z3 (addZeros h i)

-- The positive-length right-sweep segment can be composed with the D return.
theorem longCore (a : Nat) (L R : List Bool) :
    run0 p (2*a+6) ⟨2,true::true::true::L,O a++false::false::R⟩ =
      some ⟨4,true::L,true::O (a+3)++R⟩ := by
  have hc := cScan a (true::true::L) (false::false::R)
  have ht := longTurn (Z a++true::true::L) R
  have hd := dScan (a+2) (true::true::L) R
  have hf := dFinish L (O (a+2)++R)
  simp only [List.replicate_succ,List.cons_append] at hd hf
  rw [show 2*a+6=a+2+(a+2)+2 by omega]
  have h := join0 (join0 (join0 hc ht) hd) hf
  simpa only [List.replicate_succ,List.cons_append] using h

theorem endCore (a : Nat) (L : List Bool) :
    run0 p (2*a+6) ⟨2,true::true::true::L,O a⟩ =
      some ⟨4,true::L,true::O (a+3)⟩ := by
  have hc := cScan a (true::true::L) []
  have ht := longTurnEnd (Z a++true::true::L)
  have hd := dScan (a+2) (true::true::L) []
  have hf := dFinish L (O (a+2))
  simp only [List.replicate_succ,List.cons_append,List.append_nil] at hc hd
  rw [show 2*a+6=a+2+(a+2)+2 by omega]
  have h := join0 (join0 (join0 hc ht) hd) hf
  simpa only [List.replicate_succ,List.cons_append,List.append_nil] using h

theorem goodR_head {R : List Bool} (h : GoodR R) : ∃ T, R = true::T := by
  cases h with
  | last a => exact ⟨O a, by simp [List.replicate_succ]⟩
  | @more i j R h => exact ⟨O (3*i)++Z (2*j+1)++R, by simp [List.replicate_succ]⟩

/-- Every admissible E0 configuration returns to the same invariant. -/
theorem advance {L R : List Bool} (hL : Left0 L) (hR : GoodR R) :
    ∃ t L' R', 0 < t ∧ Left0 L' ∧ GoodR R' ∧
      run0 p t (sec L R) = some (sec L' R') := by
  obtain ⟨V,hV,hsetup⟩ := setupGood hL R
  cases hR with
  | last a =>
    have hcore := endCore (a+1) V
    have hr : GoodR (O (a+1+3)) := by
      exact GoodR.last (a+3)
    obtain ⟨t,L',R',ht,hl,hr',hs⟩ := eReturn hV hr 0
    refine ⟨4+(2*(a+1)+6)+t,L',R',by omega,hl,hr',?_⟩
    simp only [Nat.mul_zero,List.replicate_zero] at hs
    exact join0 (join0 hsetup hcore) hs
  | @more i j R hR =>
    cases j with
    | zero =>
      obtain ⟨T,hT⟩ := goodR_head hR
      have hc := cScan (3*i+1) (true::true::V) (false::R)
      have ht := oneTail (Z (3*i+1)++true::true::V) T
      rw [← hT] at ht
      have h : Left0 (false::false::Z (3*i+1)++true::true::V) := by
        have hh := leftZeros (GoodL.o2 hV) i
        rw [show 3*i+3=(3*i+1)+1+1 by omega] at hh
        simpa only [List.replicate_succ,List.cons_append] using hh
      refine ⟨4+(3*i+1)+3,_,R,by omega,h,hR,?_⟩
      have hsetup' : run0 p 4 (sec L (O (3*i+1)++Z (2*0+1)++R)) =
          some ⟨2,true::true::true::V,O (3*i+1)++false::R⟩ := by
        simpa only [Nat.mul_zero,Nat.zero_add,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] using hsetup
      exact join0 (join0 hsetup' hc) ht
    | succ j =>
      have hr : GoodR (O (3*i+1+3)++Z (2*j+1)++R) := by
        have hh := GoodR.more (i+1) j hR
        rwa [show 3*(i+1)+1=3*i+1+3 by omega] at hh
      have hc := longCore (3*i+1) V (Z (2*j+1)++R)
      have hz : Z (2*(j+1)+1) = false::false::Z (2*j+1) := by
        rw [show 2*(j+1)+1=(2*j+1)+1+1 by omega]
        simp only [List.replicate_succ]
      obtain ⟨t,L',R',ht,hl,hr',hs⟩ := eReturn hV hr 0
      simp only [Nat.mul_zero,List.replicate_zero] at hs
      refine ⟨4+(2*(3*i+1)+6)+t,L',R',by omega,hl,hr',?_⟩
      have hh : run0 p 4 (sec L (O (3*i+1)++Z (2*(j+1)+1)++R)) =
        some ⟨2,true::true::true::V,O (3*i+1)++false::false::(Z (2*j+1)++R)⟩ := by
        simpa only [hz,List.cons_append,List.append_assoc] using hsetup
      exact join0 (join0 hh hc) (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs)

theorem entry : run0 p 11 ⟨0,[],[]⟩ = some (sec [] [true,false,true,true]) := by rfl

theorem entry_good : GoodR [true,false,true,true] := by
  exact GoodR.more 0 0 (GoodR.last 1)

theorem arbitrary : ∀ n : Nat, ∃ t L R, n ≤ t ∧ Left0 L ∧ GoodR R ∧
    run0 p t ⟨0,[],[]⟩ = some (sec L R) := by
  intro n
  induction n with
  | zero => exact ⟨11,[],_,by omega,Left0.nil,entry_good,entry⟩
  | succ n ih =>
    obtain ⟨t,L,R,ht,hL,hR,h⟩ := ih
    obtain ⟨s,L',R',hs,hL',hR',hg⟩ := advance hL hR
    exact ⟨t+s,L',R',by omega,hL',hR',join0 h hg⟩

/-- All 25 physical completions of the missing A1 instruction are nonhalting. -/
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,L,R,ht,_,_,hr⟩ := arbitrary n
  have hz : (zrun p t Agent31Pump.start).map project = some (sec L R) :=
    (run_project p t Agent31Pump.start).trans hr
  cases h : zrun p t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem cover_never : Cover NeverHalts p := Cover.leaf p never

#print axioms advance
#print axioms arbitrary
#print axioms never
#print axioms cover_never
end BB6.Agent4Raw56.RF9708
