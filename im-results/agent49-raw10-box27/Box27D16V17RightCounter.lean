import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D16V17RightCounter
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0, false => some (some ⟨true,true,1⟩)
  | 1, false => some (some ⟨true,false,2⟩)
  | 1, true => some (some ⟨false,true,5⟩)
  | 2, false => some (some ⟨false,false,3⟩)
  | 2, true => some (some ⟨false,false,3⟩)
  | 3, false => some (some ⟨true,true,3⟩)
  | 3, true => some (some ⟨false,false,4⟩)
  | 4, false => some (some ⟨false,false,2⟩)
  | 4, true => some (some ⟨true,true,5⟩)
  | 5, false => some (some ⟨true,false,4⟩)
  | 5, true => some (some ⟨true,true,0⟩)
  | _,_ => none

def blk : List Bool := [true,false,true]
def zblk : List Bool := [false,false,false]
def base : List Bool := [true,true,true]
def front (R : List Bool) : Z0 := ⟨3,base,R⟩
def stack (k : Nat) : List Bool := rep blk k ++ base
def phase (k : Nat) (R : List Bool) : Z0 := ⟨5,stack k,R⟩
def pad (k : Nat) (R : List Bool) : List Bool := rep zblk k ++ R

inductive Good : List Bool → Prop
  | empty : Good []
  | short : Good [false,true]
  | cap (b : Bool) : Good [false,b,true]
  | digit (a b : Bool) (R : List Bool) : Good R → Good (false::a::b::R)

theorem entry : run0 table 5 ⟨0,[],[]⟩ = some (front []) := by rfl
theorem startCarry (R : List Bool) :
    run0 table 4 (front R) = some (phase 0 R) := by rfl
theorem push (L R : List Bool) :
    run0 table 3 ⟨5,true::L,false::true::true::R⟩ =
      some ⟨5,blk++true::L,R⟩ := by rfl
theorem atom0 (L R : List Bool) :
    run0 table 4 ⟨5,true::L,false::false::R⟩ =
      some ⟨3,true::L,false::true::R⟩ := by rfl
theorem atom1 (L R : List Bool) :
    run0 table 6 ⟨5,true::L,false::true::false::R⟩ =
      some ⟨3,true::L,false::false::true::R⟩ := by rfl
theorem atomEmpty (L : List Bool) :
    run0 table 4 ⟨5,true::L,[]⟩ =
      some ⟨3,true::L,[false,true]⟩ := by rfl
theorem atomShort (L : List Bool) :
    run0 table 6 ⟨5,true::L,[false,true]⟩ =
      some ⟨3,true::L,[false,false,true]⟩ := by rfl

theorem unAtom (L R : List Bool) :
    run0 table 3 ⟨3,blk++L,R⟩ = some ⟨3,L,zblk++R⟩ := by rfl

theorem un (k : Nat) (R : List Bool) :
    run0 table (3*k) ⟨3,stack k,R⟩ = some (front (pad k R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (unAtom (stack k) R) (ih (zblk++R))
    unfold stack at h ⊢
    unfold pad front at h ⊢
    simp only [rep,List.append_assoc] at h ⊢
    rw [← List.append_assoc (rep zblk k) zblk R,rep_snoc] at h
    simpa [Nat.mul_succ,Nat.add_comm] using h

theorem stackHead (k : Nat) : ∃ L, stack k = true::L := by
  cases k <;> exact ⟨_,rfl⟩

theorem carrySat (k : Nat) (R : List Bool) :
    run0 table 3 (phase k (false::true::true::R)) =
      some (phase (k+1) R) := by
  obtain ⟨L,hL⟩ := stackHead k
  unfold phase
  have he : stack (k+1) = blk ++ stack k := by simp [stack,rep,List.append_assoc]
  rw [he,hL]
  exact push L R

theorem padGood (k : Nat) (R : List Bool) (h : Good R) : Good (pad k R) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simpa [pad,rep,zblk,List.append_assoc] using Good.digit false false (pad k R) ih

theorem ret0 (k : Nat) (R : List Bool) :
    run0 table (4+3*k) (phase k (false::false::R)) =
      some (front (pad k (false::true::R))) := by
  obtain ⟨L,hL⟩ := stackHead k
  have h := atom0 L R
  rw [← hL] at h
  exact join0 h (un k _)
theorem ret1 (k : Nat) (R : List Bool) :
    run0 table (6+3*k) (phase k (false::true::false::R)) =
      some (front (pad k (false::false::true::R))) := by
  obtain ⟨L,hL⟩ := stackHead k
  have h := atom1 L R
  rw [← hL] at h
  exact join0 h (un k _)
theorem retEmpty (k : Nat) :
    run0 table (4+3*k) (phase k []) =
      some (front (pad k [false,true])) := by
  obtain ⟨L,hL⟩ := stackHead k
  have h := atomEmpty L
  rw [← hL] at h
  exact join0 h (un k _)
theorem retShort (k : Nat) :
    run0 table (6+3*k) (phase k [false,true]) =
      some (front (pad k [false,false,true])) := by
  obtain ⟨L,hL⟩ := stackHead k
  have h := atomShort L
  rw [← hL] at h
  exact join0 h (un k _)

theorem carryReturn (k : Nat) (R : List Bool) (h : Good R) :
    ∃ t R', 0 < t ∧ Good R' ∧ run0 table t (phase k R) = some (front R') := by
  induction h generalizing k with
  | empty => exact ⟨4+3*k,_,by omega,padGood k _ Good.short,retEmpty k⟩
  | short => exact ⟨6+3*k,_,by omega,padGood k _ (Good.cap false),retShort k⟩
  | cap b =>
    cases b
    · exact ⟨4+3*k,_,by omega,padGood k _ (Good.cap true),ret0 k [true]⟩
    · exact ⟨3+(4+3*(k+1)),_,by omega,padGood (k+1) _ Good.short,
        join0 (carrySat k []) (retEmpty (k+1))⟩
  | digit a b R h ih =>
    cases a
    · exact ⟨4+3*k,_,by omega,padGood k _ (Good.digit true b R h),ret0 k (b::R)⟩
    · cases b
      · exact ⟨6+3*k,_,by omega,padGood k _ (Good.digit false true R h),ret1 k R⟩
      · obtain ⟨t,R',ht,hg,hr⟩ := ih (k+1)
        exact ⟨3+t,R',by omega,hg,join0 (carrySat k R) hr⟩

theorem arbitrary (n : Nat) :
    ∃ t R, n ≤ t ∧ Good R ∧ run0 table t ⟨0,[],[]⟩ = some (front R) := by
  induction n with
  | zero => exact ⟨5,[],by omega,Good.empty,entry⟩
  | succ n ih =>
    obtain ⟨t,R,ht,hg,hr⟩ := ih
    obtain ⟨a,R',ha,hg',hs⟩ := carryReturn 0 R hg
    exact ⟨t+(4+a),R',by omega,hg',join0 hr (join0 (startCarry R) hs)⟩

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
end BB6.Agent49.Box27D16V17RightCounter
