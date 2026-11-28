import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0RB50
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | _,_ => none

def P : List Bool := [false,true,false,true,true]
def Q : List Bool := [true,false,true,true,true]
def A : List Bool := [false,true]
def B : List Bool := [false,true,true,true,false,true,false,true,true]
def C : List Bool := [false,true,false,true,false,true,false,true,false,true,true]
def D : List Bool := [false,true,true,false,true,false,true,true]
def E : List Bool := [false,true,false,true,false,false,true,false,true,true]
def F : List Bool := [false,true,false,true,false,true,true]
def G : List Bool := [false,true,true,true]
def H : List Bool := [false,true,false,true,false,true]
def I : List Bool := [false,true,true]
def J : List Bool := [false,true,false,true,false]
def bp : List Bool := [false,true,true]
def cp : List Bool := [true,true,true,true]

theorem leftStep (L R : List Bool) :
    run0 table 9 ⟨5,P++L,R⟩ = some ⟨5,L,Q++R⟩ := by rfl

theorem rightB (L R : List Bool) :
    run0 table 11 ⟨1,bp++L,Q++R⟩ = some ⟨1,bp++P++L,R⟩ := by rfl

theorem endB (L : List Bool) :
    run0 table 7 ⟨1,bp++L,[]⟩ = some ⟨5,L,Q⟩ := by rfl

theorem rightC (L R : List Bool) :
    run0 table 9 ⟨2,cp++L,Q++R⟩ = some ⟨2,cp++P++L,R⟩ := by rfl

theorem startA (R : List Bool) :
    run0 table 21 ⟨5,A,Q++R⟩ = some ⟨2,cp++P,R⟩ := by rfl

theorem endC (L : List Bool) :
    run0 table 24 ⟨2,cp++L,[]⟩ = some ⟨5,G++L,Q⟩ := by rfl

theorem startB (L R : List Bool) :
    run0 table 15 ⟨5,B++L,Q++R⟩ = some ⟨1,bp++C++L,R⟩ := by rfl

theorem startC (L R : List Bool) :
    run0 table 16 ⟨5,C++L,Q++R⟩ = some ⟨1,bp++D++L,Q++R⟩ := by rfl

theorem startD (L R : List Bool) :
    run0 table 15 ⟨5,D++L,Q++R⟩ = some ⟨1,bp++E++L,R⟩ := by rfl

theorem startE (L R : List Bool) :
    run0 table 16 ⟨5,E++L,Q++R⟩ = some ⟨1,bp++F++L,Q++R⟩ := by rfl

theorem startF (L R : List Bool) :
    run0 table 16 ⟨5,F++L,Q++R⟩ = some ⟨1,bp++G++L,Q++R⟩ := by rfl

theorem startG (R : List Bool) :
    run0 table 15 ⟨5,G,Q++R⟩ = some ⟨1,bp++H,R⟩ := by rfl

theorem startH (R : List Bool) :
    run0 table 16 ⟨5,H,Q++R⟩ = some ⟨1,bp++I,Q++R⟩ := by rfl

theorem startI (R : List Bool) :
    run0 table 15 ⟨5,I,Q++R⟩ = some ⟨1,bp++J,R⟩ := by rfl

theorem startJ (R : List Bool) :
    run0 table 16 ⟨5,J,Q++R⟩ = some ⟨1,bp++A,Q++R⟩ := by rfl

/-- All ten base words, with arbitrary P-prefixes; long forms also permit
    a P-suffix. At F0 the right stack is a positive number of Q-blocks. -/
inductive Good : List Bool → Prop where
  | a : Good A
  | b (m : Nat) : Good (B++rep P m)
  | c (m : Nat) : Good (C++rep P m)
  | d (m : Nat) : Good (D++rep P m)
  | e (m : Nat) : Good (E++rep P m)
  | f (m : Nat) : Good (F++rep P m)
  | g : Good G
  | h : Good H
  | i : Good I
  | j : Good J
  | pushP {L : List Bool} : Good L → Good (P++L)

theorem goodRep {L : List Bool} (hg : Good L) (n : Nat) : Good (rep P n++L) := by
  induction n with
  | zero => exact hg
  | succ n ih => simpa only [rep,List.append_assoc] using Good.pushP ih

theorem goodG (m : Nat) : Good (G++rep P m) := by
  cases m with
  | zero => exact Good.g
  | succ m => exact Good.b m

theorem finishB (L : List Bool) (n : Nat) :
    run0 table (11*n+7) ⟨1,bp++L,rep Q n⟩ = some ⟨5,rep P n++L,Q⟩ := by
  have h := sweepR table 1 bp [] Q P 11 rightB n L []
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h
  exact join0 h (endB (rep P n++L))

theorem phaseA (n : Nat) : run0 table (21+9*n+24) ⟨5,A,rep Q (n+1)⟩ = some ⟨5,B++rep P n,Q⟩ := by
  have h := sweepR table 2 cp [] Q P 9 rightC n P []
  simp only [List.nil_append,List.append_nil,List.append_assoc,rep_snoc] at h
  exact join0 (join0 (startA (rep Q n)) h) (endC (P++rep P n))

theorem stepGood {L : List Bool} (hg : Good L) (n : Nat) :
    ∃ t L' n', 0 < t ∧ Good L' ∧ run0 table t ⟨5,L,rep Q (n+1)⟩ = some ⟨5,L',rep Q (n'+1)⟩ := by
  cases hg with
  | a => exact ⟨21+9*n+24,B++rep P n,0,by omega,Good.b n,phaseA n⟩
  | b m =>
    have h1 := startB (rep P m) (rep Q n)
    have h2 := finishB (C++rep P m) n
    simp only [List.append_assoc] at h1
    exact ⟨15+(11*n+7),_,0,by omega,goodRep (Good.c m) n,join0 h1 h2⟩
  | c m =>
    have h1 := startC (rep P m) (rep Q n)
    have h2 := finishB (D++rep P m) (n+1)
    simp only [List.append_assoc] at h1
    exact ⟨16+(11*(n+1)+7),_,0,by omega,goodRep (Good.d m) (n+1),join0 h1 h2⟩
  | d m =>
    have h1 := startD (rep P m) (rep Q n)
    have h2 := finishB (E++rep P m) n
    simp only [List.append_assoc] at h1
    exact ⟨15+(11*n+7),_,0,by omega,goodRep (Good.e m) n,join0 h1 h2⟩
  | e m =>
    have h1 := startE (rep P m) (rep Q n)
    have h2 := finishB (F++rep P m) (n+1)
    simp only [List.append_assoc] at h1
    exact ⟨16+(11*(n+1)+7),_,0,by omega,goodRep (Good.f m) (n+1),join0 h1 h2⟩
  | f m =>
    have h1 := startF (rep P m) (rep Q n)
    have h2 := finishB (G++rep P m) (n+1)
    simp only [List.append_assoc] at h1
    exact ⟨16+(11*(n+1)+7),_,0,by omega,goodRep (goodG m) (n+1),join0 h1 h2⟩
  | g => exact ⟨15+(11*n+7),_,0,by omega,goodRep Good.h n,join0 (startG (rep Q n)) (finishB H n)⟩
  | h => exact ⟨16+(11*(n+1)+7),_,0,by omega,goodRep Good.i (n+1),join0 (startH (rep Q n)) (finishB I (n+1))⟩
  | i => exact ⟨15+(11*n+7),_,0,by omega,goodRep Good.j n,join0 (startI (rep Q n)) (finishB J n)⟩
  | j => exact ⟨16+(11*(n+1)+7),_,0,by omega,goodRep Good.a (n+1),join0 (startJ (rep Q n)) (finishB A (n+1))⟩
  | pushP hg => exact ⟨9,_,n+1,by omega,hg,leftStep _ _⟩

theorem entry : run0 table 22 ⟨0,[],[]⟩ = some ⟨5,A,Q⟩ := by rfl

theorem arbitrary (k : Nat) : ∃ t L n, k ≤ t ∧ Good L ∧ run0 table t ⟨0,[],[]⟩ = some ⟨5,L,rep Q (n+1)⟩ := by
  induction k with
  | zero => exact ⟨22,A,0,by omega,Good.a,entry⟩
  | succ k ih =>
    obtain ⟨t,L,n,ht,hL,hr⟩ := ih
    obtain ⟨u,L',n',hu,hL',hr'⟩ := stepGood hL n
    exact ⟨t+u,L',n',by omega,hL',join0 hr hr'⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,L,j,ht,_,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some ⟨5,L,rep Q (j+1)⟩ :=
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
#print axioms never
end BB6.Agent19Raw40.E0RB50
