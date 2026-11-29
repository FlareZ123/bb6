import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45LBZeroCounter
open BB6Coverage BB6Coverage.Agent31Pump

/-- The F1 hole is avoided by a nested zero-pair stack recurrence. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | _,_ => none

def Q : List Bool := [true,true]
def Z : List Bool := [false,false]
def P : List Bool := [true,false]
def R : List Bool := [false,true,true,true]
def E (L : List Bool) (j : Nat) : Z0 := ⟨4,L,rep Q (j+1)++R⟩
private theorem popP (L : List Bool) (j : Nat) :
    run0 table 2 (E (P++L) j) = some (E L (j+1)) := by rfl
private theorem popEnd (j : Nat) : run0 table 2 (E [true] j) = some (E [] (j+1)) := by rfl
private theorem start (L R' : List Bool) : run0 table 2 ⟨4,false::L,Q++R'⟩ = some ⟨0,[true,false,true]++L,R'⟩ := by rfl
private theorem startEmpty (R' : List Bool) : run0 table 2 ⟨4,[],Q++R'⟩ = some ⟨0,[true,false,true],R'⟩ := by rfl
private theorem packet (L R' : List Bool) : run0 table 2 ⟨0,[true]++L,Q++R'⟩ = some ⟨0,[true]++Z++L,R'⟩ := by rfl
private theorem turn (L : List Bool) : run0 table 8 ⟨0,[true,false]++L,R⟩ = some (E L 0) := by rfl
private theorem zeroComm (j : Nat) : rep Z j++[false]=[false]++rep Z j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : Z++[false]=[false]++Z := by rfl
    simp only [rep,List.append_assoc]
    rw [ih,← List.append_assoc,h,List.append_assoc]
private theorem afterStart (L : List Bool) (j : Nat) :
    run0 table (2*j+8) ⟨0,[true,false,true]++L,rep Q j++R⟩ = some (E (rep Z j++[true]++L) 0) := by
  have h1 := sweepR table 0 [true] [] Q Z 2 packet j ([false,true]++L) R
  have h1' : run0 table (2*j) ⟨0,[true,false,true]++L,rep Q j++R⟩ = some ⟨0,[true,false]++(rep Z j++[true]++L),R⟩ := by
    have he : rep Z j++(false::true::L)=false::(rep Z j++true::L) := by
      change rep Z j++([false]++([true]++L))=[false]++(rep Z j++([true]++L))
      rw [← List.append_assoc (rep Z j) [false],zeroComm,List.append_assoc]
    simpa only [List.nil_append,List.append_assoc,he,List.cons_append] using h1
  simpa only [List.append_assoc] using join0 h1' (turn (rep Z j++[true]++L))
private theorem expandZ (L : List Bool) (j : Nat) :
    run0 table (2*j+10) (E (Z++L) j) = some (E (rep Z j++P++L) 0) := by
  have h1 := start (false::L) (rep Q j++R)
  have h2 := afterStart (false::L) j
  simpa only [E,rep,Z,P,List.append_assoc,List.cons_append,List.nil_append,show 2+(2*j+8)=2*j+10 by omega] using join0 h1 h2
private theorem expandEmpty (j : Nat) :
    run0 table (2*j+10) (E [] j) = some (E (rep Z j++[true]) 0) := by
  have h1 := startEmpty (rep Q j++R)
  have h2 := afterStart [] j
  simpa only [E,rep,List.append_nil,List.append_assoc,show 2+(2*j+8)=2*j+10 by omega] using join0 h1 h2

theorem oneZ (j : Nat) (L : List Bool) : ∃ t, 0<t ∧ run0 table t (E (Z++L) j) = some (E L (j+1)) := by
  induction j using Nat.strongRecOn generalizing L with
  | ind j ih =>
    have unwind : ∀ k a, k+a=j → ∀ L : List Bool,
        ∃ t, run0 table t (E (rep Z k++L) a) = some (E L j) := by
      intro k
      induction k with
      | zero =>
        intro a h L
        have he : a=j := by omega
        subst a
        exact ⟨0,by simp [rep,run0]⟩
      | succ k hk =>
        intro a h L
        obtain ⟨t,ht,hr⟩ := ih a (by omega) (rep Z k++L)
        obtain ⟨u,hu⟩ := hk (a+1) (by omega) L
        exact ⟨t+u,join0 (by simpa only [rep,List.append_assoc] using hr) hu⟩
    obtain ⟨t,ht⟩ := unwind j 0 (by omega) (P++L)
    have H := join0 (join0 (expandZ L j) (by simpa only [List.append_assoc] using ht)) (popP L j)
    exact ⟨_,by omega,H⟩
private theorem unwind (k j : Nat) (L : List Bool) :
    ∃ t, run0 table t (E (rep Z k++L) j) = some (E L (j+k)) := by
  induction k generalizing j with
  | zero => exact ⟨0,by simp [rep,run0]⟩
  | succ k ih =>
    obtain ⟨t,ht,hr⟩ := oneZ j (rep Z k++L)
    obtain ⟨u,hu⟩ := ih (j+1)
    exact ⟨t+u,by simpa only [show j+1+k=j+(k+1) by omega] using join0 (by simpa only [rep,List.append_assoc] using hr) hu⟩

def phase (n : Nat) : Z0 := E [] n
theorem entry : run0 table 13 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growthExists (n : Nat) : ∃ t, 0<t ∧ run0 table t (phase n) = some (phase (n+1)) := by
  obtain ⟨t,ht⟩ := unwind n 0 [true]
  have H := join0 (join0 (expandEmpty n) (by simpa only [Nat.zero_add] using ht)) (popEnd n)
  exact ⟨_,by omega,H⟩
noncomputable def cost (n : Nat) : Nat := Classical.choose (growthExists n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 13 cost entry
    (fun n => (Classical.choose_spec (growthExists n)).1)
    (fun n => (Classical.choose_spec (growthExists n)).2) m hm
#print axioms oneZ
#print axioms growthExists
#print axioms never
end BB6.Agent24Raw45LBZeroCounter
