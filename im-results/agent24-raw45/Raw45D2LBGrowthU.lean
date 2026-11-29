import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2LBGrowthU
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | _,_ => none

def P : List Bool := [false,true]
def Q : List Bool := [true,false]
def Z : List Bool := [false,false]
def W : List Bool := [true,true,true,true]
def A (n : Nat) (L : List Bool) : Z0 := ⟨1,P++P++L,rep Q (2*n)++W⟩
def D (k j : Nat) (L : List Bool) : Z0 := ⟨1,rep Z (2*k+1)++P++L,rep Q (2*j)++W⟩
def E (n : Nat) (L : List Bool) : Z0 := ⟨1,L,rep Q (2*n+2)++W⟩
private theorem packet (L R : List Bool) :
    run0 table 6 ⟨1,P++L,Q++R⟩ = some ⟨1,P++Z++L,R⟩ := by rfl
private theorem turn (L : List Bool) :
    run0 table 8 ⟨1,P++L,W⟩ = some ⟨1,Z++L,W⟩ := by rfl
private theorem base (R L : List Bool) :
    run0 table 6 ⟨1,Z++P++L,[true]++R⟩ = some ⟨1,L,Q++Q++[true]++R⟩ := by rfl
private theorem recurse (L R : List Bool) :
    run0 table 8 ⟨1,Z++Z++Z++L,[true]++R⟩ = some ⟨1,P++P++Z++L,[true]++R⟩ := by rfl

private theorem enterD (n : Nat) (L : List Bool) :
    run0 table (12*n+8) (A n L) = some (D n 0 L) := by
  have h1 : run0 table (6*(2*n)) (A n L) = some ⟨1,P++rep Z (2*n)++P++L,W⟩ := by
    simpa only [A,List.nil_append,List.append_assoc] using
      sweepR table 1 P [] Q Z 6 packet (2*n) (P++L) W
  have h2 := turn (rep Z (2*n)++P++L)
  have H := join0 h1 (by simpa only [List.append_assoc] using h2)
  simpa only [D,rep,List.nil_append,List.append_assoc,show 6*(2*n)+8=12*n+8 by omega] using H

private theorem finishD (j : Nat) (L : List Bool) :
    run0 table 6 (D 0 j L) = some (E j L) := by
  cases j with
  | zero => simpa only [D,E,rep,List.append_assoc,List.append_nil,List.nil_append,List.cons_append,W] using base [true,true,true] L
  | succ j =>
    rw [D,E,show 2*(j+1)=2*j+2 by omega,show 2*j+2+2=2*j+4 by omega]
    simpa only [rep,Q,List.append_assoc,List.cons_append,List.nil_append] using base (false::rep Q (2*j+1)++W) L

private theorem nextD (k j : Nat) (L : List Bool) :
    run0 table 8 (D (k+1) j L) = some (A j (rep Z (2*k+1)++P++L)) := by
  have e : 2*(k+1)+1=2*k+3 := by omega
  rw [D,A,e]
  cases j with
  | zero => simpa only [rep,W,List.append_assoc,List.nil_append,List.cons_append] using recurse (rep Z (2*k)++P++L) [true,true,true]
  | succ j =>
    rw [show 2*(j+1)=2*j+2 by omega]
    simpa only [rep,Q,List.append_assoc,List.cons_append,List.nil_append] using recurse (rep Z (2*k)++P++L) (false::rep Q (2*j+1)++W)

/-- Nested induction: each subcall uses j<n, while the remaining zero stack decreases. -/
theorem complete (n : Nat) (L : List Bool) :
    ∃ t, 0<t ∧ run0 table t (A n L) = some (E n L) := by
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    have unwind : ∀ k j, k+j=n → ∀ L : List Bool,
        ∃ t, 0<t ∧ run0 table t (D k j L) = some (E n L) := by
      intro k
      induction k with
      | zero =>
        intro j h L
        have e : j=n := by omega
        subst j
        exact ⟨6,by decide,finishD n L⟩
      | succ k hk =>
        intro j h L
        have hj : j<n := by omega
        let L' := rep Z (2*k+1)++P++L
        obtain ⟨a,ha,hr⟩ := ih j hj L'
        obtain ⟨b,hb,hs⟩ := hk (j+1) (by omega) L
        have hjoin : run0 table a (A j L') = some (D k (j+1) L) := by
          simpa only [D,E,L',show 2*(j+1)=2*j+2 by omega] using hr
        exact ⟨8+a+b,by omega,join0 (join0 (nextD k j L) hjoin) hs⟩
    obtain ⟨t,ht,hr⟩ := unwind n 0 (by omega) L
    exact ⟨12*n+8+t,by omega,join0 (enterD n L) hr⟩

def phase (n : Nat) : Z0 := ⟨1,[],rep P (2*n+2)++[true,true,true]⟩
theorem entry : run0 table 14 ⟨0,[],[]⟩ = some (phase 0) := by rfl
private theorem outerStart (n : Nat) : run0 table 3 (phase n) = some (A n []) := by
  have h : run0 table 3 ⟨1,[],P++P++(rep P (2*n)++[true,true,true])⟩ =
      some ⟨1,P++P,[true]++rep P (2*n)++[true,true,true]⟩ := by rfl
  have hr : [true]++rep P (2*n)++[true,true,true] = rep Q (2*n)++W := by
    have hrot : [true]++rep P (2*n) = rep Q (2*n)++[true] := rotate true [false] (2*n)
    rw [hrot,List.append_assoc]
    rfl
  rw [hr] at h
  simpa only [phase,A,show 2*n+2=2*n+1+1 by omega,rep,List.append_assoc,List.append_nil] using h
private theorem outerEnd (n : Nat) : run0 table 5 (E n []) = some (phase (n+1)) := by
  have packetEnd (R : List Bool) : run0 table 5 ⟨1,[],Q++R⟩ =
      some ⟨1,[],P++[false]++Q++R⟩ := by rfl
  have h : run0 table 5 (E n []) = some ⟨1,[],P++([false]++rep Q (2*n+2))++W⟩ := by
    simpa only [E,show 2*n+2=2*n+1+1 by omega,rep,List.append_assoc] using packetEnd (rep Q (2*n+1)++W)
  have hr : [false]++rep Q (2*n+2) = rep P (2*n+2)++[false] := rotate false [true] (2*n+2)
  rw [hr] at h
  have hword : P++(rep P (2*n+2)++[false])++W = rep P (2*(n+1)+2)++[true,true,true] := by
    have hs : [false]++W = P++[true,true,true] := by rfl
    simp only [List.append_assoc]
    rw [hs,← List.append_assoc (rep P (2*n+2)) P,rep_snoc]
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [rep,List.append_assoc]
  rw [hword] at h
  exact h

theorem growthExists (n : Nat) : ∃ t, 0<t ∧ run0 table t (phase n) = some (phase (n+1)) := by
  obtain ⟨t,ht,hr⟩ := complete n []
  exact ⟨3+t+5,by omega,join0 (join0 (outerStart n) hr) (outerEnd n)⟩

noncomputable def cost (n : Nat) : Nat := Classical.choose (growthExists n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 14 cost entry
    (fun n => (Classical.choose_spec (growthExists n)).1)
    (fun n => (Classical.choose_spec (growthExists n)).2) m hm

#print axioms entry
#print axioms complete
#print axioms growthExists
#print axioms never
end BB6.Agent24Raw45D2LBGrowthU
