import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2RE1REPair
open BB6Coverage BB6Coverage.Agent31Pump

def table (v : Bool) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,false,0⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,true,4⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,v,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true) => some (some ⟨true,true,4⟩)
  | (5,true) => some (some ⟨false,false,0⟩)
  | _ => none

def O (n : Nat) : List Bool := rep [true] n
private theorem Oadd (a b : Nat) : O (a+b) = O a ++ O b := by
  induction a with
  | zero => simp [O,rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [O,rep] at ih ⊢; rw [ih,List.append_assoc]
private theorem Osucc (n : Nat) : O (n+1) = true::O n := rfl
private theorem rightPacket (v : Bool) (L R : List Bool) :
    run0 (table v) 1 ⟨4,[true]++L,[true]++R⟩ = some ⟨4,[true]++[true]++L,R⟩ := rfl
private theorem leftPacket (v : Bool) (L R : List Bool) :
    run0 (table v) 1 ⟨0,[true]++L,R⟩ = some ⟨0,L,[true]++R⟩ := rfl
private theorem rightSweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨4,true::L,O n++R⟩ = some ⟨4,true::(O n++L),R⟩ := by
  simpa only [Nat.one_mul,List.nil_append,List.cons_append,O] using
    sweepR (table v) 4 [true] [] [true] [true] 1 (rightPacket v) n L R
private theorem leftSweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨0,O n++L,R⟩ = some ⟨0,L,O n++R⟩ := by
  simpa only [Nat.one_mul,List.nil_append,O] using
    sweepL (table v) 0 [] [] [true] [true] 1 (leftPacket v) n L R

/-- Two zeros move towards one another, reducing their intervening ones by two. -/
private theorem squeeze (v : Bool) (k : Nat) (L R : List Bool) :
    run0 (table v) (4*k+5) ⟨0,false::L,O (2*k+2)++false::R⟩ =
      some ⟨0,false::true::L,O (2*k)++false::true::R⟩ := by
  have h1 : run0 (table v) 2 ⟨0,false::L,O (2*k+2)++false::R⟩ =
      some ⟨4,true::false::true::L,O (2*k)++false::R⟩ := rfl
  have h2 := rightSweep v (2*k) (false::true::L) (false::R)
  have h3 : run0 (table v) 3 ⟨4,true::(O (2*k)++false::true::L),false::R⟩ =
      some ⟨0,O (2*k)++false::true::L,false::true::R⟩ := by
    cases k with
    | zero => rfl
    | succ k => rfl
  have h4 := leftSweep v (2*k) (false::true::L) (false::true::R)
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have e : 2+2*k+3+2*k=4*k+5 := by omega
  simpa only [e] using H

def inwardCost : Nat → Nat
  | 0 => 0
  | n+1 => 4*n+5+inwardCost n
private theorem inward (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (inwardCost n) ⟨0,false::L,O (2*n)++false::R⟩ =
      some ⟨0,false::(O n++L),false::(O n++R)⟩ := by
  induction n generalizing L R with
  | zero => rfl
  | succ n ih =>
    have h1 := squeeze v n L R
    have h2 := ih (true::L) (true::R)
    have H := join0 h1 h2
    rw [show 2*(n+1)=2*n+2 by omega,inwardCost]
    simpa only [show O (n+1)=O n++[true] by rw [Oadd]; rfl, List.append_assoc, List.cons_append,List.nil_append] using H

private theorem rightFinish (v : Bool) (n : Nat) (L : List Bool) :
    run0 (table v) (n+1) ⟨4,true::L,O n⟩ = some ⟨4,false::true::(O n++L),[]⟩ := by
  have h1 := rightSweep v n L []
  have h2 : run0 (table v) 1 ⟨4,true::(O n++L),[]⟩ =
      some ⟨4,false::true::(O n++L),[]⟩ := rfl
  simpa only [List.append_nil] using join0 h1 h2

/-- The zero collision joins both blocks and sweeps back to the left boundary. -/
private theorem wrapLeft (k : Nat) :
    run0 (table false) (3*k+9) ⟨0,false::O k,false::O (k+1)⟩ =
      some ⟨0,[],O (2*k+2)++[false,true]⟩ := by
  have h1 : run0 (table false) 3 ⟨0,false::O k,false::O (k+1)⟩ =
      some ⟨4,true::true::O k,O (k+1)⟩ := rfl
  have h2 := rightFinish false (k+1) (true::O k)
  have h3 : run0 (table false) 2 ⟨4,false::true::(O (k+1)++true::O k),[]⟩ =
      some ⟨0,O (k+1)++true::O k,[false,true]⟩ := rfl
  have h4 := leftSweep false (2*k+2) [] [false,true]
  have e : O (k+1)++true::O k=O (2*k+2) := by
    change O (k+1)++O (k+1)=O (2*k+2)
    rw [← Oadd,show k+1+(k+1)=2*k+2 by omega]
  have H := join0 (join0 h1 h2) h3
  rw [e] at H
  have H' := join0 H (by simpa only [List.append_nil] using h4)
  have t : 3+(k+1+1)+2+(2*k+2)=3*k+9 := by omega
  simpa only [t] using H'

private theorem wrapRight (k : Nat) :
    run0 (table true) (3*k+10) ⟨0,false::O (k+1),false::O (k+2)⟩ =
      some ⟨0,[],O (2*k+4)++[false,true]⟩ := by
  have h1 : run0 (table true) 3 ⟨0,false::O (k+1),false::O (k+2)⟩ =
      some ⟨4,true::true::true::true::O (k+1),O k⟩ := rfl
  have h2 := rightFinish true k (true::true::true::O (k+1))
  have h3 : run0 (table true) 2 ⟨4,false::true::(O k++true::true::true::O (k+1)),[]⟩ =
      some ⟨0,O k++true::true::true::O (k+1),[false,true]⟩ := rfl
  have h4 := leftSweep true (2*k+4) [] [false,true]
  have e : O k++true::true::true::O (k+1)=O (2*k+4) := by
    change O k++O (k+4)=O (2*k+4)
    rw [← Oadd,show k+(k+4)=2*k+4 by omega]
  have H := join0 (join0 h1 h2) h3
  rw [e] at H
  have H' := join0 H (by simpa only [List.append_nil] using h4)
  have t : 3+(k+1)+2+(2*k+4)=3*k+10 := by omega
  simpa only [t] using H'

def phase (n : Nat) : Z0 := ⟨0,[],O (2*(n+2))++[false,true]⟩
def entryTime (v : Bool) : Nat := if v then 19 else 21
def epoch (v : Bool) (n : Nat) : Nat := inwardCost (n+2)+(if v then 3*n+13 else 3*n+15)
theorem entry (v : Bool) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase 0) := by cases v <;> rfl
theorem growth (v : Bool) (n : Nat) : run0 (table v) (epoch v n) (phase n) = some (phase (n+1)) := by
  have h1 := inward v (n+2) [] [true]
  have h1' : run0 (table v) (inwardCost (n+2)) (phase n) =
      some ⟨0,false::O (n+2),false::O (n+3)⟩ := by
    rw [show inwardCost (n+2)= (4*(n+1)+5)+inwardCost (n+1) by rfl] at h1 ⊢
    have he : O (n+2)++[true]=O (n+3) := by change O (n+2)++O 1=O (n+3); rw [← Oadd]
    simp only [List.append_nil,he] at h1
    have t : 4*(n+1)+5+inwardCost (n+1)=1+(4*(n+1)+4+inwardCost (n+1)) := by omega
    rw [t,run0_add] at h1 ⊢
    exact h1
  cases v
  · have H := join0 h1' (wrapLeft (n+2))
    simpa only [epoch,phase,ite_false, Bool.false_eq_true, show 3*(n+2)+9=3*n+15 by omega,show 2*(n+2)+2=2*(n+1+2) by omega] using H
  · have H := join0 h1' (wrapRight (n+1))
    simpa only [epoch,phase,ite_true,show 3*(n+1)+10=3*n+13 by omega,show 2*(n+1)+4=2*(n+1+2) by omega] using H

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) phase (entryTime v) (epoch v) (entry v)
    (fun n => by cases v <;> simp [epoch] <;> omega) (growth v) m hm
#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2RE1REPair
