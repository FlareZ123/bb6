import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneLD57
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def O (n : Nat) := rep [true] n
def E (m k r : Nat) : Z0 := ⟨4,false::(O m ++ false::O k),O r⟩
def Live (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 table t a = some b
theorem compose {a b c} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨s,hs,g⟩ := g
  exact ⟨t+s,by omega,join0 h g⟩

theorem appendO (m n : Nat) : O m ++ O n = O (m+n) := by
  induction m with
  | zero => simp [O,rep]
  | succ m ih =>
    rw [Nat.succ_add]
    change true::(O m ++ O n) = true::O (m+n)
    rw [ih]

theorem leftSweep (n : Nat) (L R : List Bool) :
    run0 table (5*n) ⟨4,false::false::(O n ++ L),R⟩ =
      some ⟨4,false::false::L,O n ++ R⟩ := by
  simpa only [O,List.nil_append,List.cons_append] using
    sweepL table 4 [false,false] [] [true] [true] 5 (by intro L R; rfl) n L R

theorem rightSweep (n : Nat) (L R : List Bool) :
    run0 table n ⟨4,true::L,O n ++ R⟩ =
      some ⟨4,true::(O n ++ L),R⟩ := by
  simpa only [O,List.nil_append,List.cons_append,Nat.one_mul] using
    sweepR table 4 [true] [] [true] [true] 1 (by intro L R; rfl) n L R

theorem descend (n k r : Nat) : Live (E (n+4) k r) (E (n+2) (k+1) (r+1)) := by
  have a : run0 table 5 (E (n+4) k r) =
      some ⟨4,false::false::(O n ++ false::O k),true::false::true::O r⟩ := by rfl
  have b := leftSweep n (false::O k) (true::false::true::O r)
  have c : run0 table 4 ⟨4,false::false::false::O k,O n ++ true::false::true::O r⟩ =
      some ⟨4,true::false::true::O k,O n ++ true::false::true::O r⟩ := by
    cases n <;> rfl
  have eq : O n ++ true::false::true::O r = O (n+1) ++ false::true::O r := by
    change O n ++ (O 1 ++ false::true::O r) = _
    rw [← List.append_assoc,appendO]
  rw [eq] at c
  rw [eq] at b
  have d := rightSweep (n+1) (false::true::O k) (false::true::O r)
  have e : run0 table 1 ⟨4,true::(O (n+1) ++ false::true::O k),false::true::O r⟩ =
      some (E (n+2) (k+1) (r+1)) := rfl
  have h := join0 (join0 (join0 (join0 a b) c) d) e
  exact ⟨_,by omega,h⟩

theorem finish (k r : Nat) : Live (E 2 k (r+1)) (E (k+r+4) 1 0) := by
  have a : run0 table 9 (E 2 k (r+1)) =
      some ⟨4,false::false::O (k+3),O r⟩ := by rfl
  have b := leftSweep (k+3) [] (O r)
  have b' : run0 table (5*(k+3)) ⟨4,false::false::O (k+3),O r⟩ =
      some ⟨4,[false,false],O (k+3+r)⟩ := by
    simpa only [List.append_nil,appendO] using b
  have c : run0 table 4 ⟨4,[false,false],O (k+3+r)⟩ =
      some ⟨4,[true,false,true],O (k+3+r)⟩ := by rfl
  have d := rightSweep (k+3+r) [false,true] []
  have d' : run0 table (k+3+r) ⟨4,[true,false,true],O (k+3+r)⟩ =
      some ⟨4,true::(O (k+3+r) ++ [false,true]),[]⟩ := by
    simpa only [List.append_nil] using d
  have e : run0 table 1 ⟨4,true::(O (k+3+r) ++ [false,true]),[]⟩ =
      some (E (k+3+r+1) 1 0) := rfl
  have h := join0 (join0 (join0 (join0 a b') c) d') e
  exact ⟨9+5*(k+3)+4+(k+3+r)+1,by omega,by simpa only [show k+3+r+1=k+r+4 by omega] using h⟩

theorem reduce (n k r : Nat) :
    Live (E (2*n+4) k r) (E 2 (k+n+1) (r+n+1)) := by
  induction n generalizing k r with
  | zero => exact descend 0 k r
  | succ n ih =>
    have a := descend (2*n+2) k r
    have b := ih (k+1) (r+1)
    have h := compose a b
    simpa only [show 2*n+2+4=2*(n+1)+4 by omega,
      show k+1+n+1=k+(n+1)+1 by omega,
      show r+1+n+1=r+(n+1)+1 by omega] using h

def family (n : Nat) := E (2*n+4) 1 0
theorem seed : run0 table 29 ⟨0,[],[]⟩ = some (family 0) := rfl

theorem growth (n : Nat) : Live (family n) (family (n+1)) := by
  have a := reduce n 1 0
  have b := finish (1+n+1) n
  have b' : Live (E 2 (1+n+1) (0+n+1)) (E (2*(n+1)+4) 1 0) := by
    simpa only [Nat.zero_add,show 1+n+1+n+4=2*(n+1)+4 by omega] using b
  exact compose a b'

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (family k) := by
    intro k
    induction k with
    | zero => exact ⟨29,by omega,seed⟩
    | succ k ih =>
      obtain ⟨t,ht,hr⟩ := ih
      obtain ⟨s,hs,h⟩ := growth k
      exact ⟨t+s,by omega,join0 hr h⟩
  intro n
  obtain ⟨t,ht,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (family n) :=
    (run_project table t start).trans hr
  cases h : Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
end BB6.Agent32Raw30ZeroREOneLD57
