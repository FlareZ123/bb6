import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.OneRF1312
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := FAR.fromCodes [7,9,0,8,14,21,18,24,23,6,3,23]
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def p : List Bool := [true,false,false,true]
def q : List Bool := [true,true,true,false]
def r : List Bool := [false,true,true,true]
def a : List Bool := [true,true,true,true,true,true,true,true,true,true]
def b : List Bool := [false,true,true,true,true,true,true,true,true]
def c : List Bool := [true,true,true,true,false,false,true,false,true,true,true,true]
def d : List Bool := [false,true,true,false,false,true,false,true,true,true,true]
def e : List Bool := [false,false,true,false]

theorem rep_snoc (W : List Bool) (n : Nat) (L : List Bool) : rep W n ++ W ++ L = rep W (n+1) ++ L := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simpa only [rep,List.append_assoc] using congrArg (W ++ ·) ih

theorem rotate (n : Nat) (R : List Bool) : rep q n ++ [true,true,true] ++ R = [true,true,true] ++ rep r n ++ R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [← List.append_assoc (rep q n), ih]
    rfl

theorem begin (L : List Bool) : run0 table 8 (F (true::L) []) = some (B (true::L) [true,true,true]) := rfl

theorem scanB (L R : List Bool) : run0 table 4 (B (p++L) R) = some (B L (q++R)) := rfl

theorem scanBs (n : Nat) (L R : List Bool) : run0 table (4*n) (B (rep p n++L) R) = some (B L (rep q n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (scanB (rep p n++L) R) (ih (q++R))
    rw [show 4*(n+1)=4+4*n by omega]
    rw [← rep_snoc q n R]
    simpa only [rep,List.append_assoc] using h

theorem scanF (L R : List Bool) : run0 table 4 (F (true::L) (r++R)) = some (F (p++true::L) R) := rfl

theorem scanFs (n : Nat) (L R : List Bool) : run0 table (4*n) (F (true::L) (rep r n++R)) = some (F (rep p n++true::L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (scanF L (rep r n++R)) (ih (false::false::true::true::L))
    rw [show 4*(n+1)=4+4*n by omega]
    rw [← rep_snoc p n (true::L)]
    simpa only [rep,List.append_assoc,p,List.cons_append,List.nil_append] using h

theorem coreAC (L R : List Bool) : run0 table 5 (B (true::true::L) (true::true::true::R)) = some (F (p++false::L) R) := rfl

theorem coreB (L R : List Bool) : run0 table 13 (B (b++L) (true::true::true::R)) = some (F (c++L) R) := rfl

theorem coreD (L R : List Bool) : run0 table 31 (B (d++L) (true::true::true::R)) = some (F (a++e++L) R) := rfl

theorem prep (n : Nat) (W : List Bool) :
    run0 table (8+4*(n+1)) (F (rep p (n+1)++W) []) =
      some (B W ([true,true,true]++rep r (n+1))) := by
  have h : run0 table 8 (F (rep p (n+1)++W) []) = some (B (rep p (n+1)++W) [true,true,true]) :=
    begin (false::false::true::(rep p n++W))
  have H := join0 h (scanBs (n+1) W [true,true,true])
  have hr := rotate (n+1) []
  simp only [List.append_nil] at hr
  rw [hr] at H
  exact H

def Exec (u v : Z0) : Prop := ∃ k, 0<k ∧ run0 table k u = some v

theorem Exec.trans {u v w : Z0} (h : Exec u v) (g : Exec v w) : Exec u w := by
  obtain ⟨k,hk,hr⟩ := h
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 hr hs⟩

theorem phaseA (n : Nat) (S : List Bool) :
    Exec (F (rep p (n+1)++a++S) []) (F (rep p (n+2)++b++S) []) := by
  have h := prep n (a++S)
  have j := coreAC ([true,true,true,true,true,true,true,true]++S) (rep r (n+1))
  have k := scanFs (n+1) (false::false::true::b++S) []
  simp only [List.append_nil] at k
  have H := join0 (join0 h j) k
  refine ⟨8+4*(n+1)+5+4*(n+1),by omega,?_⟩
  simp only [List.append_assoc]
  rw [← rep_snoc p (n+1) (b++S)]
  simpa only [p,List.append_assoc,List.cons_append,List.nil_append] using H

theorem phaseB (n : Nat) (S : List Bool) :
    Exec (F (rep p (n+1)++b++S) []) (F (rep p (n+1)++c++S) []) := by
  have h := prep n (b++S)
  have j := coreB S (rep r (n+1))
  have k := scanFs (n+1) ([true,true,true,false,false,true,false,true,true,true,true]++S) []
  simp only [List.append_nil] at k
  have H := join0 (join0 h j) k
  exact ⟨8+4*(n+1)+13+4*(n+1),by omega,by simpa only [List.append_assoc,c,a,List.cons_append,List.nil_append] using H⟩

theorem phaseC (n : Nat) (S : List Bool) :
    Exec (F (rep p (n+1)++c++S) []) (F (rep p (n+2)++d++S) []) := by
  have h := prep n (c++S)
  have j := coreAC ([true,true,false,false,true,false,true,true,true,true]++S) (rep r (n+1))
  have k := scanFs (n+1) (false::false::true::d++S) []
  simp only [List.append_nil] at k
  have H := join0 (join0 h j) k
  refine ⟨8+4*(n+1)+5+4*(n+1),by omega,?_⟩
  simp only [List.append_assoc]
  rw [← rep_snoc p (n+1) (d++S)]
  simpa only [p,List.append_assoc,List.cons_append,List.nil_append] using H

theorem phaseD (n : Nat) (S : List Bool) :
    Exec (F (rep p (n+1)++d++S) []) (F (rep p (n+1)++a++e++S) []) := by
  have h := prep n (d++S)
  have j := coreD S (rep r (n+1))
  have k := scanFs (n+1) ([true,true,true,true,true,true,true,true,true]++e++S) []
  simp only [List.append_nil] at k
  have H := join0 (join0 h j) k
  exact ⟨8+4*(n+1)+31+4*(n+1),by omega,by simpa only [List.append_assoc,c,a,List.cons_append,List.nil_append] using H⟩

def seed (n : Nat) (S : List Bool) : Z0 := F (rep p (n+1)++a++S) []

theorem seed_return (n : Nat) (S : List Bool) : Exec (seed n S) (seed (n+2) (e++S)) := by
  have h := (phaseA n S).trans ((phaseB (n+1) S).trans ((phaseC (n+1) S).trans (phaseD (n+2) S)))
  simpa only [seed,List.append_assoc] using h

theorem first : run0 table 407 ⟨0,[],[]⟩ = some (seed 4 [false,false,true,false,true,true]) := rfl

theorem live (n : Nat) : ∃ t k S, n≤t ∧ run0 table t ⟨0,[],[]⟩ = some (seed k S) := by
  induction n with
  | zero => exact ⟨407,4,[false,false,true,false,true,true],by omega,first⟩
  | succ n ih =>
    obtain ⟨t,k,S,ht,h⟩ := ih
    obtain ⟨d,hd,hs⟩ := seed_return k S
    exact ⟨t+d,k+2,e++S,by omega,join0 h hs⟩
#print axioms live
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,S,ht,hr⟩ := live n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (seed k S) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some a =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start a h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent34F344F1.OneRF1312
