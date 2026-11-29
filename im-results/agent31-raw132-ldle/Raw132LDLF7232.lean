import SweepPumping
import Lean.Elab.Tactic.Omega
namespace BB6.Agent31Raw132LDLF7232
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,2⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,3⟩)
  | _,_ => none

def O (n : Nat) := List.replicate n true
def Z (n : Nat) := List.replicate n false
def A (n : Nat) (R : List Bool) : Z0 := ⟨0,O n++[true,true,false,true,true],R⟩
def Live (x y : Z0) : Prop := ∃ k, run0 table k x = some y
theorem tr {x y z} (h : Live x y) (g : Live y z) : Live x z := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g; exact ⟨a+b,join0 h g⟩
theorem rep_comm (b : Bool) (n : Nat) (R : List Bool) :
    List.replicate n b ++ b::R = b::(List.replicate n b ++ R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]
theorem erase (n : Nat) (L R : List Bool) :
    run0 table n ⟨2,O n++L,R⟩ = some ⟨2,L,Z n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 table n ⟨2,O n++L,false::R⟩ = some ⟨2,L,Z (n+1)++R⟩
    simpa only [Z,List.replicate_succ,List.cons_append,rep_comm] using ih (false::R)

theorem zero_run (n : Nat) (R : List Bool) : run0 table (n+12) (A n (false::R)) = some (A 0 (Z n++true::R)) := by
  have h : run0 table 2 (A n (false::R)) = some ⟨2,O n++[true,true,false,true,true],true::R⟩ := by cases n <;> rfl
  have e := erase n [true,true,false,true,true] (true::R)
  have f : run0 table 10 ⟨2,[true,true,false,true,true],Z n++true::R⟩ = some (A 0 (Z n++true::R)) := by
    -- remaining two 1s erased, then fixed local rebuild
    rfl
  have h' := join0 (join0 h e) f
  simpa only [show 2+n+10=n+12 by omega] using h'

theorem one_run (n : Nat) (R : List Bool) : run0 table (n+18) (A n (true::false::false::R)) = some (A 0 (Z n++false::true::true::R)) := by
  have h : run0 table 8 (A n (true::false::false::R)) = some ⟨2,O n++[true,true,false,true,true],false::true::true::R⟩ := by cases n <;> rfl
  have e := erase n [true,true,false,true,true] (false::true::true::R)
  have f : run0 table 10 ⟨2,[true,true,false,true,true],Z n++false::true::true::R⟩ = some (A 0 (Z n++false::true::true::R)) := rfl
  have h' := join0 (join0 h e) f
  simpa only [show 8+n+10=n+18 by omega] using h' 

theorem extend (n : Nat) (R : List Bool) : run0 table 3 (A n (true::true::true::R)) = some (A (n+3) R) := by cases n <;> rfl

theorem consume (n : Nat) (R : List Bool) : Live (A 0 (Z (3*n)++R)) (A (3*n) R) := by
  induction n generalizing R with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    have a := ih (false::false::false::R)
    have b : Live (A (3*n) (false::false::false::R)) (A 0 (Z (3*n)++true::false::false::R)) := ⟨_,zero_run _ _⟩
    have c := ih (true::false::false::R)
    have d : Live (A (3*n) (true::false::false::R)) (A 0 (Z (3*n)++false::true::true::R)) := ⟨_,one_run _ _⟩
    have e := ih (false::true::true::R)
    have f : Live (A (3*n) (false::true::true::R)) (A 0 (Z (3*n)++true::true::true::R)) := ⟨_,zero_run _ _⟩
    have g := ih (true::true::true::R)
    have h : Live (A (3*n) (true::true::true::R)) (A (3*n+3) R) := ⟨3,extend _ _⟩
    have j := tr (tr (tr (tr (tr (tr (tr a b) c) d) e) f) g) h
    have zrep : Z (3*n)++false::false::false::R = Z (3*(n+1))++R := by
      rw [Nat.mul_succ]
      simp only [Z,List.replicate_succ,List.cons_append,rep_comm]
    rw [zrep] at j
    simpa only [Nat.mul_succ] using j

theorem blank_run (n : Nat) : run0 table (n+12) (A n []) = some (A 0 (Z n++[true])) := by
  have h : run0 table 2 (A n []) = some ⟨2,O n++[true,true,false,true,true],[true]⟩ := by cases n <;> rfl
  have e := erase n [true,true,false,true,true] [true]
  have f : run0 table 10 ⟨2,[true,true,false,true,true],Z n++[true]⟩ = some (A 0 (Z n++[true])) := rfl
  simpa only [show 2+n+10=n+12 by omega] using join0 (join0 h e) f

theorem blank_one (n : Nat) : run0 table (n+18) (A n [true]) = some (A 0 (Z n++[false,true,true])) := by
  have h : run0 table 8 (A n [true]) = some ⟨2,O n++[true,true,false,true,true],[false,true,true]⟩ := by cases n <;> rfl
  have e := erase n [true,true,false,true,true] [false,true,true]
  have f : run0 table 10 ⟨2,[true,true,false,true,true],Z n++[false,true,true]⟩ = some (A 0 (Z n++[false,true,true])) := rfl
  simpa only [show 8+n+10=n+18 by omega] using join0 (join0 h e) f

theorem growth (n : Nat) : ∃ k, 0<k ∧ run0 table k (A (3*n) []) = some (A (3*(n+1)) []) := by
  obtain ⟨a,ha⟩ := consume n [true]
  obtain ⟨b,hb⟩ := consume n [false,true,true]
  obtain ⟨c,hc⟩ := consume n [true,true,true]
  have h := join0 (join0 (join0 (join0 (join0 (join0 (blank_run (3*n)) ha) (blank_one (3*n))) hb) (zero_run (3*n) [true,true])) hc) (extend (3*n) [])
  refine ⟨(3*n+12)+a+(3*n+18)+b+(3*n+12)+c+3,by omega,?_⟩
  simpa only [Nat.mul_succ] using h

theorem first : run0 table 10 ⟨0,[],[]⟩ = some (A 0 []) := rfl
#print axioms consume
#print axioms growth
#print axioms first

theorem arbitrary_live (n : Nat) : ∃ t k, n≤t ∧ run0 table t ⟨0,[],[]⟩ = some (A (3*k) []) := by
  induction n with
  | zero => exact ⟨10,0,by omega,first⟩
  | succ n ih =>
    obtain ⟨t,k,ht,hr⟩ := ih
    obtain ⟨a,ha,hg⟩ := growth k
    exact ⟨t+a,k+1,by omega,join0 hr hg⟩
#print axioms arbitrary_live

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,ht,hr⟩ := arbitrary_live n
  have hz : (zrun table t start).map project = some (A (3*k) []) :=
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
end BB6.Agent31Raw132LDLF7232
