import SweepPumping
import Lean.Elab.Tactic.Omega
namespace BB6.Agent31Raw132LD0LE3542
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def bits (n : Nat) := rep [true,false] n
def stack (n : Nat) := rep [true,true] n

theorem rep_add' (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m ++ rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => simp only [Nat.succ_add,rep,ih,List.append_assoc]

theorem scan_local (L R : List Bool) :
  run0 table 2 ⟨0,false::L,[true,false]++R⟩ = some ⟨0,false::true::true::L,R⟩ := rfl

theorem scan (n : Nat) (L R : List Bool) :
    run0 table (2*n) ⟨0,false::L,bits n++R⟩ = some ⟨0,false::(stack n++L),R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (scan_local L (bits n++R)) (ih (true::true::L))
    rw [Nat.mul_succ,Nat.add_comm (2*n) 2]
    have he : stack n ++ true::true::L = stack (n+1) ++ L := by
      unfold stack
      rw [rep_add' [true,true] n 1]
      simp only [rep,List.append_assoc,List.nil_append,List.append_nil,List.cons_append]
    rw [he] at h
    exact h

theorem scan_start (p : Nat) (R : List Bool) :
    run0 table (2+2*p) ⟨0,[],bits (p+1)++R⟩ = some ⟨0,false::stack (p+1),R⟩ := by
  have h : run0 table 2 ⟨0,[],[true,false]++(bits p++R)⟩ = some ⟨0,[false,true,true],bits p++R⟩ := rfl
  have h' := join0 h (scan p [true,true] R)
  have he : stack p ++ [true,true] = stack (p+1) := by unfold stack; rw [rep_add' [true,true] p 1]; rfl
  rw [he] at h'
  exact h'

theorem back_local (L R : List Bool) :
    run0 table 8 ⟨0,[true,true]++L,[false,false]++R⟩ = some ⟨0,L,[false,false,true,false]++R⟩ := rfl

theorem back (n : Nat) (L R : List Bool) :
    run0 table (8*n) ⟨0,stack n++L,[false,false]++R⟩ = some ⟨0,L,[false,false]++bits n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (back_local (stack n++L) R) (ih ([true,false]++R))
    rw [Nat.mul_succ,Nat.add_comm (8*n) 8]
    have he : bits n ++ [true,false] ++ R = bits (n+1) ++ R := by
      unfold bits; rw [rep_add' [true,false] n 1]; rfl
    simpa only [stack,rep,List.cons_append,List.nil_append,List.append_assoc,← he] using h

def hub (p q : Nat) : Z0 := ⟨0,[],bits (p+1)++[false,false]++bits q++[false]⟩

theorem stack_comm (p : Nat) : true::stack p = stack p++[true] := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change true::true::true::stack p = true::true::(stack p++[true])
    rw [← ih]

theorem marker (p q : Nat) : ∃ k, 0<k ∧ run0 table k (hub p (q+1)) = some (hub (p+2) q) := by
  have s := scan_start p ([false,false]++bits (q+1)++[false])
  have t : run0 table 8 ⟨0,false::stack (p+1),[false,false,true,false]++bits q++[false]⟩ =
    some ⟨0,stack (p+1)++[true],[false,false,false,false]++bits q++[false]⟩ := by
    -- Trigger needs only the first two stack ones; the untouched tail is arbitrary.
    have h (L R : List Bool) : run0 table 8 ⟨0,false::true::true::L,[false,false,true,false]++R⟩ =
      some ⟨0,true::true::true::L,[false,false,false,false]++R⟩ := rfl
    have hh := h (stack p) (bits q++[false])
    have he := stack_comm p
    change run0 table 8 ⟨0,false::true::true::stack p,false::false::true::false::(bits q++[false])⟩ =
      some ⟨0,true::true::(stack p++[true]),false::false::false::false::(bits q++[false])⟩
    rw [← he]
    exact hh
  have b := back (p+1) [true] ([false,false]++bits q++[false])
  have f (R : List Bool) : run0 table 8 ⟨0,[true],[false,false]++R⟩ = some ⟨0,[],[true,false,true,false]++R⟩ := rfl
  have j := join0 (join0 (join0 s t) b) (f (bits (p+1)++([false,false]++bits q++[false])))
  refine ⟨(2+2*p)+8+8*(p+1)+8,by omega,?_⟩
  simpa only [hub,bits,rep,List.append_assoc,List.cons_append,List.nil_append] using j

theorem reset (p : Nat) : ∃ k, 0<k ∧ run0 table k (hub p 0) = some (hub 1 (p+1)) := by
  have s := scan_start p [false,false,false]
  have t (L : List Bool) : run0 table 13 ⟨0,false::true::true::L,[false,false,false]⟩ =
    some ⟨0,true::true::L,[false,false,true,false,false]⟩ := rfl
  have b := back (p+1) [] [true,false,false]
  simp only [List.append_nil] at b
  have f (R : List Bool) : run0 table 16 ⟨0,[],[false,false,true,false]++R⟩ =
    some ⟨0,[],[true,false,true,false,false,false]++R⟩ := rfl
  have j := join0 (join0 (join0 s (t (stack p))) b) (f (bits p++[true,false,false]))
  refine ⟨(2+2*p)+13+8*(p+1)+16,by omega,?_⟩
  have he : bits p ++ [true,false,false] = bits (p+1) ++ [false] := by
    unfold bits
    rw [rep_add' [true,false] p 1]
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil]
  have hh : run0 table (2+2*p+13+8*(p+1)+16) (hub p 0) =
    some ⟨0,[],[true,false,true,false,false,false]++(bits p++[true,false,false])⟩ := by simpa only [hub,bits,rep,List.append_assoc,List.cons_append,List.nil_append] using j
  rw [he] at hh
  exact hh

theorem first : run0 table 78 ⟨0,[],[]⟩ = some (hub 1 2) := by rfl

theorem arbitrary_live (n : Nat) : ∃ t p q, n≤t ∧ run0 table t ⟨0,[],[]⟩ = some (hub p q) := by
  induction n with
  | zero => exact ⟨78,1,2,by omega,first⟩
  | succ n ih =>
    obtain ⟨t,p,q,ht,h⟩ := ih
    cases q with
    | zero =>
      obtain ⟨k,hk,he⟩ := reset p
      exact ⟨t+k,1,p+1,by omega,join0 h he⟩
    | succ q =>
      obtain ⟨k,hk,he⟩ := marker p q
      exact ⟨t+k,p+2,q,by omega,join0 h he⟩

#print axioms first
#print axioms marker
#print axioms reset
#print axioms arbitrary_live

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,p,q,ht,hr⟩ := arbitrary_live n
  have hz : (zrun table t start).map project = some (hub p q) :=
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
end BB6.Agent31Raw132LD0LE3542
