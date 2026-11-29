import SweepPumping
import WeightedTNF

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw17D0OneLeCounter
open BB6Coverage BB6Coverage.Agent31Pump

def move (w r : Bool) (q : Fin 6) : Option Transition := some (some ⟨w,r,q⟩)

/-- Exact residual cylinder 1RB1RE1RC0LC1LB0RD1LE---1RA1LF0RA0LF.
    D1 is unassigned, not a forced halt. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => move true true 1
  | 0,true => move true true 4
  | 1,false => move true true 2
  | 1,true => move false false 2
  | 2,false => move true false 1
  | 2,true => move false true 3
  | 3,false => move true false 4
  | 4,false => move true true 0
  | 4,true => move true false 5
  | 5,false => move false true 0
  | 5,true => move false false 5
  | _,_ => none

def digits : List Bool → List Bool
  | [] => []
  | b::bs => [false,false,false,false,b] ++ digits bs

def inc : List Bool → List Bool
  | [] => [true]
  | false::bs => true::bs
  | true::bs => false::inc bs

def carries : List Bool → Nat
  | true::bs => carries bs+1
  | _ => 0

def reset (bs : List Bool) : Z0 := ⟨3,[false,false,false],true::digits bs⟩

def scan (k : Nat) (bs : List Bool) : Z0 :=
  ⟨3,[false,false] ++ List.replicate (2+5*k) true ++ [false],(digits bs).tail⟩

def zeros (n : Nat) := List.replicate n false

def ones (n : Nat) := List.replicate n true

theorem first : run0 table 41 ⟨0,[],[]⟩ = some (reset [true]) := by rfl

theorem reset_to_scan (bs : List Bool) : run0 table 10 (reset bs) = some (scan 0 bs) := by
  cases bs <;> rfl

/-- Seven moves process an occupied bit. The tape left of the scanner
    expands by five ones; the next bit remains untouched. -/
theorem carry_block (L R : List Bool) (b : Bool) :
    run0 table 7 ⟨3,false::false::L,[false,false,false,true,b]++R⟩ =
      some ⟨3,b::false::true::true::true::true::true::L,R⟩ := by rfl

theorem carry_end (L : List Bool) :
    run0 table 7 ⟨3,false::false::L,[false,false,false,true]⟩ =
      some ⟨3,[false,false,true,true,true,true,true]++L,[]⟩ := by rfl

theorem carry (k : Nat) (bs : List Bool) :
    run0 table 7 (scan k (true::bs)) = some (scan (k+1) bs) := by
  have he : 2+5*(k+1) = (2+5*k)+5 := by omega
  cases bs with
  | nil =>
    have h := carry_end (ones (2+5*k) ++ [false])
    simpa only [scan,digits,ones,he,List.replicate_succ,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,List.tail_cons,List.tail_nil] using h
  | cons b bs =>
    have h := carry_block (ones (2+5*k) ++ [false]) ([false,false,false,b] ++ digits bs) false
    simpa only [scan,digits,ones,he,List.replicate_succ,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,List.tail_cons,List.tail_nil] using h

/-- First empty bit: nine moves set it and four moves prepare the erase sweep. -/
theorem zero_block (L R : List Bool) :
    run0 table 13 ⟨3,false::false::L,[false,false,false,false]++R⟩ =
      some ⟨5,[true,true,true,true,true]++L,true::R⟩ := by rfl

theorem zero_end (L : List Bool) :
    run0 table 13 ⟨3,false::false::L,[]⟩ =
      some ⟨5,[true,true,true,true,true]++L,[true]⟩ := by rfl

theorem erase (n : Nat) (L R : List Bool) :
    run0 table n ⟨5,ones n++L,R⟩ = some ⟨5,L,zeros n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 table n ⟨5,ones n++L,false::R⟩ = some ⟨5,L,zeros (n+1)++R⟩
    have h := ih (false::R)
    simpa only [zeros,List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append] using h

theorem finish_frame (R : List Bool) :
    run0 table 6 ⟨5,[false],false::false::false::R⟩ =
      some ⟨3,[false,false,false],true::R⟩ := by rfl

theorem digits_prefix (k : Nat) (bs : List Bool) :
    digits (zeros k ++ true::bs) = zeros (4+5*k) ++ true::digits bs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : 4+5*(k+1) = (4+5*k)+5 := by omega
    simp only [zeros,List.replicate_succ,List.cons_append,digits] at ih ⊢
    rw [ih,he]
    rfl

theorem clear_finish (k : Nat) (bs : List Bool) :
    run0 table ((7+5*k)+6) ⟨5,ones (7+5*k)++[false],true::digits bs⟩ =
      some (reset (zeros k ++ true::bs)) := by
  have he : 7+5*k=(4+5*k)+3 := by omega
  have h := erase (7+5*k) [false] (true::digits bs)
  have h' := finish_frame (zeros (4+5*k)++true::digits bs)
  have h'' : run0 table 6 ⟨5,[false],zeros (7+5*k)++true::digits bs⟩ =
      some (reset (zeros k ++ true::bs)) := by
    unfold reset
    rw [digits_prefix]
    rw [show zeros (7+5*k)=false::false::false::zeros (4+5*k) by rw [he]; rfl]
    exact h'
  exact join0 h h''

theorem stop_zero (k : Nat) (bs : List Bool) :
    run0 table (26+5*k) (scan k (false::bs)) = some (reset (zeros k ++ true::bs)) := by
  have h := zero_block (ones (2+5*k)++[false]) (digits bs)
  have he : 7+5*k=(2+5*k)+5 := by omega
  have h' : run0 table 13 (scan k (false::bs)) =
      some ⟨5,ones (7+5*k)++[false],true::digits bs⟩ := by
    simpa only [scan,digits,ones,he,List.replicate_succ,List.cons_append,List.append_assoc,List.tail_cons,List.nil_append] using h
  have H := join0 h' (clear_finish k bs)
  rw [show 13+(7+5*k+6)=26+5*k by omega] at H
  exact H

theorem stop_end (k : Nat) :
    run0 table (26+5*k) (scan k []) = some (reset (zeros k ++ [true])) := by
  have h := zero_end (ones (2+5*k)++[false])
  have he : 7+5*k=(2+5*k)+5 := by omega
  have h' : run0 table 13 (scan k []) =
      some ⟨5,ones (7+5*k)++[false],[true]⟩ := by
    simpa only [scan,digits,ones,he,List.replicate_succ,List.cons_append,List.append_assoc,List.tail_nil,List.nil_append] using h
  have H := join0 h' (clear_finish k [])
  rw [show 13+(7+5*k+6)=26+5*k by omega] at H
  exact H

/-- Uniform carry/erase theorem for all finite bitlists, not a finite cutoff. -/
theorem scan_increment (k : Nat) (bs : List Bool) :
    run0 table (26+5*k+12*carries bs) (scan k bs) =
      some (reset (zeros k ++ inc bs)) := by
  induction bs generalizing k with
  | nil => exact stop_end k
  | cons b bs ih =>
    cases b with
    | false => exact stop_zero k bs
    | true =>
      have H := join0 (carry k bs) (ih (k+1))
      have he : 7+(26+5*(k+1)+12*carries bs)=26+5*k+12*carries (true::bs) := by simp [carries]; omega
      rw [he] at H
      simpa only [inc,zeros,List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append] using H

def bits : Nat → List Bool
  | 0 => [true]
  | n+1 => inc (bits n)

def family (n : Nat) : Z0 := reset (bits n)
def cost (n : Nat) : Nat := 36+12*carries (bits n)

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := join0 (reset_to_scan (bits n)) (scan_increment 0 (bits n))
  rw [show 10+(26+5*0+12*carries (bits n))=36+12*carries (bits n) by omega] at H
  simpa [family,cost,bits,zeros] using H

theorem positive (n : Nat) : 0 < cost n := by unfold cost; omega

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 41 cost first positive growth m hm

#print axioms scan_increment
#print axioms growth
#print axioms never

end BB6.Agent9Raw17D0OneLeCounter

namespace BB6Generated.Raw17D0OneLeCounter
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17D0OneLeCounter.table
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9Raw17D0OneLeCounter.never m hm)
#print axioms safe
end BB6Generated.Raw17D0OneLeCounter
