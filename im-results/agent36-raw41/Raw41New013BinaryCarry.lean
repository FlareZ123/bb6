import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child013BinaryCarry
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,false,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def T : List Bool := [true,true,true,false]
def tail : List Bool := [true,true,false]
def left (k : Nat) : List Bool := false :: (rep T k ++ tail)

/-- Four-cell blocks encode the pending binary carry digits, little-endian. -/
def blocks : List Bool → List Bool
  | [] => []
  | b::bs => false::false::false::b::blocks bs

def C (k : Nat) (r : List Bool) : Z0 := ⟨2,left k,r⟩
def D (k : Nat) (r : List Bool) : Z0 := ⟨3,left k,r⟩

/-- The side conditions exclude the sole empty-zero boundary where the
local carry rule would no longer have a four-cell lookahead. -/
inductive Safe : Z0 → Prop
  | empty (k : Nat) : Safe (C (k+1) [])
  | one (k : Nat) (bs : List Bool) : Safe (C k (true::blocks bs))
  | zeroSucc (k : Nat) (bs : List Bool) : Safe (C (k+1) (false::blocks bs))
  | zeroBase (b : Bool) (bs : List Bool) : Safe (C 0 (false::blocks (b::bs)))
  | drain (k : Nat) (b : Bool) (bs : List Bool) : Safe (D k (false::blocks (b::bs)))

theorem empty_move (k : Nat) :
    run0 table 10 (C (k+1) []) = some (D k (false::blocks [true])) := by rfl

theorem one_empty (k : Nat) :
    run0 table 4 (C k (true::blocks [])) = some (C (k+1) []) := by rfl

theorem one_move (k : Nat) (b : Bool) (bs : List Bool) :
    run0 table 4 (C k (true::blocks (b::bs))) = some (C (k+1) (b::blocks bs)) := by rfl

theorem zero_left (k : Nat) (bs : List Bool) :
    run0 table 10 (C (k+1) (false::blocks bs)) =
      some (D k (false::blocks (true::bs))) := by rfl

theorem zero_flip (b : Bool) (bs : List Bool) :
    run0 table 12 (C 0 (false::blocks (b::bs))) =
      some (C 0 (true::blocks (b::bs))) := by rfl

theorem drain_move (k : Nat) (b : Bool) (bs : List Bool) :
    run0 table 8 (D (k+1) (false::blocks (b::bs))) =
      some (D k (false::blocks (false::b::bs))) := by rfl

theorem drain_end (b : Bool) (bs : List Bool) :
    run0 table 10 (D 0 (false::blocks (b::bs))) =
      some (C 0 (false::blocks (b::bs))) := by rfl

/-- A finite collection of exact positive-cost local rules is closed on
an unbounded language. No bound on the carry length is imposed. -/
theorem closed {z : Z0} (h : Safe z) :
    ∃ t z', 0 < t ∧ run0 table t z = some z' ∧ Safe z' := by
  cases h with
  | empty k =>
      exact ⟨10,_,by decide,empty_move k,Safe.drain k true []⟩
  | one k bs =>
      cases bs with
      | nil => exact ⟨4,_,by decide,one_empty k,Safe.empty k⟩
      | cons b bs =>
          cases b with
          | false => exact ⟨4,_,by decide,one_move k false bs,Safe.zeroSucc k bs⟩
          | true => exact ⟨4,_,by decide,one_move k true bs,Safe.one (k+1) bs⟩
  | zeroSucc k bs =>
      exact ⟨10,_,by decide,zero_left k bs,Safe.drain k true bs⟩
  | zeroBase b bs =>
      exact ⟨12,_,by decide,zero_flip b bs,Safe.one 0 (b::bs)⟩
  | drain k b bs =>
      cases k with
      | zero => exact ⟨10,_,by decide,drain_end b bs,Safe.zeroBase b bs⟩
      | succ k => exact ⟨8,_,by decide,drain_move k b bs,Safe.drain k false (b::bs)⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t z, k ≤ t ∧
      run0 table t ⟨0,[],[]⟩ = some z ∧ Safe z := by
    intro k
    induction k with
    | zero => exact ⟨18,C 1 [],by decide,by rfl,Safe.empty 0⟩
    | succ k ih =>
        obtain ⟨t,z,ht,hr,hs⟩ := ih
        obtain ⟨s,z',hp,hstep,hs'⟩ := closed hs
        exact ⟨t+s,z',by omega,join0 hr hstep,hs'⟩
  intro n
  obtain ⟨t,c,ht,hr,_⟩ := arbitrary n
  have hz : (zrun table t Agent31Pump.start).map project = some c :=
    (run_project table t Agent31Pump.start).trans hr
  cases h : zrun table t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
      have H := zrun_sound table m hm t Agent31Pump.start z h
      rw [Agent31Pump.start_embed] at H
      rw [show t=n+(t-n) by omega,run_append] at H
      cases he : run m n blank with
      | none => simp [he] at H
      | some c => rfl

#print axioms closed
#print axioms never
end BB6.Agent36Raw41Child013BinaryCarry
