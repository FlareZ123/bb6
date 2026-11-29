import SweepPumping
import E1RFTape

namespace BB6.Agent18D122E1RF
open BB6Coverage BB6Coverage.Agent31Pump


/-- Exact residual 1RB0LF_1RC0RA_0RD0RF_0LD1RE_1RF---_1LA0LF.
    E1 is unassigned (outer none), not a fixed halt transition. -/
def table : PartialMachine := fun s =>
  (BB6.Agent18E1RFTape.table s.1 s.2).map fun a => some ⟨a.write,a.right,a.next⟩

theorem e1_unassigned : table (4,true) = none := rfl

def literal : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

theorem table_literal : table = literal := by
  funext s
  rcases s with ⟨⟨v,hv⟩,b⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> rfl

def ray (l : List Bool) : BB6.Agent18E1RFTape.Ray := fun n => l.getD n false

def liftZ (z : Z0) : BB6.Agent18E1RFTape.Tape := ⟨z.q,ray z.l,ray z.r⟩

theorem ray_cons (b : Bool) (l : List Bool) : ray (b::l) = BB6.Agent18E1RFTape.push b (ray l) := by
  funext n
  cases n <;> rfl

theorem ray_tail (l : List Bool) : ray l.tail = BB6.Agent18E1RFTape.tail (ray l) := by
  funext n
  exact Agent50Zipper.getD_tail l n

theorem ray_head (l : List Bool) : ray l 0 = l.headD false := by
  cases l <;> rfl

theorem lift_move (mv : Move) (z : Z0) :
    liftZ (move0 mv z) = BB6.Agent18E1RFTape.move ⟨mv.write,mv.right,mv.next⟩ (liftZ z) := by
  cases hr : mv.right <;>
    simp [liftZ,move0,BB6.Agent18E1RFTape.move,hr,ray_cons,ray_tail,ray_head]

theorem lift_step (z : Z0) :
    (step0 table z).map liftZ = BB6.Agent18E1RFTape.step (liftZ z) := by
  unfold step0 BB6.Agent18E1RFTape.step table
  change ((((BB6.Agent18E1RFTape.table z.q (z.l.headD false)).map (fun a => some ⟨a.write,a.right,a.next⟩)).bind id).map
      (fun mv => move0 mv z)).map liftZ =
    (BB6.Agent18E1RFTape.table z.q (ray z.l 0)).map (fun a => BB6.Agent18E1RFTape.move a (liftZ z))
  rw [ray_head]
  cases h : BB6.Agent18E1RFTape.table z.q (z.l.headD false) with
  | none => rfl
  | some a =>
    cases a
    simp [lift_move]

theorem lift_run (n : Nat) (z : Z0) :
    (run0 table n z).map liftZ = BB6.Agent18E1RFTape.run n (liftZ z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [run0,BB6.Agent18E1RFTape.run,← lift_step]
    cases h : step0 table z with
    | none => rfl
    | some zz => exact ih zz

theorem lift_blank : liftZ ⟨0,[],[]⟩ = BB6.Agent18E1RFTape.blank := rfl

/-- Universal nonhalting for every one of the 25 E1 completions, in the
    original BB6 raw-machine semantics. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨z,h⟩ := BB6.Agent18E1RFTape.live_every_length n
  have H : ((Agent50Zipper.zrun table n start).map project).map liftZ = some z := by
    rw [run_project,lift_run]
    exact h
  cases hz : Agent50Zipper.zrun table n start with
  | none => simp [hz] at H
  | some zz =>
    have H' := Agent50Zipper.zrun_sound table m hm n start zz hz
    rw [start_embed] at H'
    simp [H']

#print axioms e1_unassigned
#print axioms table_literal
#print axioms lift_run
#print axioms never
end BB6.Agent18D122E1RF
