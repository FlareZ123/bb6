import TwoSidedAutomata
import Lean.Elab.Tactic.Omega
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent1MacroStack
open BB6.Agent4Automata (Stack)

inductive Instr where
  | popL (zero one : Nat)
  | popR (zero one : Nat)
  | pushL (bit : Bool) (next : Nat)
  | pushR (bit : Bool) (next : Nat)
  | reject

/-- Control refinement of one C-to-C return, with an arbitrary left sweep.
    Stack operations are head-near pop and push, with implicit zero padding. -/
def code : Nat → Instr
  | 0 => .popR 1 1
  | 1 => .popR 2 6
  | 2 => .pushR true 3
  | 3 => .pushR true 4
  | 4 => .popL 5 20
  | 5 => .pushL true 0
  | 6 => .popR 7 10
  | 7 => .popR 8 13
  | 8 => .popR 15 9
  | 10 => .pushR true 11
  | 11 => .pushR false 12
  | 12 => .pushL true 0
  | 13 => .pushR false 14
  | 14 => .pushL false 18
  | 15 => .pushL false 16
  | 16 => .pushL true 17
  | 17 => .pushL false 18
  | 18 => .pushL true 19
  | 19 => .pushL true 0
  | 20 => .pushR false 4
  | _ => .reject

structure Cert where
  left : Stack
  right : Stack
  states : Array (Array (List Nat × Nat))

def row (c : Cert) (pc l : Nat) : List Nat × Nat :=
  (c.states.getD pc #[]).getD l ([],0)

def maskOf : List Nat → Nat
  | [] => 0
  | r::rs => (2^r) ||| maskOf rs

theorem testBit_maskOf (rs : List Nat) (r : Nat) :
    (maskOf rs).testBit r = rs.contains r := by
  induction rs with
  | nil => simp [maskOf]
  | cons x xs ih =>
    simp [maskOf,Nat.testBit_or,Nat.testBit_two_pow,ih,eq_comm]

def stateOK (c : Cert) (pc l r : Nat) : Bool :=
  (row c pc l).2.testBit r

def stepOK (c : Cert) (pc l r : Nat) : Bool :=
  match code pc with
  | .popL a b =>
    (c.left.pop l).all (fun e => stateOK c (if e.1 then b else a) e.2 r)
  | .popR a b =>
    (c.right.pop r).all (fun e => stateOK c (if e.1 then b else a) l e.2)
  | .pushL bit next =>
    let j := c.left.push l bit
    decide (j < c.left.edges.size) && (c.left.pop j).contains (bit,l) &&
      stateOK c next j r
  | .pushR bit next =>
    let j := c.right.push r bit
    decide (j < c.right.edges.size) && (c.right.pop j).contains (bit,r) &&
      stateOK c next l j
  | .reject => false

def initOK (c : Cert) : Bool :=
  let j := c.left.push 0 true
  let k := c.left.push j true
  decide (0 < c.left.edges.size) && decide (0 < c.right.edges.size) &&
  (c.left.pop 0).contains (false,0) && (c.right.pop 0).contains (false,0) &&
  decide (j < c.left.edges.size) && (c.left.pop j).contains (true,0) &&
  decide (k < c.left.edges.size) && (c.left.pop k).contains (true,j) &&
  stateOK c 0 k 0

def checkEntry (c : Cert) (pc l : Nat) : Bool :=
  (maskOf (row c pc l).1 == (row c pc l).2) &&
  (row c pc l).1.all (fun r => stepOK c pc l r)

def checkChunk (c : Cert) (pc chunk : Nat) : Bool :=
  (List.range 16).all (fun j => checkEntry c pc (16*chunk+j))

def checkRow (c : Cert) (pc : Nat) : Bool :=
  (List.range ((c.left.edges.size+15)/16)).all (checkChunk c pc)

def check (c : Cert) : Bool :=
  initOK c && (List.range 21).all (checkRow c)

def Safe (c : Cert) (pc : Nat) (L R : List Bool) : Prop :=
  ∃ l r, c.left.Tape L l ∧ c.right.Tape R r ∧ stateOK c pc l r = true

theorem state_checked {c pc l r} (h : check c = true) (hp : pc < 21)
    (hl : l < c.left.edges.size) (hs : stateOK c pc l r = true) :
    stepOK c pc l r = true := by
  simp only [check,checkRow,checkChunk,Bool.and_eq_true,List.all_eq_true] at h
  have hb : l/16 < (c.left.edges.size+15)/16 := by omega
  have hj : l%16 < 16 := Nat.mod_lt _ (by decide)
  have H := h.2 pc (List.mem_range.mpr hp) (l/16) (List.mem_range.mpr hb)
    (l%16) (List.mem_range.mpr hj)
  rw [show 16*(l/16)+l%16 = l by omega] at H
  have ha := H
  simp only [checkEntry,Bool.and_eq_true,List.all_eq_true] at ha
  have eq : maskOf (row c pc l).1 = (row c pc l).2 := by
    simpa using ha.1
  have hm : (row c pc l).1.contains r = true := by
    rw [← testBit_maskOf,eq]
    exact hs
  exact ha.2 r (by simpa [List.contains_iff_mem] using hm)

theorem leftBlank {c} (h : check c = true) : (false,0) ∈ c.left.pop 0 := by
  simp only [check,initOK,Bool.and_eq_true,List.contains_iff_mem] at h
  exact h.1.1.1.1.1.1.1.2

theorem rightBlank {c} (h : check c = true) : (false,0) ∈ c.right.pop 0 := by
  simp only [check,initOK,Bool.and_eq_true,List.contains_iff_mem] at h
  exact h.1.1.1.1.1.1.2

theorem start {c} (h : check c = true) : Safe c 0 [true,true] [] := by
  simp only [check,initOK,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
  let j := c.left.push 0 true
  let k := c.left.push j true
  have hl : c.left.Tape [] 0 := ⟨h.1.1.1.1.1.1.1.1.1,rfl⟩
  have hr : c.right.Tape [] 0 := ⟨h.1.1.1.1.1.1.1.1.2,rfl⟩
  have hj : c.left.Tape [true] j := ⟨h.1.1.1.1.1.2,0,hl,h.1.1.1.1.2⟩
  have hk : c.left.Tape [true,true] k := ⟨h.1.1.1.2,j,hj,h.1.1.2⟩
  exact ⟨k,0,hk,hr,h.1.2⟩

theorem popL {c pc L R a b} (hc : check c = true) (hp : pc < 21)
    (hi : code pc = .popL a b) (h : Safe c pc L R) :
    Safe c (if L.headD false then b else a) L.tail R := by
  obtain ⟨l,r,hl,hr,hs⟩ := h
  have hh := state_checked hc hp (Stack.bound hl) hs
  simp only [stepOK,hi,List.all_eq_true] at hh
  obtain ⟨k,hk,he⟩ := Stack.pop_sound (leftBlank hc) hl
  exact ⟨k,r,hk,hr,hh (L.headD false,k) he⟩

theorem popR {c pc L R a b} (hc : check c = true) (hp : pc < 21)
    (hi : code pc = .popR a b) (h : Safe c pc L R) :
    Safe c (if R.headD false then b else a) L R.tail := by
  obtain ⟨l,r,hl,hr,hs⟩ := h
  have hh := state_checked hc hp (Stack.bound hl) hs
  simp only [stepOK,hi,List.all_eq_true] at hh
  obtain ⟨k,hk,he⟩ := Stack.pop_sound (rightBlank hc) hr
  exact ⟨l,k,hl,hk,hh (R.headD false,k) he⟩

theorem pushL {c pc L R bit next} (hc : check c = true) (hp : pc < 21)
    (hi : code pc = .pushL bit next) (h : Safe c pc L R) :
    Safe c next (bit::L) R := by
  obtain ⟨l,r,hl,hr,hs⟩ := h
  have hh := state_checked hc hp (Stack.bound hl) hs
  simp only [stepOK,hi,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hh
  exact ⟨_,r,⟨hh.1.1,l,hl,hh.1.2⟩,hr,hh.2⟩

theorem pushR {c pc L R bit next} (hc : check c = true) (hp : pc < 21)
    (hi : code pc = .pushR bit next) (h : Safe c pc L R) :
    Safe c next L (bit::R) := by
  obtain ⟨l,r,hl,hr,hs⟩ := h
  have hh := state_checked hc hp (Stack.bound hl) hs
  simp only [stepOK,hi,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hh
  exact ⟨l,_,hl,⟨hh.1.1,r,hr,hh.1.2⟩,hh.2⟩

theorem noReject {c L R} (hc : check c = true) (h : Safe c 9 L R) : False := by
  obtain ⟨l,r,hl,hr,hs⟩ := h
  have hh := state_checked hc (by decide : 9 < 21) (Stack.bound hl) hs
  simp [stepOK,code] at hh

#print axioms start
#print axioms popL
#print axioms pushR
#print axioms noReject
end BB6.Agent1MacroStack
