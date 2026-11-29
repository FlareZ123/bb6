import SweepPumping
set_option maxHeartbeats 0
namespace BB6.Agent14Holdout11
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,true,3⟩)
  | 2,true => some none
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨true,false,3⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

def bit (b : Bool) : Nat := if b then 1 else 0
def enc : List Bool → Nat
  | [] => 0
  | b::bs => bit b + 2*enc bs

theorem enc_head (xs : List Bool) : enc xs % 2 = bit (xs.headD false) := by
  cases xs with
  | nil => rfl
  | cons b bs => cases b <;> simp [enc,bit] <;> omega

theorem enc_tail (xs : List Bool) : enc xs / 2 = enc xs.tail := by
  cases xs with
  | nil => rfl
  | cons b bs => cases b <;> simp [enc,bit] <;> omega

theorem enc_split (xs : List Bool) : enc xs = bit (xs.headD false) + 2*enc xs.tail := by
  cases xs <;> rfl

structure N where
  q : Fin 6
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def num (z : Z0) : N := ⟨z.q,enc z.l.tail,bit (z.l.headD false)+2*enc z.r⟩
def nmove (mv : Move) (z : N) : N :=
  if mv.right then ⟨mv.next,bit mv.write+2*z.l,z.r/2⟩
  else ⟨mv.next,z.l/2,z.l%2+2*bit mv.write+4*(z.r/2)⟩
def nstep (z : N) : Option N :=
  ((table (z.q,z.r%2 == 1)).bind id).map (fun mv => nmove mv z)
def nrun : Nat → N → Option N
  | 0,z => some z
  | n+1,z => (nstep z).bind (nrun n)

theorem move_comm (mv : Move) (z : Z0) : num (move0 mv z) = nmove mv (num z) := by
  cases h : mv.right <;> simp only [move0,nmove,h,Bool.false_eq_true,ite_false,ite_true,num,enc,List.headD_cons,List.tail_cons]
  · rw [enc_head,enc_tail]
    congr 1
    cases hb : z.l.headD false <;> simp [bit,hb] <;> omega
  · congr 1
    rw [enc_split z.r]
    cases hb : z.l.headD false <;> simp [bit,hb] <;> omega

theorem step_comm (z : Z0) : (step0 table z).map num = nstep (num z) := by
  have h : ((num z).r % 2 == 1) = z.l.headD false := by
    change ((bit (z.l.headD false) + 2*enc z.r) % 2 == 1) = z.l.headD false
    generalize z.l.headD false = b
    cases b <;> simp [bit] <;> omega
  unfold step0 nstep
  rw [h]
  change (((table (z.q,z.l.headD false)).bind id).map (fun mv => move0 mv z)).map num =
    ((table (z.q,z.l.headD false)).bind id).map (fun mv => nmove mv (num z))
  cases hm : (table (z.q,z.l.headD false)).bind id with
  | none => rfl
  | some mv => exact congrArg some (move_comm mv z)

theorem run_comm (n : Nat) (z : Z0) : (run0 table n z).map num = nrun n (num z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [run0,nrun,← step_comm]
    cases h : step0 table z with
    | none => rfl
    | some t => exact ih t

set_option linter.unusedSimpArgs false

macro "stepcheck" : tactic => `(tactic| (simp [nstep, nmove, table, bit,
  show (0 : Fin 6).val = 0 by rfl, show (1 : Fin 6).val = 1 by rfl,
  show (2 : Fin 6).val = 2 by rfl, show (3 : Fin 6).val = 3 by rfl,
  show (4 : Fin 6).val = 4 by rfl, show (5 : Fin 6).val = 5 by rfl,
  Nat.add_mod, Nat.mul_mod] <;> omega))

theorem dOne (l r : Nat) : nstep ⟨3,l,2*r+1⟩ = some ⟨3,l/2,4*r+2+l%2⟩ := by stepcheck

theorem dE0_0 (a b : Nat) : nrun 6 ⟨3, 4*a+0, 4*b+0⟩ = some ⟨1, 1*a+0, 16*b+8⟩ := by
  have h0 : nstep ⟨3, 4*a+0, 4*b+0⟩ = some ⟨4, 8*a+0, 2*b+0⟩ := by stepcheck
  have h1 : nstep ⟨4, 8*a+0, 2*b+0⟩ = some ⟨5, 4*a+0, 4*b+2⟩ := by stepcheck
  have h2 : nstep ⟨5, 4*a+0, 4*b+2⟩ = some ⟨0, 2*a+0, 8*b+6⟩ := by stepcheck
  have h3 : nstep ⟨0, 2*a+0, 8*b+6⟩ = some ⟨1, 4*a+1, 4*b+3⟩ := by stepcheck
  have h4 : nstep ⟨1, 4*a+1, 4*b+3⟩ = some ⟨0, 2*a+0, 8*b+5⟩ := by stepcheck
  have h5 : nstep ⟨0, 2*a+0, 8*b+5⟩ = some ⟨1, 1*a+0, 16*b+8⟩ := by stepcheck
  simp only [nrun, h0, h1, h2, h3, h4, h5, Option.bind_some, Option.bind_none]

theorem dE0_1 (a b : Nat) : nrun 4 ⟨3, 4*a+1, 4*b+0⟩ = some ⟨1, 1*a+0, 16*b+12⟩ := by
  have h0 : nstep ⟨3, 4*a+1, 4*b+0⟩ = some ⟨4, 8*a+2, 2*b+0⟩ := by stepcheck
  have h1 : nstep ⟨4, 8*a+2, 2*b+0⟩ = some ⟨5, 4*a+1, 4*b+2⟩ := by stepcheck
  have h2 : nstep ⟨5, 4*a+1, 4*b+2⟩ = some ⟨0, 2*a+0, 8*b+7⟩ := by stepcheck
  have h3 : nstep ⟨0, 2*a+0, 8*b+7⟩ = some ⟨1, 1*a+0, 16*b+12⟩ := by stepcheck
  simp only [nrun, h0, h1, h2, h3, Option.bind_some, Option.bind_none]

theorem dE0_2 (a b : Nat) : nrun 6 ⟨3, 4*a+2, 4*b+0⟩ = some ⟨1, 1*a+0, 16*b+9⟩ := by
  have h0 : nstep ⟨3, 4*a+2, 4*b+0⟩ = some ⟨4, 8*a+4, 2*b+0⟩ := by stepcheck
  have h1 : nstep ⟨4, 8*a+4, 2*b+0⟩ = some ⟨5, 4*a+2, 4*b+2⟩ := by stepcheck
  have h2 : nstep ⟨5, 4*a+2, 4*b+2⟩ = some ⟨0, 2*a+1, 8*b+6⟩ := by stepcheck
  have h3 : nstep ⟨0, 2*a+1, 8*b+6⟩ = some ⟨1, 4*a+3, 4*b+3⟩ := by stepcheck
  have h4 : nstep ⟨1, 4*a+3, 4*b+3⟩ = some ⟨0, 2*a+1, 8*b+5⟩ := by stepcheck
  have h5 : nstep ⟨0, 2*a+1, 8*b+5⟩ = some ⟨1, 1*a+0, 16*b+9⟩ := by stepcheck
  simp only [nrun, h0, h1, h2, h3, h4, h5, Option.bind_some, Option.bind_none]

theorem dE0_3 (a b : Nat) : nrun 4 ⟨3, 4*a+3, 4*b+0⟩ = some ⟨1, 1*a+0, 16*b+13⟩ := by
  have h0 : nstep ⟨3, 4*a+3, 4*b+0⟩ = some ⟨4, 8*a+6, 2*b+0⟩ := by stepcheck
  have h1 : nstep ⟨4, 8*a+6, 2*b+0⟩ = some ⟨5, 4*a+3, 4*b+2⟩ := by stepcheck
  have h2 : nstep ⟨5, 4*a+3, 4*b+2⟩ = some ⟨0, 2*a+1, 8*b+7⟩ := by stepcheck
  have h3 : nstep ⟨0, 2*a+1, 8*b+7⟩ = some ⟨1, 1*a+0, 16*b+13⟩ := by stepcheck
  simp only [nrun, h0, h1, h2, h3, Option.bind_some, Option.bind_none]

theorem dSingle (a b : Nat) : nrun 6 ⟨3, 1*a+0, 8*b+2⟩ = some ⟨1, 1*a+0, 8*b+0⟩ := by
  have h0 : nstep ⟨3, 1*a+0, 8*b+2⟩ = some ⟨4, 2*a+0, 4*b+1⟩ := by stepcheck
  have h1 : nstep ⟨4, 2*a+0, 4*b+1⟩ = some ⟨5, 4*a+0, 2*b+0⟩ := by stepcheck
  have h2 : nstep ⟨5, 4*a+0, 2*b+0⟩ = some ⟨0, 2*a+0, 4*b+2⟩ := by stepcheck
  have h3 : nstep ⟨0, 2*a+0, 4*b+2⟩ = some ⟨1, 4*a+1, 2*b+1⟩ := by stepcheck
  have h4 : nstep ⟨1, 4*a+1, 2*b+1⟩ = some ⟨0, 2*a+0, 4*b+1⟩ := by stepcheck
  have h5 : nstep ⟨0, 2*a+0, 4*b+1⟩ = some ⟨1, 1*a+0, 8*b+0⟩ := by stepcheck
  simp only [nrun, h0, h1, h2, h3, h4, h5, Option.bind_some, Option.bind_none]

theorem dTriple (a b : Nat) : nrun 7 ⟨3, 1*a+0, 16*b+14⟩ = some ⟨3, 8*a+3, 2*b+0⟩ := by
  have h0 : nstep ⟨3, 1*a+0, 16*b+14⟩ = some ⟨4, 2*a+0, 8*b+7⟩ := by stepcheck
  have h1 : nstep ⟨4, 2*a+0, 8*b+7⟩ = some ⟨5, 4*a+0, 4*b+3⟩ := by stepcheck
  have h2 : nstep ⟨5, 4*a+0, 4*b+3⟩ = some ⟨1, 8*a+1, 2*b+1⟩ := by stepcheck
  have h3 : nstep ⟨1, 8*a+1, 2*b+1⟩ = some ⟨0, 4*a+0, 4*b+1⟩ := by stepcheck
  have h4 : nstep ⟨0, 4*a+0, 4*b+1⟩ = some ⟨1, 2*a+0, 8*b+0⟩ := by stepcheck
  have h5 : nstep ⟨1, 2*a+0, 8*b+0⟩ = some ⟨2, 4*a+1, 4*b+0⟩ := by stepcheck
  have h6 : nstep ⟨2, 4*a+1, 4*b+0⟩ = some ⟨3, 8*a+3, 2*b+0⟩ := by stepcheck
  simp only [nrun, h0, h1, h2, h3, h4, h5, h6, Option.bind_some, Option.bind_none]

theorem dHazard (a b : Nat) : nrun 5 ⟨3, 1*a+0, 32*b+22⟩ = none := by
  have h0 : nstep ⟨3, 1*a+0, 32*b+22⟩ = some ⟨4, 2*a+0, 16*b+11⟩ := by stepcheck
  have h1 : nstep ⟨4, 2*a+0, 16*b+11⟩ = some ⟨5, 4*a+0, 8*b+5⟩ := by stepcheck
  have h2 : nstep ⟨5, 4*a+0, 8*b+5⟩ = some ⟨1, 8*a+1, 4*b+2⟩ := by stepcheck
  have h3 : nstep ⟨1, 8*a+1, 4*b+2⟩ = some ⟨2, 16*a+3, 2*b+1⟩ := by stepcheck
  have h4 : nstep ⟨2, 16*a+3, 2*b+1⟩ = none := by stepcheck
  simp only [nrun, h0, h1, h2, h3, h4, Option.bind_some, Option.bind_none]

theorem dGap (a b : Nat) : nrun 5 ⟨3, 1*a+0, 32*b+6⟩ = some ⟨3, 32*a+7, 1*b+0⟩ := by
  have h0 : nstep ⟨3, 1*a+0, 32*b+6⟩ = some ⟨4, 2*a+0, 16*b+3⟩ := by stepcheck
  have h1 : nstep ⟨4, 2*a+0, 16*b+3⟩ = some ⟨5, 4*a+0, 8*b+1⟩ := by stepcheck
  have h2 : nstep ⟨5, 4*a+0, 8*b+1⟩ = some ⟨1, 8*a+1, 4*b+0⟩ := by stepcheck
  have h3 : nstep ⟨1, 8*a+1, 4*b+0⟩ = some ⟨2, 16*a+3, 2*b+0⟩ := by stepcheck
  have h4 : nstep ⟨2, 16*a+3, 2*b+0⟩ = some ⟨3, 32*a+7, 1*b+0⟩ := by stepcheck
  simp only [nrun, h0, h1, h2, h3, h4, Option.bind_some, Option.bind_none]

theorem bZero (a b : Nat) : nrun 2 ⟨1, 1*a+0, 4*b+0⟩ = some ⟨3, 4*a+3, 1*b+0⟩ := by
  have h0 : nstep ⟨1, 1*a+0, 4*b+0⟩ = some ⟨2, 2*a+1, 2*b+0⟩ := by stepcheck
  have h1 : nstep ⟨2, 2*a+1, 2*b+0⟩ = some ⟨3, 4*a+3, 1*b+0⟩ := by stepcheck
  simp only [nrun, h0, h1, Option.bind_some, Option.bind_none]

theorem bEven (a b : Nat) : nrun 4 ⟨1, 2*a+0, 4*b+1⟩ = some ⟨3, 8*a+7, 1*b+0⟩ := by
  have h0 : nstep ⟨1, 2*a+0, 4*b+1⟩ = some ⟨0, 1*a+0, 8*b+0⟩ := by stepcheck
  have h1 : nstep ⟨0, 1*a+0, 8*b+0⟩ = some ⟨1, 2*a+1, 4*b+0⟩ := by stepcheck
  have h2 : nstep ⟨1, 2*a+1, 4*b+0⟩ = some ⟨2, 4*a+3, 2*b+0⟩ := by stepcheck
  have h3 : nstep ⟨2, 4*a+3, 2*b+0⟩ = some ⟨3, 8*a+7, 1*b+0⟩ := by stepcheck
  simp only [nrun, h0, h1, h2, h3, Option.bind_some, Option.bind_none]

theorem bOdd1 (a b : Nat) : nrun 2 ⟨1, 4*a+1, 4*b+1⟩ = some ⟨1, 1*a+0, 16*b+0⟩ := by
  have h0 : nstep ⟨1, 4*a+1, 4*b+1⟩ = some ⟨0, 2*a+0, 8*b+1⟩ := by stepcheck
  have h1 : nstep ⟨0, 2*a+0, 8*b+1⟩ = some ⟨1, 1*a+0, 16*b+0⟩ := by stepcheck
  simp only [nrun, h0, h1, Option.bind_some, Option.bind_none]

theorem bOdd3 (a b : Nat) : nrun 2 ⟨1, 4*a+3, 4*b+1⟩ = some ⟨1, 1*a+0, 16*b+1⟩ := by
  have h0 : nstep ⟨1, 4*a+3, 4*b+1⟩ = some ⟨0, 2*a+1, 8*b+1⟩ := by stepcheck
  have h1 : nstep ⟨0, 2*a+1, 8*b+1⟩ = some ⟨1, 1*a+0, 16*b+1⟩ := by stepcheck
  simp only [nrun, h0, h1, Option.bind_some, Option.bind_none]

/-- D is unrestricted; at B the cell immediately to its right is zero. -/
def valid (z : N) : Prop := z.q = 3 ∨ (z.q = 1 ∧ z.r % 4 < 2)

def macroNext (z : N) : Nat × Option N :=
  if z.q = 3 then
    if z.r % 2 = 1 then (1, some ⟨3,z.l/2,4*(z.r/2)+2+z.l%2⟩)
    else if z.r % 4 = 0 then
      (if z.l%2=1 then 4 else 6,
       some ⟨1,z.l/4,16*(z.r/4)+(if z.l%2=1 then 12 else 8)+z.l/2%2⟩)
    else if z.r%8=2 then (6,some ⟨1,z.l,8*(z.r/8)⟩)
    else if z.r%16=14 then (7,some ⟨3,8*z.l+3,2*(z.r/16)⟩)
    else if z.r%32=22 then (5,none)
    else (5,some ⟨3,32*z.l+7,z.r/32⟩)
  else if z.r%2=0 then (2,some ⟨3,4*z.l+3,z.r/4⟩)
  else if z.l%2=0 then (4,some ⟨3,8*(z.l/2)+7,z.r/4⟩)
  else (2,some ⟨1,z.l/4,16*(z.r/4)+z.l/2%2⟩)

theorem nrun_add (n k : Nat) (z : N) :
    nrun (n+k) z = (nrun n z).bind (nrun k) := by
  induction n generalizing z with
  | zero => simp [nrun]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [nrun]
    cases h : nstep z with
    | none => rfl
    | some u => exact ih u

theorem dOne_run (l r : Nat) : nrun 1 ⟨3,l,2*r+1⟩ = some ⟨3,l/2,4*r+2+l%2⟩ := by
  simp only [nrun,dOne,Option.bind_some]

/-- Complete one-macro contract. Every successful result is valid and every
    failed result has exactly the D/1101 guard. -/
def Contract (z : N) : Prop :=
  0 < (macroNext z).1 ∧
  nrun (macroNext z).1 z = (macroNext z).2 ∧
  (∀ u, (macroNext z).2 = some u → valid u) ∧
  ((macroNext z).2 = none ↔ z.q = 3 ∧ z.r%32 = 22)

-- Fixed small residue expansions, proven by Presburger arithmetic.
macro "finishMacro" : tactic => `(tactic| (simp [Contract,macroNext,valid,
  Nat.add_mod,Nat.mul_mod, Nat.one_mul,Nat.add_zero] <;> omega))

-- Direct proof of the D1 branch avoids unnecessary case splitting on its tail.
theorem contractD1 (l b : Nat) : Contract ⟨3,l,2*b+1⟩ := by
  have hd : (2*b+1)/2=b := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,hd,dOne_run]
  omega

theorem contractDE0_0 (a b : Nat) : Contract ⟨3,4*a,4*b⟩ := by
  have hh : nrun 6 ⟨3,4*a,4*b⟩ = some ⟨1,a,16*b+8⟩ := by simpa using dE0_0 a b
  have ha : 4*a/4=a := by omega
  have hb : 4*b/4=b := by omega
  have hc : 4*a/2=2*a := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,ha,hb,hc,hh] <;> omega

theorem contractDE0_1 (a b : Nat) : Contract ⟨3,4*a+1,4*b⟩ := by
  have hh : nrun 4 ⟨3,4*a+1,4*b⟩ = some ⟨1,a,16*b+12⟩ := by simpa using dE0_1 a b
  have ha : (4*a+1)/4=a := by omega
  have hb : 4*b/4=b := by omega
  have hc : (4*a+1)/2=2*a := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,ha,hb,hc,hh] <;> omega

theorem contractDE0_2 (a b : Nat) : Contract ⟨3,4*a+2,4*b⟩ := by
  have hh : nrun 6 ⟨3,4*a+2,4*b⟩ = some ⟨1,a,16*b+9⟩ := by simpa using dE0_2 a b
  have ha : (4*a+2)/4=a := by omega
  have hb : 4*b/4=b := by omega
  have hc : (4*a+2)/2=2*a+1 := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,ha,hb,hc,hh] <;> omega

theorem contractDE0_3 (a b : Nat) : Contract ⟨3,4*a+3,4*b⟩ := by
  have hh : nrun 4 ⟨3,4*a+3,4*b⟩ = some ⟨1,a,16*b+13⟩ := by simpa using dE0_3 a b
  have ha : (4*a+3)/4=a := by omega
  have hb : 4*b/4=b := by omega
  have hc : (4*a+3)/2=2*a+1 := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,ha,hb,hc,hh] <;> omega

theorem contractDSingle (a b : Nat) : Contract ⟨3,a,8*b+2⟩ := by
  have hh : nrun 6 ⟨3,a,8*b+2⟩ = some ⟨1,a,8*b⟩ := by simpa using dSingle a b
  have hb : (8*b+2)/8=b := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,hb,hh] <;> omega

theorem contractDTriple (a b : Nat) : Contract ⟨3,a,16*b+14⟩ := by
  have hh : nrun 7 ⟨3,a,16*b+14⟩ = some ⟨3,8*a+3,2*b⟩ := by simpa using dTriple a b
  have hb : (16*b+14)/16=b := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,hb,hh] <;> omega

theorem contractDHazard (a b : Nat) : Contract ⟨3,a,32*b+22⟩ := by
  have hh : nrun 5 ⟨3,a,32*b+22⟩ = none := by simpa using dHazard a b
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,hh]

theorem contractDGap (a b : Nat) : Contract ⟨3,a,32*b+6⟩ := by
  have hh : nrun 5 ⟨3,a,32*b+6⟩ = some ⟨3,32*a+7,b⟩ := by simpa using dGap a b
  have hb : (32*b+6)/32=b := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,hb,hh]

theorem contractBZero (a b : Nat) : Contract ⟨1,a,4*b⟩ := by
  have hh : nrun 2 ⟨1,a,4*b⟩ = some ⟨3,4*a+3,b⟩ := by simpa using bZero a b
  have hb : 4*b/4=b := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,hb,hh]

theorem contractBEven (a b : Nat) : Contract ⟨1,2*a,4*b+1⟩ := by
  have hh : nrun 4 ⟨1,2*a,4*b+1⟩ = some ⟨3,8*a+7,b⟩ := by simpa using bEven a b
  have ha : 2*a/2=a := by omega
  have hb : (4*b+1)/4=b := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,ha,hb,hh]

theorem contractBOdd1 (a b : Nat) : Contract ⟨1,4*a+1,4*b+1⟩ := by
  have hh : nrun 2 ⟨1,4*a+1,4*b+1⟩ = some ⟨1,a,16*b⟩ := by simpa using bOdd1 a b
  have ha : (4*a+1)/4=a := by omega
  have hb : (4*b+1)/4=b := by omega
  have hc : (4*a+1)/2=2*a := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,ha,hb,hc,hh]

theorem contractBOdd3 (a b : Nat) : Contract ⟨1,4*a+3,4*b+1⟩ := by
  have hh : nrun 2 ⟨1,4*a+3,4*b+1⟩ = some ⟨1,a,16*b+1⟩ := by simpa using bOdd3 a b
  have ha : (4*a+3)/4=a := by omega
  have hb : (4*b+1)/4=b := by omega
  have hc : (4*a+3)/2=2*a+1 := by omega
  simp [Contract,macroNext,valid,Nat.add_mod,Nat.mul_mod,ha,hb,hc,hh]

theorem macro_contract (z : N) (hz : valid z) : Contract z := by
  rcases z with ⟨q,l,r⟩
  rcases hz with hd | ⟨hb,hsmall⟩
  · change q=3 at hd
    subst q
    by_cases h1 : r%2=1
    · rw [show r=2*(r/2)+1 by omega]
      exact contractD1 l (r/2)
    by_cases h0 : r%4=0
    · have hr : r=4*(r/4) := by omega
      have hl : l%4=0 ∨ l%4=1 ∨ l%4=2 ∨ l%4=3 := by omega
      rcases hl with h | h | h | h
      · rw [show l=4*(l/4) by omega,hr]
        apply contractDE0_0
      · rw [show l=4*(l/4)+1 by omega,hr]
        apply contractDE0_1
      · rw [show l=4*(l/4)+2 by omega,hr]
        apply contractDE0_2
      · rw [show l=4*(l/4)+3 by omega,hr]
        apply contractDE0_3
    by_cases hs : r%8=2
    · rw [show r=8*(r/8)+2 by omega]
      apply contractDSingle
    by_cases ht : r%16=14
    · rw [show r=16*(r/16)+14 by omega]
      apply contractDTriple
    by_cases hh : r%32=22
    · rw [show r=32*(r/32)+22 by omega]
      apply contractDHazard
    · rw [show r=32*(r/32)+6 by omega]
      apply contractDGap
  · change q=1 at hb
    change r%4<2 at hsmall
    subst q
    by_cases hr : r%2=0
    · rw [show r=4*(r/4) by omega]
      apply contractBZero
    have hr' : r=4*(r/4)+1 := by omega
    by_cases hl : l%2=0
    · rw [show l=2*(l/2) by omega,hr']
      apply contractBEven
    by_cases hl' : l%4=1
    · rw [show l=4*(l/4)+1 by omega,hr']
      apply contractBOdd1
    · rw [show l=4*(l/4)+3 by omega,hr']
      apply contractBOdd3

def seed : N := ⟨3,7,0⟩
def blankN : N := ⟨0,0,0⟩
theorem seed_run : nrun 3 blankN = some seed := by decide

def orbit : Nat → Option N
  | 0 => some seed
  | n+1 => (orbit n).bind (fun z => (macroNext z).2)

def tick : Option N → Nat
  | none => 1
  | some z => (macroNext z).1

def elapsed : Nat → Nat
  | 0 => 3
  | n+1 => elapsed n + tick (orbit n)

theorem orbit_valid (n : Nat) (z : N) (h : orbit n = some z) : valid z := by
  induction n generalizing z with
  | zero =>
    simp only [orbit,Option.some.injEq] at h
    subst z
    simp [valid,seed]
  | succ n ih =>
    unfold orbit at h
    cases ho : orbit n with
    | none => simp [ho] at h
    | some u =>
      have hc := macro_contract u (ih u ho)
      exact hc.2.2.1 z (by simpa [ho] using h)

theorem orbit_run (n : Nat) : nrun (elapsed n) blankN = orbit n := by
  induction n with
  | zero => exact seed_run
  | succ n ih =>
    simp only [elapsed,nrun_add,ih,orbit]
    cases ho : orbit n with
    | none => rfl
    | some u => exact (macro_contract u (orbit_valid n u ho)).2.1

theorem elapsed_ge (n : Nat) : n ≤ elapsed n := by
  induction n with
  | zero => simp [elapsed]
  | succ n ih =>
    have hp : 0 < tick (orbit n) := by
      cases ho : orbit n with
      | none => decide
      | some u => exact (macro_contract u (orbit_valid n u ho)).1
    simp only [elapsed]
    omega


theorem blank_live_iff : (∀ n, nrun n blankN ≠ none) ↔ (∀ n, orbit n ≠ none) := by
  constructor
  · intro h n
    rw [← orbit_run]
    exact h (elapsed n)
  · intro h n hn
    have hh : nrun (elapsed n) blankN = none := by
      rw [show elapsed n = n+(elapsed n-n) by have := elapsed_ge n; omega,nrun_add,hn]
      rfl
    exact h n ((orbit_run n).symm.trans hh)

theorem zipper_blank_live_iff : (∀ n, run0 table n ⟨0,[],[]⟩ ≠ none) ↔
    (∀ n, orbit n ≠ none) := by
  rw [← blank_live_iff]
  constructor <;> intro h n hn
  · have he := run_comm n ⟨0,[],[]⟩
    change (run0 table n ⟨0,[],[]⟩).map num = nrun n blankN at he
    rw [hn] at he
    cases hr : run0 table n ⟨0,[],[]⟩ with
    | none => exact h n hr
    | some z => simp [hr] at he
  · have he := run_comm n ⟨0,[],[]⟩
    change (run0 table n ⟨0,[],[]⟩).map num = nrun n blankN at he
    rw [hn] at he
    exact h n he.symm

def hazard (z : N) : Prop := z.q = 3 ∧ z.r%32 = 22

theorem orbit_next_none (n : Nat) (z : N) (h : orbit n = some z) :
    orbit (n+1) = none ↔ hazard z := by
  have hc := (macro_contract z (orbit_valid n z h)).2.2.2
  simpa [orbit,h,hazard] using hc

theorem orbit_none_iff : (∃ n, orbit n = none) ↔
    ∃ n z, orbit n = some z ∧ hazard z := by
  constructor
  · rintro ⟨n,hn⟩
    induction n with
    | zero => simp [orbit] at hn
    | succ n ih =>
      cases ho : orbit n with
      | none => exact ih ho
      | some z => exact ⟨n,z,ho,(orbit_next_none n z ho).mp hn⟩
  · rintro ⟨n,z,hn,hz⟩
    exact ⟨n+1,(orbit_next_none n z hn).mpr hz⟩

#print axioms run_comm
#print axioms macro_contract
#print axioms orbit_run
#print axioms zipper_blank_live_iff
#print axioms orbit_none_iff

end BB6.Agent14Holdout11
