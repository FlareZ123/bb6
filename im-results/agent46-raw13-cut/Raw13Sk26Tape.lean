import Raw13Coupled6Quotient
import SweepPumping

namespace BB6.Agent46Raw13Sk26
open BB6Coverage BB6Coverage.Agent31Pump
open BB6Coverage.Agent50Zipper
open BB6.Agent46Raw13Coupled6Quotient
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev Side := Nat → Bool
def zside : Side := fun _ => false
def push (b : Bool) (s : Side) : Side := fun
  | 0 => b
  | n+1 => s n
def pop (s : Side) : Side := fun n => s (n+1)
def word (bs : List Bool) (s : Side) : Side := bs.foldr push s
@[simp] theorem word_nil (s : Side) : word [] s = s := rfl
@[simp] theorem word_cons (b : Bool) (bs : List Bool) (s : Side) : word (b::bs) s = push b (word bs s) := rfl
@[simp] theorem word_append (as bs : List Bool) (s : Side) : word (as++bs) s = word as (word bs s) := by
  induction as <;> simp_all
@[simp] theorem push_zero : push false zside = zside := by funext n; cases n <;> rfl
@[simp] theorem push_head_tail (s : Side) : push (s 0) (pop s) = s := by funext n; cases n <;> rfl

structure IZ where
  q : Fin 6
  l : Side
  r : Side

def left (q : Fin 6) (l r : Side) : IZ := ⟨q,l,r⟩
def right (q : Fin 6) (l r : Side) : IZ := ⟨q,push (r 0) l,pop r⟩

def pSk : PartialMachine := fun s => if s = (5,true) then none else some (sk26 s)

def moveI (mv : Move) (c : IZ) : IZ :=
  if mv.right then ⟨mv.next,push (c.r 0) (push mv.write (pop c.l)),pop c.r⟩
  else ⟨mv.next,pop c.l,push mv.write c.r⟩
def stepI (c : IZ) : Option IZ := (sk26 (c.q,c.l 0)).map (fun mv => moveI mv c)
def runI : Nat → IZ → Option IZ
  | 0,c => some c
  | n+1,c => (stepI c).bind (runI n)

def proj (z : Z0) : IZ := ⟨z.q, fun n => z.l.getD n false, fun n => z.r.getD n false⟩
private theorem list_push (b : Bool) (l : List Bool) : (fun n => (b::l).getD n false) = push b (fun n => l.getD n false) := by
  funext n; cases n <;> rfl
private theorem list_pop (l : List Bool) : (fun n => l.tail.getD n false) = pop (fun n => l.getD n false) := by
  funext n; exact getD_tail l n
private theorem proj_move (mv : Move) (z : Z0) : proj (move0 mv z) = moveI mv (proj z) := by
  cases hr : mv.right <;> simp only [move0,moveI,proj,hr,Bool.false_eq_true,ite_false,ite_true,list_push,list_pop,headD_getD]
private theorem sk26_none (s : Slot) (h : s = (5,true)) : sk26 s = none := by subst s; rfl
private theorem pSk_row (s : Slot) : (pSk s).bind id = sk26 s := by
  by_cases h : s = (5,true)
  · simp [pSk,h,sk26_none]
  · simp [pSk,h]
private theorem proj_step (z : Z0) : (step0 pSk z).map proj = stepI (proj z) := by
  unfold step0 stepI
  rw [pSk_row,headD_getD]
  change (Option.map (fun mv => move0 mv z) (sk26 (z.q,z.l.getD 0 false))).map proj =
    (sk26 (z.q,z.l.getD 0 false)).map (fun mv => moveI mv (proj z))
  cases sk26 (z.q,z.l.getD 0 false) with
  | none => rfl
  | some mv => exact congrArg some (proj_move mv z)

theorem proj_run (n : Nat) (z : Z0) : (run0 pSk n z).map proj = runI n (proj z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [run0,runI,← proj_step]
    cases h : step0 pSk z with
    | none => rfl
    | some d => exact ih d

theorem runI_add (n k : Nat) (c : IZ) : runI (n+k) c = (runI n c).bind (runI k) := by
  induction n generalizing c with
  | zero => simp [runI]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [runI]
    cases stepI c with
    | none => rfl
    | some d => exact ih d

def Reach (a b : IZ) : Prop := ∃ n, runI n a = some b
def Progress (a b : IZ) : Prop := ∃ n, 0<n ∧ runI n a = some b

theorem Reach.refl (a : IZ) : Reach a a := ⟨0,rfl⟩
theorem Reach.trans {a b c : IZ} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨n,hn⟩ := h; obtain ⟨k,hk⟩ := g
  exact ⟨n+k,by rw [runI_add,hn]; exact hk⟩
theorem Progress.reach {a b : IZ} (h : Progress a b) : Reach a b := by
  obtain ⟨n,_,hn⟩ := h; exact ⟨n,hn⟩
theorem Progress.thenReach {a b c : IZ} (h : Progress a b) (g : Reach b c) : Progress a c := by
  obtain ⟨n,hp,hn⟩ := h; obtain ⟨k,hk⟩ := g
  exact ⟨n+k,by omega,by rw [runI_add,hn]; exact hk⟩
theorem Reach.thenProgress {a b c : IZ} (h : Reach a b) (g : Progress b c) : Progress a c := by
  obtain ⟨n,hn⟩ := h; obtain ⟨k,hp,hk⟩ := g
  exact ⟨n+k,by omega,by rw [runI_add,hn]; exact hk⟩

theorem pSk_compatible : compatible pSk sk26 := by
  intro s t h
  by_cases hs : s=(5,true) <;> simp_all [pSk]

theorem infinite_of_progress {P : IZ → Prop} {seed : IZ}
    (hseed : Reach (left 0 zside zside) seed) (hs : P seed)
    (hg : ∀ a, P a → ∃ b, P b ∧ Progress a b) : NeverHalts sk26 := by
  have arbitrary : ∀ n, ∃ t b, n ≤ t ∧ P b ∧ runI t (left 0 zside zside) = some b := by
    intro n; induction n with
    | zero => obtain ⟨t,ht⟩ := hseed; exact ⟨t,seed,by omega,hs,ht⟩
    | succ n ih =>
      obtain ⟨t,b,ht,hb,hr⟩ := ih
      obtain ⟨c,hc,k,hk,hstep⟩ := hg b hb
      exact ⟨t+k,c,by omega,hc,by rw [runI_add,hr]; exact hstep⟩
  intro n
  obtain ⟨t,b,ht,_,hr⟩ := arbitrary n
  have hz : (run0 pSk t ⟨0,[],[]⟩).map proj = some b := by
    rw [proj_run]; exact hr
  cases h0 : run0 pSk t ⟨0,[],[]⟩ with
  | none => simp [h0] at hz
  | some z0 =>
    have hs : (zrun pSk t start).map project = some z0 := (run_project pSk t start).trans h0
    cases h : zrun pSk t start with
    | none => simp [h] at hs
    | some z =>
      have H := zrun_sound pSk sk26 pSk_compatible t start z h
      rw [start_embed] at H
      rw [show t=n+(t-n) by omega,run_append] at H
      cases he : run sk26 n blank with
      | none => simp [he] at H
      | some c => rfl

#print axioms infinite_of_progress
end BB6.Agent46Raw13Sk26
