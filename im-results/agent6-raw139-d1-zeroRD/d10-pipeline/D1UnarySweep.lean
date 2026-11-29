import D1DirectTraceCycle
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1UnarySweep
open BB6Coverage BB6.Agent6D1Direct BB6.Agent6D1PackedTable BB6.Agent3PackedCycle

/-- Prefix n low-order one bits to a packed tape half. -/
def pref1 (n u : Nat) : Nat := 2^n*u+(2^n-1)

theorem pref1_zero (u : Nat) : pref1 0 u = u := by simp [pref1]

theorem pref1_succ (n u : Nat) : pref1 (n+1) u = 2*pref1 n u+1 := by
  have hp : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  simp only [pref1,Nat.pow_succ,Nat.mul_add]
  rw [show 2^n * 2 * u = 2*(2^n*u) by ac_rfl]
  omega

theorem pref1_cons (n u : Nat) : pref1 n (2*u+1) = 2*pref1 n u+1 := by
  induction n with
  | zero => simp [pref1_zero]
  | succ n ih => simp only [pref1_succ,ih]

theorem left_one (x : Nat) (q : Fin 6) (u r : Nat) (h : Int)
    (hv : digit x (2*q.val+1) = 4*q.val+2) :
    stepD x ⟨⟨q,2*u+1,r⟩,h⟩ = some ⟨⟨q,u,2*r+1⟩,h-1⟩ := by
  have hq := q.isLt
  unfold stepD
  simp only
  simp only [show (2*u+1)%2=1 by omega,hv]
  have ht : 4*q.val+2 < 24 := by omega
  have hd : ¬ (4*q.val+2)%2=1 := by omega
  simp only [ht,ite_true,hd,ite_false]
  have he : (⟨(4*q.val+2)/4%6,by omega⟩ : Fin 6) = q := Fin.ext (by change (4*q.val+2)/4%6 = q.val; omega)
  rw [he]
  congr 3 <;> omega

theorem right_one (x : Nat) (q : Fin 6) (u v : Nat) (h : Int)
    (hv : digit x (2*q.val+1) = 4*q.val+3) :
    stepD x ⟨⟨q,2*u+1,2*v+1⟩,h⟩ = some ⟨⟨q,2*(2*u+1)+1,v⟩,h+1⟩ := by
  have hq := q.isLt
  unfold stepD
  simp only
  simp only [show (2*u+1)%2=1 by omega,hv]
  have ht : 4*q.val+3 < 24 := by omega
  have hd : (4*q.val+3)%2=1 := by omega
  simp only [ht,ite_true,hd]
  have he : (⟨(4*q.val+3)/4%6,by omega⟩ : Fin 6) = q := Fin.ext (by change (4*q.val+3)/4%6 = q.val; omega)
  rw [he]
  congr 3 <;> omega

theorem left_run (x : Nat) (q : Fin 6) (hv : digit x (2*q.val+1) = 4*q.val+2)
    (n u r : Nat) (h : Int) :
    runD x n ⟨⟨q,pref1 n u,r⟩,h⟩ = some ⟨⟨q,u,pref1 n r⟩,h-(n:Int)⟩ := by
  induction n generalizing u r h with
  | zero => simp [runD,pref1_zero]
  | succ n ih =>
    simp only [runD,pref1_succ]
    rw [left_one x q (pref1 n u) r h hv]
    simp only [Option.bind_some]
    rw [ih, pref1_cons]
    congr 2 <;> omega

theorem right_run (x : Nat) (q : Fin 6) (hv : digit x (2*q.val+1) = 4*q.val+3)
    (n u v : Nat) (h : Int) :
    runD x n ⟨⟨q,2*u+1,pref1 n v⟩,h⟩ = some ⟨⟨q,2*pref1 n u+1,v⟩,h+(n:Int)⟩ := by
  induction n generalizing u v h with
  | zero => simp [runD,pref1_zero]
  | succ n ih =>
    simp only [runD,pref1_succ]
    rw [right_one x q u (pref1 n v) h hv]
    simp only [Option.bind_some]
    rw [ih, pref1_cons]
    congr 2 <;> omega

inductive Action where
  | steps (n : Nat)
  | left (n : Nat)
  | right (n : Nat)

def Action.cost : Action → Nat
  | .steps n | .left n | .right n => n

def action (x : Nat) (z : H) : Action → Option H
  | .steps n => runD x n z
  | .left n =>
      let u := z.p.l / 2^n
      if digit x (2*z.p.q.val+1) = 4*z.p.q.val+2 ∧ z.p.l = pref1 n u then
        some ⟨⟨z.p.q,u,pref1 n z.p.r⟩,z.h-(n:Int)⟩
      else none
  | .right n =>
      let u := z.p.l / 2
      let v := z.p.r / 2^n
      if digit x (2*z.p.q.val+1) = 4*z.p.q.val+3 ∧ z.p.l = 2*u+1 ∧ z.p.r = pref1 n v then
        some ⟨⟨z.p.q,2*pref1 n u+1,v⟩,z.h+(n:Int)⟩
      else none

theorem action_sound (x : Nat) (z t : H) (a : Action)
    (ha : action x z a = some t) : runD x a.cost z = some t := by
  cases a with
  | steps n => exact ha
  | left n =>
    rcases z with ⟨⟨q,l,r⟩,h⟩
    simp only [action] at ha
    split at ha
    · rename_i hc
      simp only [Option.some.injEq] at ha
      subst t
      change runD x n ⟨⟨q,l,r⟩,h⟩ = some ⟨⟨q,l/2^n,pref1 n r⟩,h-(n:Int)⟩
      have hr := left_run x q hc.1 n (l/2^n) r h
      rw [← hc.2] at hr
      exact hr
    · contradiction
  | right n =>
    rcases z with ⟨⟨q,l,r⟩,h⟩
    simp only [action] at ha
    split at ha
    · rename_i hc
      simp only [Option.some.injEq] at ha
      subst t
      change runD x n ⟨⟨q,l,r⟩,h⟩ = some ⟨⟨q,2*pref1 n (l/2)+1,r/2^n⟩,h+(n:Int)⟩
      have hr := right_run x q hc.1 n (l/2) (r/2^n) h
      rw [← hc.2.1, ← hc.2.2] at hr
      exact hr
    · contradiction

def cost : List Action → Nat
  | [] => 0
  | a::as => a.cost + cost as

def eval (x : Nat) : List Action → H → Option H
  | [],z => some z
  | a::as,z => (action x z a).bind (eval x as)

theorem eval_sound (x : Nat) (as : List Action) (z t : H)
    (h : eval x as z = some t) : runD x (cost as) z = some t := by
  induction as generalizing z with
  | nil => exact h
  | cons a as ih =>
    simp only [eval] at h
    cases e : action x z a with
    | none => simp [e] at h
    | some u =>
      simp only [e,Option.bind_some] at h
      exact BB6.Agent6D1DirectTraceCycle.join (action_sound x z u a e) (ih u h)

#print axioms eval_sound
#print axioms left_run
#print axioms right_run
end BB6.Agent6D1UnarySweep
