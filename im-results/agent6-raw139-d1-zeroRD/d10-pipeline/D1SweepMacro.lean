import D1DirectTraceCycle
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1SweepMacro
open BB6Coverage BB6.Agent6D1Direct BB6.Agent6D1PackedTable BB6.Agent3PackedCycle

/-- Prefix n copies of a bit to a little-endian packed half. -/
def pref (b n u : Nat) : Nat := 2^n*u+b*(2^n-1)

theorem pref_zero (b u : Nat) : pref b 0 u = u := by simp [pref]

theorem pref_succ (b n u : Nat) (hb : b < 2) : pref b (n+1) u = 2*pref b n u+b := by
  have hp : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  have h : b=0 ∨ b=1 := by omega
  rcases h with rfl|rfl <;> simp only [pref,Nat.pow_succ,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
  all_goals rw [show 2^n*2*u=2*(2^n*u) by ac_rfl]
  all_goals omega

theorem pref_cons (b n u : Nat) (hb : b < 2) : pref b n (2*u+b) = 2*pref b n u+b := by
  induction n with
  | zero => simp only [pref_zero]
  | succ n ih => rw [pref_succ b n (2*u+b) hb,ih,pref_succ b n u hb]

theorem step_left (x : Nat) (q t : Fin 6) (b w u r : Nat) (h : Int)
    (hb : b < 2) (hw : w < 2) (hv : digit x (2*q.val+b) = 4*t.val+2*w) :
    stepD x ⟨⟨q,2*u+b,r⟩,h⟩ = some ⟨⟨t,u,2*r+w⟩,h-1⟩ := by
  have ht := t.isLt
  unfold stepD
  simp only
  simp only [show (2*u+b)%2=b by omega,hv]
  have hlt : 4*t.val+2*w < 24 := by omega
  have hd : ¬ (4*t.val+2*w)%2=1 := by omega
  simp only [hlt,ite_true,hd,ite_false]
  have he : (⟨(4*t.val+2*w)/4%6,by omega⟩ : Fin 6) = t := Fin.ext (by change (4*t.val+2*w)/4%6=t.val; omega)
  rw [he]
  congr 3 <;> omega

theorem step_right (x : Nat) (q t : Fin 6) (b w u v : Nat) (h : Int)
    (hb : b < 2) (hw : w < 2) (hv : digit x (2*q.val+b) = 4*t.val+2*w+1) :
    stepD x ⟨⟨q,2*u+b,2*v+b⟩,h⟩ = some ⟨⟨t,2*(2*u+w)+b,v⟩,h+1⟩ := by
  have ht := t.isLt
  unfold stepD
  simp only
  simp only [show (2*u+b)%2=b by omega,hv]
  have hlt : 4*t.val+2*w+1 < 24 := by omega
  have hd : (4*t.val+2*w+1)%2=1 := by omega
  simp only [hlt,ite_true,hd]
  have he : (⟨(4*t.val+2*w+1)/4%6,by omega⟩ : Fin 6) = t := Fin.ext (by change (4*t.val+2*w+1)/4%6=t.val; omega)
  rw [he]
  congr 3 <;> omega

theorem left_run (x : Nat) (q : Fin 6) (b w : Nat) (hb : b < 2) (hw : w < 2)
    (hv : digit x (2*q.val+b)=4*q.val+2*w)
    (n u r : Nat) (h : Int) :
    runD x n ⟨⟨q,pref b n u,r⟩,h⟩ = some ⟨⟨q,u,pref w n r⟩,h-(n:Int)⟩ := by
  induction n generalizing r h with
  | zero => simp [runD,pref_zero]
  | succ n ih =>
    simp only [runD,pref_succ b n u hb]
    rw [step_left x q q b w (pref b n u) r h hb hw hv]
    simp only [Option.bind_some]
    rw [ih,pref_cons w n r hw,pref_succ w n r hw]
    congr 2 <;> omega

theorem right_run (x : Nat) (q : Fin 6) (b w : Nat) (hb : b < 2) (hw : w < 2)
    (hv : digit x (2*q.val+b)=4*q.val+2*w+1)
    (n u v : Nat) (h : Int) :
    runD x n ⟨⟨q,2*u+b,pref b n v⟩,h⟩ = some ⟨⟨q,2*pref w n u+b,v⟩,h+(n:Int)⟩ := by
  induction n generalizing u h with
  | zero => simp [runD,pref_zero]
  | succ n ih =>
    simp only [runD,pref_succ b n v hb]
    rw [step_right x q q b w u (pref b n v) h hb hw hv]
    simp only [Option.bind_some]
    rw [ih,pref_cons w n u hw,pref_succ w n u hw]
    congr 2 <;> omega

theorem left_pair (x : Nat) (q t : Fin 6) (b w : Nat) (hb : b < 2) (hw : w < 2)
    (hq : digit x (2*q.val+b)=4*t.val+2*w) (ht : digit x (2*t.val+b)=4*q.val+2*w)
    (n u r : Nat) (h : Int) :
    runD x (2*n) ⟨⟨q,pref b (2*n) u,r⟩,h⟩ = some ⟨⟨q,u,pref w (2*n) r⟩,h-(2*n:Int)⟩ := by
  induction n generalizing r h with
  | zero => simp [runD,pref_zero]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,pref_succ b (2*n+1) u hb,pref_succ b (2*n) u hb]
    simp only [runD]
    rw [step_left x q t b w (2*pref b (2*n) u+b) r h hb hw hq]
    simp only [Option.bind_some]
    rw [step_left x t q b w (pref b (2*n) u) (2*r+w) (h-1) hb hw ht]
    simp only [Option.bind_some]
    rw [ih,pref_cons w (2*n) (2*r+w) hw,pref_cons w (2*n) r hw,
      pref_succ w (2*n+1) r hw,pref_succ w (2*n) r hw]
    congr 2 <;> omega

theorem right_pair (x : Nat) (q t : Fin 6) (b w : Nat) (hb : b < 2) (hw : w < 2)
    (hq : digit x (2*q.val+b)=4*t.val+2*w+1) (ht : digit x (2*t.val+b)=4*q.val+2*w+1)
    (n u v : Nat) (h : Int) :
    runD x (2*n) ⟨⟨q,2*u+b,pref b (2*n) v⟩,h⟩ = some ⟨⟨q,2*pref w (2*n) u+b,v⟩,h+(2*n:Int)⟩ := by
  induction n generalizing u h with
  | zero => simp [runD,pref_zero]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,pref_succ b (2*n+1) v hb,pref_succ b (2*n) v hb]
    simp only [runD]
    rw [step_right x q t b w u (2*pref b (2*n) v+b) h hb hw hq]
    simp only [Option.bind_some]
    rw [step_right x t q b w (2*u+w) (pref b (2*n) v) (h+1) hb hw ht]
    simp only [Option.bind_some]
    rw [ih,pref_cons w (2*n) (2*u+w) hw,pref_cons w (2*n) u hw,
      pref_succ w (2*n+1) u hw,pref_succ w (2*n) u hw]
    congr 2 <;> omega

inductive Action where
  | raw (n : Nat)
  | left (n b w : Nat)
  | right (n b w : Nat)
  | left2 (n b w : Nat) (t : Fin 6)
  | right2 (n b w : Nat) (t : Fin 6)

def Action.cost : Action → Nat
  | .raw n | .left n _ _ | .right n _ _ => n
  | .left2 n _ _ _ | .right2 n _ _ _ => 2*n

def action (x : Nat) (z : H) : Action → Option H
  | .raw n => runD x n z
  | .left n b w =>
    let u := z.p.l / 2^n
    if b < 2 ∧ w < 2 ∧ digit x (2*z.p.q.val+b)=4*z.p.q.val+2*w ∧ z.p.l = pref b n u then
      some ⟨⟨z.p.q,u,pref w n z.p.r⟩,z.h-(n:Int)⟩
    else none
  | .right n b w =>
    let u := z.p.l / 2
    let v := z.p.r / 2^n
    if b < 2 ∧ w < 2 ∧ digit x (2*z.p.q.val+b)=4*z.p.q.val+2*w+1 ∧ z.p.l = 2*u+b ∧ z.p.r = pref b n v then
      some ⟨⟨z.p.q,2*pref w n u+b,v⟩,z.h+(n:Int)⟩
    else none
  | .left2 n b w t =>
    let u := z.p.l / 2^(2*n)
    if b < 2 ∧ w < 2 ∧ digit x (2*z.p.q.val+b)=4*t.val+2*w ∧ digit x (2*t.val+b)=4*z.p.q.val+2*w ∧ z.p.l = pref b (2*n) u then
      some ⟨⟨z.p.q,u,pref w (2*n) z.p.r⟩,z.h-(2*n:Int)⟩
    else none
  | .right2 n b w t =>
    let u := z.p.l / 2
    let v := z.p.r / 2^(2*n)
    if b < 2 ∧ w < 2 ∧ digit x (2*z.p.q.val+b)=4*t.val+2*w+1 ∧ digit x (2*t.val+b)=4*z.p.q.val+2*w+1 ∧ z.p.l = 2*u+b ∧ z.p.r = pref b (2*n) v then
      some ⟨⟨z.p.q,2*pref w (2*n) u+b,v⟩,z.h+(2*n:Int)⟩
    else none

theorem action_sound (x : Nat) (z t : H) (a : Action)
    (ha : action x z a = some t) : runD x a.cost z = some t := by
  cases a with
  | raw n => exact ha
  | left n b w =>
    rcases z with ⟨⟨q,l,r⟩,h⟩
    simp only [action] at ha
    split at ha
    · rename_i hc
      simp only [Option.some.injEq] at ha
      subst t
      change runD x n ⟨⟨q,l,r⟩,h⟩ = some ⟨⟨q,l/2^n,pref w n r⟩,h-(n:Int)⟩
      have hr := left_run x q b w hc.1 hc.2.1 hc.2.2.1 n (l/2^n) r h
      rw [← hc.2.2.2] at hr
      exact hr
    · contradiction
  | right n b w =>
    rcases z with ⟨⟨q,l,r⟩,h⟩
    simp only [action] at ha
    split at ha
    · rename_i hc
      simp only [Option.some.injEq] at ha
      subst t
      change runD x n ⟨⟨q,l,r⟩,h⟩ = some ⟨⟨q,2*pref w n (l/2)+b,r/2^n⟩,h+(n:Int)⟩
      have hr := right_run x q b w hc.1 hc.2.1 hc.2.2.1 n (l/2) (r/2^n) h
      rw [← hc.2.2.2.1, ← hc.2.2.2.2] at hr
      exact hr
    · contradiction
  | left2 n b w q' =>
    rcases z with ⟨⟨q,l,r⟩,h⟩
    simp only [action] at ha
    split at ha
    · rename_i hc
      simp only [Option.some.injEq] at ha
      subst t
      change runD x (2*n) ⟨⟨q,l,r⟩,h⟩ = some ⟨⟨q,l/2^(2*n),pref w (2*n) r⟩,h-(2*n:Int)⟩
      have hr := left_pair x q q' b w hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 n (l/2^(2*n)) r h
      rw [← hc.2.2.2.2] at hr
      exact hr
    · contradiction
  | right2 n b w q' =>
    rcases z with ⟨⟨q,l,r⟩,h⟩
    simp only [action] at ha
    split at ha
    · rename_i hc
      simp only [Option.some.injEq] at ha
      subst t
      change runD x (2*n) ⟨⟨q,l,r⟩,h⟩ = some ⟨⟨q,2*pref w (2*n) (l/2)+b,r/2^(2*n)⟩,h+(2*n:Int)⟩
      have hr := right_pair x q q' b w hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 n (l/2) (r/2^(2*n)) h
      rw [← hc.2.2.2.2.1, ← hc.2.2.2.2.2] at hr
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
#print axioms left_pair
#print axioms right_pair
end BB6.Agent6D1SweepMacro
