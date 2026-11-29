import D1DirectTraceCycle
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1WordSweep
open BB6.Agent6D1Direct BB6.Agent6D1PackedTable BB6.Agent3PackedCycle

/-- The scanned stack includes the head. The other stack excludes it. -/
def frame (right : Bool) (q : Fin 6) (s o : Nat) (h : Int) : H :=
  if right then ⟨⟨q, 2*o+s%2, s/2⟩, h⟩ else ⟨⟨q,s,o⟩,h⟩

def shift (right : Bool) (h : Int) (n : Nat) : Int := if right then h+n else h-n

def sweepStep (x : Nat) (right : Bool) (q : Fin 6) (b : Nat) : Option (Fin 6 × Nat) :=
  let v := digit x (2*q.val+b)
  if v < 24 ∧ (v%2=1) = right then some (⟨v/4%6,by omega⟩,v/2%2) else none

theorem step_frame (x : Nat) (right : Bool) (q q' : Fin 6) (b w s o : Nat) (h : Int)
    (hb : b < 2) (hs : sweepStep x right q b = some (q',w)) :
    stepD x (frame right q (2*s+b) o h) = some (frame right q' s (2*o+w) (shift right h 1)) := by
  simp only [sweepStep] at hs
  split at hs
  · rename_i hc
    simp only [Option.some.injEq,Prod.mk.injEq] at hs
    rcases hs with ⟨hq,hw⟩
    subst q'; subst w
    cases right
    · simp only [frame,shift,Bool.false_eq_true,ite_false,stepD]
      simp only [show (2*s+b)%2=b by omega]
      simp only [hc.1,ite_true]
      have hd : ¬ digit x (2*q.val+b)%2=1 := by simpa using hc.2
      simp only [hd,ite_false]
      congr 3 <;> omega
    · simp only [frame,shift,ite_true,stepD]
      simp only [show (2*s+b)%2=b by omega,show (2*s+b)/2=s by omega,show (2*o+b)%2=b by omega,show (2*o+b)/2=o by omega]
      simp only [hc.1,ite_true]
      have hd : digit x (2*q.val+b)%2=1 := by simpa using hc.2
      simp only [hd,ite_true]
      congr 3 <;> omega
  · contradiction

/-- The finite word is read least-significant bit first; the emitted word
    is packed in the reverse order, as on the destination stack. -/
def scan (x : Nat) (right : Bool) : Nat → Fin 6 → Nat → Option (Fin 6 × Nat)
  | 0,q,_ => some (q,0)
  | n+1,q,a => do
    let (t,w) ← sweepStep x right q (a%2)
    let (u,c) ← scan x right n t (a/2)
    return (u,2^n*w+c)

theorem shift_add (d : Bool) (h : Int) (m n : Nat) :
    shift d (shift d h m) n = shift d h (m+n) := by cases d <;> simp [shift] <;> omega

theorem scan_sound (x : Nat) (d : Bool) (n : Nat) (q t : Fin 6) (a b s o : Nat) (h : Int)
    (ha : a < 2^n) (hs : scan x d n q a = some (t,b)) :
    runD x n (frame d q (2^n*s+a) o h) = some (frame d t s (2^n*o+b) (shift d h n)) := by
  induction n generalizing q t a b o h with
  | zero =>
    have hz : a=0 := by simp at ha; omega
    subst a
    simp [scan] at hs
    rcases hs with ⟨rfl,rfl⟩
    simp [runD,shift]
  | succ n ih =>
    simp only [scan] at hs
    cases he : sweepStep x d q (a%2) with
    | none => simp [he] at hs
    | some p =>
      rcases p with ⟨u,w⟩
      cases hr : scan x d n u (a/2) with
      | none => simp [he,hr] at hs
      | some p =>
        rcases p with ⟨v,c⟩
        simp [he,hr] at hs
        rcases hs with ⟨rfl,rfl⟩
        have hinput : 2^(n+1)*s+a = 2*(2^n*s+a/2)+a%2 := by
          rw [Nat.pow_succ, Nat.mul_assoc,show 2*s=s*2 by omega,←Nat.mul_assoc, Nat.mul_comm (2^n*s) 2]
          omega
        rw [hinput,runD,step_frame x d q u (a%2) w (2^n*s+a/2) o h (by omega) he]
        simp only [Option.bind_some]
        have ha' : a/2 < 2^n := by rw [Nat.pow_succ] at ha; omega
        rw [ih u v (a/2) c (2*o+w) (shift d h 1) ha' hr]
        rw [shift_add,show 1+n=n+1 by omega]
        congr 2
        rw [Nat.pow_succ,Nat.mul_add]
        rw [← Nat.mul_assoc]
        omega

/-- Closed-form geometric sum, evaluated with one division. -/
def geom (m n : Nat) : Nat := (m^n-1)/(m-1)

theorem geom_spec (m n : Nat) (hm : 1 < m) :
    (m-1)*geom m n = m^n-1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    have hp : 0 < m^n := Nat.pow_pos (by omega)
    have hh : m^(n+1)-1 = (m-1)*(m*geom m n+1) := by
      rw [Nat.mul_add,Nat.mul_one,show (m-1)*(m*geom m n)=m*((m-1)*geom m n) by ac_rfl,ih,
        Nat.pow_succ,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm m (m^n)]
      have hm' : m ≤ m^n*m := by exact Nat.le_mul_of_pos_left _ hp
      omega
    have hq : geom m (n+1)=m*geom m n+1 := Nat.div_eq_of_eq_mul_right (by omega) hh
    rw [hq,←hh]

theorem geom_succ (m n : Nat) (hm : 1 < m) : geom m (n+1) = m*geom m n+1 := by
  apply Nat.mul_left_cancel (n:=m-1) (by omega)
  rw [geom_spec m (n+1) hm,Nat.mul_add,Nat.mul_one,
    show (m-1)*(m*geom m n)=m*((m-1)*geom m n) by ac_rfl,geom_spec m n hm,
    Nat.pow_succ,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm m (m^n)]
  have hp : 0 < m^n := Nat.pow_pos (by omega)
  have hm' : m ≤ m^n*m := by exact Nat.le_mul_of_pos_left _ hp
  omega

def rep (k a n s : Nat) : Nat := (2^k)^n*s+geom (2^k) n*a

theorem rep_zero (k a s : Nat) : rep k a 0 s = s := by simp [rep,geom]

theorem rep_succ (k a n s : Nat) (hk : 0 < k) : rep k a (n+1) s = 2^k*rep k a n s+a := by
  have hm : 1 < (2:Nat)^k := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide); omega
  simp only [rep,Nat.pow_succ,geom_succ _ _ hm,Nat.add_mul,Nat.mul_add,Nat.one_mul]
  ac_rfl

theorem rep_cons (k a n s : Nat) (hk : 0 < k) :
    rep k a n (2^k*s+a) = 2^k*rep k a n s+a := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih => rw [rep_succ _ _ _ _ hk,ih,rep_succ _ _ _ _ hk]

theorem repeat_sound (x : Nat) (d : Bool) (k n : Nat) (q : Fin 6) (a b s o : Nat) (h : Int)
    (hk : 0 < k) (ha : a < 2^k) (hs : scan x d k q a = some (q,b)) :
    runD x (k*n) (frame d q (rep k a n s) o h) = some (frame d q s (rep k b n o) (shift d h (k*n))) := by
  induction n generalizing o h with
  | zero => simp [runD,rep_zero,shift]
  | succ n ih =>
    rw [rep_succ _ _ _ _ hk,show k*(n+1)=k+k*n by rw [Nat.mul_succ,Nat.add_comm],BB6.Agent6D1DirectTraceCycle.run_add,
      scan_sound x d k q q a b (rep k a n s) o h ha hs]
    simp only [Option.bind_some]
    rw [ih,rep_cons _ _ _ _ hk,rep_succ _ _ _ _ hk,shift_add]

def scanned (d : Bool) (z : H) : Nat := if d then 2*z.p.r+z.p.l%2 else z.p.l
def other (d : Bool) (z : H) : Nat := if d then z.p.l/2 else z.p.r

theorem frame_halves (d : Bool) (z : H) : frame d z.p.q (scanned d z) (other d z) z.h = z := by
  rcases z with ⟨⟨q,l,r⟩,h⟩
  cases d <;> simp [frame,scanned,other] <;> omega

inductive Action where
  | raw (n : Nat)
  | block (d : Bool) (k a n : Nat)

def Action.cost : Action → Nat
  | .raw n => n
  | .block _ k _ n => k*n

def action (x : Nat) (z : H) : Action → Option H
  | .raw n => runD x n z
  | .block d k a n =>
    let s := scanned d z / (2^k)^n
    match scan x d k z.p.q a with
    | none => none
    | some (q,b) =>
      if 0 < k ∧ a < 2^k ∧ q=z.p.q ∧ scanned d z=rep k a n s then
        some (frame d q s (rep k b n (other d z)) (shift d z.h (k*n)))
      else none

theorem action_sound (x : Nat) (z t : H) (a : Action)
    (ha : action x z a = some t) : runD x a.cost z = some t := by
  cases a with
  | raw n => exact ha
  | block d k a n =>
    simp only [action] at ha
    cases he : scan x d k z.p.q a with
    | none => simp [he] at ha
    | some p =>
      rcases p with ⟨q,b⟩
      simp only [he] at ha
      split at ha
      · rename_i hc
        simp only [Option.some.injEq] at ha
        subst t
        have hq := hc.2.2.1
        subst q
        have hr := repeat_sound x d k n z.p.q a b (scanned d z / (2^k)^n) (other d z) z.h hc.1 hc.2.1 he
        rw [← hc.2.2.2,frame_halves] at hr
        exact hr
      · contradiction

def cost : List Action → Nat
  | [] => 0
  | a::as => a.cost+cost as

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

#print axioms scan_sound
#print axioms repeat_sound
#print axioms eval_sound
end BB6.Agent6D1WordSweep
