import ClockCore
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321Clock

structure Env where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

structure Lin where
  k : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, Repr

def Lin.eval (e : Lin) (v : Env) := e.k+e.a*v.a+e.b*v.b+e.c*v.c+e.d*v.d
def lc (n : Nat) : Lin := ⟨n,0,0,0,0⟩
def Lin.add (u v : Lin) : Lin := ⟨u.k+v.k,u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def Lin.scale (u : Lin) (n : Nat) : Lin := ⟨n*u.k,n*u.a,n*u.b,n*u.c,n*u.d⟩
def Lin.dec (u : Lin) : Lin := {u with k:=u.k-1}
def Lin.div (u : Lin) (n : Nat) : Lin := ⟨u.k/n,u.a/n,u.b/n,u.c/n,u.d/n⟩

@[simp] theorem eval_const (n : Nat) (v : Env) : (lc n).eval v = n := by simp [lc,Lin.eval]
@[simp] theorem eval_add (u w : Lin) (v : Env) : (u.add w).eval v=u.eval v+w.eval v := by
  simp only [Lin.add,Lin.eval,Nat.add_mul]; omega
@[simp] theorem eval_scale (u : Lin) (n : Nat) (v : Env) : (u.scale n).eval v=n*u.eval v := by
  simp only [Lin.scale,Lin.eval,Nat.mul_add,Nat.mul_assoc]
@[simp] theorem eval_dec (u : Lin) (v : Env) (h : 0<u.k) : u.dec.eval v+1=u.eval v := by
  simp only [Lin.dec,Lin.eval]; omega

structure Seg where
  b : Tape
  e : Lin
deriving DecidableEq, Repr

abbrev Side := List Seg
def one (b : Tape) : Seg := ⟨b,lc 1⟩
@[simp] theorem one_b (b : Tape) : (one b).b=b := rfl
@[simp] theorem one_e (b : Tape) : (one b).e=lc 1 := rfl
def singles (b : Tape) : Side := b.map (fun x => one [x])

def denSide (v : Env) : Side → Tape
  | [] => []
  | s::r => rep s.b (s.e.eval v) ++ denSide v r

@[simp] theorem denSide_nil (v : Env) : denSide v []=[] := rfl
@[simp] theorem denSide_cons (v : Env) (s : Seg) (r : Side) :
    denSide v (s::r)=rep s.b (s.e.eval v)++denSide v r := rfl
@[simp] theorem denSide_one (v : Env) (b : Tape) (r : Side) :
    denSide v (one b::r)=b++denSide v r := by simp [one]
@[simp] theorem denSide_append (v : Env) (l r : Side) :
    denSide v (l++r)=denSide v l++denSide v r := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih,List.append_assoc]
@[simp] theorem denSide_singles (v : Env) (b : Tape) :
    denSide v (singles b)=b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    change denSide v (one [x]::singles b)=x::b
    simp [ih]

structure SCfg where
  q : Nat
  dr : Bool
  L : Side
  R : Side
deriving DecidableEq, Repr

def SCfg.den (c : SCfg) (v : Env) : Cfg := ⟨c.q,c.dr,denSide v c.L,denSide v c.R⟩

def takeSingles : Nat → Side → Option (Tape × Side)
  | 0,A => some ([],A)
  | n+1,⟨[x],e⟩::A =>
    if e=lc 1 then (takeSingles n A).map (fun (b,r) => (x::b,r)) else none
  | _+1,_ => none

theorem takeSingles_sound {n A b R} (h : takeSingles n A=some (b,R)) (v : Env) :
    denSide v A=b++denSide v R := by
  induction n generalizing A b R with
  | zero => simp [takeSingles] at h; rcases h with ⟨rfl,rfl⟩; simp
  | succ n ih =>
    cases A with
    | nil => simp [takeSingles] at h
    | cons s A =>
      rcases s with ⟨w,e⟩
      cases w with
      | nil => simp [takeSingles] at h
      | cons x w =>
        cases w with
        | cons y w => simp [takeSingles] at h
        | nil =>
          simp only [takeSingles] at h
          split at h
          · rename_i he
            subst e
            cases ht : takeSingles n A with
            | none => simp [ht] at h
            | some p =>
              rcases p with ⟨b',R'⟩
              simp [ht] at h
              rcases h with ⟨rfl,rfl⟩
              simp [ih ht]
          · simp at h

inductive RW
  | splitF
  | merge
  | unpack
  | pack (k : Nat)
  | zdrop
  | group (k : Nat)
  | rot (j : Nat)
  | rotB (j : Nat)
  | zins (b : Tape)
deriving DecidableEq, Repr

def rwLocal : RW → Side → Option Side
  | .splitF,s::r => if 0<s.e.k then some (one s.b::⟨s.b,s.e.dec⟩::r) else none
  | .merge,s::t::r => if s.b=t.b then some (⟨s.b,s.e.add t.e⟩::r) else none
  | .unpack,s::r => if s.e=lc 1 then some (singles s.b++r) else none
  | .pack k,A => (takeSingles k A).map (fun (b,r) => one b::r)
  | .zdrop,s::r => if s.e=lc 0 then some r else none
  | .group k,s::r =>
    let e := s.e.div k
    if e.scale k=s.e then some (⟨rep s.b k,e⟩::r) else none
  | .rot j,s::t::r =>
    if t.b=s.b.take j ∧ t.e=lc 1 then some (t::⟨s.b.drop j++s.b.take j,s.e⟩::r) else none
  | .rotB j,s::t::r =>
    if s.e=lc 1 ∧ s.b.length=j ∧ t.b.drop (t.b.length-j)=s.b then
      some (⟨s.b++t.b.take (t.b.length-j),t.e⟩::s::r) else none
  | .zins b,A => some (⟨b,lc 0⟩::A)
  | _,_ => none

theorem rwLocal_sound {op A B} (h : rwLocal op A=some B) (v : Env) :
    denSide v A=denSide v B := by
  cases op with
  | splitF =>
    cases A with
    | nil => simp [rwLocal] at h
    | cons s r =>
      simp only [rwLocal] at h
      split at h
      · rename_i hp
        simp at h; subst B
        have he := eval_dec s.e v hp
        simp only [denSide_cons]
        rw [←he,rep_succ,List.append_assoc]
        simp
      · simp at h
  | merge =>
    cases A with
    | nil => simp [rwLocal] at h
    | cons s A =>
      cases A with
      | nil => simp [rwLocal] at h
      | cons t r =>
        simp only [rwLocal] at h
        split at h
        · rename_i he
          simp at h; subst B
          simp [he,rep_add,List.append_assoc]
        · simp at h
  | unpack =>
    cases A with
    | nil => simp [rwLocal] at h
    | cons s r =>
      simp only [rwLocal] at h
      split at h
      · rename_i he
        simp at h; subst B; simp [he]
      · simp at h
  | pack k =>
    simp only [rwLocal] at h
    cases ht : takeSingles k A with
    | none => simp [ht] at h
    | some p =>
      rcases p with ⟨b,r⟩
      simp [ht] at h; subst B
      simpa using takeSingles_sound ht v
  | zdrop =>
    cases A with
    | nil => simp [rwLocal] at h
    | cons s r =>
      simp only [rwLocal] at h
      split at h
      · rename_i he
        simp at h; subst B; simp [he]
      · simp at h
  | group k =>
    cases A with
    | nil => simp [rwLocal] at h
    | cons s r =>
      simp only [rwLocal] at h
      split at h
      · rename_i he
        simp at h; subst B
        have hv := congrArg (fun x : Lin => x.eval v) he
        simp only [eval_scale] at hv
        simp only [denSide_cons,rep_mul]
        rw [hv]
      · simp at h
  | rot j =>
    cases A with
    | nil => simp [rwLocal] at h
    | cons s A =>
      cases A with
      | nil => simp [rwLocal] at h
      | cons t r =>
        simp only [rwLocal] at h
        split at h
        · rename_i he
          simp at h; subst B
          simp only [denSide_cons,he.1,he.2,eval_const,rep_one]
          have hr := rep_rot (s.b.take j) (s.b.drop j) (s.e.eval v)
          rw [List.take_append_drop] at hr
          rw [←List.append_assoc,hr,List.append_assoc]
        · simp at h
  | rotB j =>
    cases A with
    | nil => simp [rwLocal] at h
    | cons s A =>
      cases A with
      | nil => simp [rwLocal] at h
      | cons t r =>
        simp only [rwLocal] at h
        split at h
        · rename_i he
          simp at h; subst B
          simp only [denSide_cons,he.1,eval_const,rep_one]
          have hr := rep_rot s.b (t.b.take (t.b.length-j)) (t.e.eval v)
          have ht : t.b.take (t.b.length-j)++s.b=t.b := by rw [←he.2.2,List.take_append_drop]
          rw [ht] at hr
          rw [←List.append_assoc,←hr,List.append_assoc]
        · simp at h
  | zins b => simp [rwLocal] at h; subst B; simp

def rwAt (op : RW) : Nat → Side → Option Side
  | 0,A => rwLocal op A
  | n+1,s::r => (rwAt op n r).map (s::·)
  | _+1,[] => none

theorem rwAt_sound {op n A B} (h : rwAt op n A=some B) (v : Env) :
    denSide v A=denSide v B := by
  induction n generalizing A B with
  | zero => exact rwLocal_sound h v
  | succ n ih =>
    cases A with
    | nil => simp [rwAt] at h
    | cons s r =>
      cases hr : rwAt op n r with
      | none => simp [rwAt,hr] at h
      | some r' =>
        simp [rwAt,hr] at h; subst B
        simp [ih hr]

def pop : Side → Option (Bool × Side)
  | [] => some (false,[])
  | ⟨[x],e⟩::r => if e=lc 1 then some (x,r) else none
  | _ => none

theorem pop_sound {A x r} (h : pop A=some (x,r)) (v : Env) :
    takeCell true (denSide v A)=some (x,denSide v r) := by
  cases A with
  | nil => simp [pop] at h; rcases h with ⟨rfl,rfl⟩; rfl
  | cons s A =>
    rcases s with ⟨w,e⟩
    cases w with
    | nil => simp [pop] at h
    | cons y w =>
      cases w with
      | cons z w => simp [pop] at h
      | nil =>
        simp only [pop] at h
        split at h
        · rename_i he
          simp at h; rcases h with ⟨rfl,rfl⟩
          simp [he,takeCell]
        · simp at h

def symPut (p : Nat) (dr w : Bool) (L R : Side) : SCfg :=
  if dr then ⟨p,true,one [w]::L,R⟩ else ⟨p,false,L,one [w]::R⟩

theorem symPut_den (p : Nat) (dr w : Bool) (L R : Side) (v : Env) :
    (symPut p dr w L R).den v=put p dr w (denSide v L) (denSide v R) := by
  cases dr <;> simp [symPut,SCfg.den,put]

def symStep (c : SCfg) : Option SCfg :=
  if c.dr then do
    let (x,R) ← pop c.R
    let (p,dr,w) ← delta c.q x
    return symPut p dr w c.L R
  else do
    let (x,L) ← pop c.L
    let (p,dr,w) ← delta c.q x
    return symPut p dr w L c.R

theorem symStep_sound {c d} (h : symStep c=some d) (v : Env) :
    step true (c.den v)=some (d.den v) := by
  rcases c with ⟨q,dr,L,R⟩
  cases dr
  · cases hp : pop L with
    | none => simp [symStep,hp] at h
    | some t =>
      rcases t with ⟨x,L'⟩
      cases hd : delta q x with
      | none => simp [symStep,hp,hd] at h
      | some t =>
        rcases t with ⟨p,dr,w⟩
        simp [symStep,hp,hd] at h; subst d
        rw [symPut_den]
        simp [SCfg.den,step,pop_sound hp v,hd]
  · cases hp : pop R with
    | none => simp [symStep,hp] at h
    | some t =>
      rcases t with ⟨x,R'⟩
      cases hd : delta q x with
      | none => simp [symStep,hp,hd] at h
      | some t =>
        rcases t with ⟨p,dr,w⟩
        simp [symStep,hp,hd] at h; subst d
        rw [symPut_den]
        simp [SCfg.den,step,pop_sound hp v,hd]

#print axioms rwLocal_sound
#print axioms symStep_sound
end BB6.Agent2F321Clock
