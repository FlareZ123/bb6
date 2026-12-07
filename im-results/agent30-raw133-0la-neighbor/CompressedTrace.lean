import ZipAuditCore
import Lean.Elab.Tactic.Omega

namespace BB6Coverage.Agent10CompressedTrace
open BB6Coverage Agent50Zipper Agent31Pump
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ext (z : Z) (L R : List Bool) : Z := ⟨z.q,z.h,z.l++L,z.r++R⟩

def wstep (p : PartialMachine) (z : Z) : Option Z :=
  match z.l with
  | [] => none
  | b::l =>
    match (p (z.q,b)).bind id with
    | none => none
    | some mv =>
      if mv.right then
        match z.r with
        | [] => none
        | a::r => some ⟨mv.next,z.h+1,a::mv.write::l,r⟩
      else some ⟨mv.next,z.h-1,l,mv.write::z.r⟩

def wrun (p : PartialMachine) : Nat → Z → Option Z
  | 0,z => some z
  | n+1,z => (wstep p z).bind (wrun p n)

theorem wstep_sound (p : PartialMachine) {a b : Z}
    (h : wstep p a = some b) (L R : List Bool) :
    step p (ext a L R) = some (ext b L R) := by
  rcases a with ⟨q,h,l,r⟩
  cases l with
  | nil => simp [wstep] at h
  | cons v l =>
    cases hm : (p (q,v)).bind id with
    | none => simp [wstep,hm] at h
    | some mv =>
      cases hd : mv.right
      · simp [wstep,hm,hd] at h
        subst b
        simp [step,ext,move,hm,hd]
      · cases r with
        | nil => simp [wstep,hm,hd] at h
        | cons a r =>
          simp [wstep,hm,hd] at h
          subst b
          simp [step,ext,move,hm,hd]

theorem wrun_sound (p : PartialMachine) (n : Nat) {a b : Z}
    (h : wrun p n a = some b) (L R : List Bool) :
    zrun p n (ext a L R) = some (ext b L R) := by
  induction n generalizing a with
  | zero =>
    simp only [wrun,Option.some.injEq] at h
    subst a; rfl
  | succ n ih =>
    simp only [wrun] at h
    cases hs : wstep p a with
    | none => simp [hs] at h
    | some c =>
      rw [hs] at h
      simp only [zrun,wstep_sound p hs L R,Option.bind_some]
      exact ih h

theorem wrun_any (p : PartialMachine) (n : Nat) (q : Fin 6)
    (li ri lf rf : List Bool) (d : Int)
    (hw : wrun p n ⟨q,0,li,ri⟩ = some ⟨q,d,lf,rf⟩)
    (h : Int) (L R : List Bool) :
    zrun p n ⟨q,h,li++L,ri++R⟩ = some ⟨q,h+d,lf++L,rf++R⟩ := by
  have hh := wrun_sound p n hw L R
  have hh' := zrun_shift p h n (ext ⟨q,0,li,ri⟩ L R)
  rw [hh] at hh'
  simpa only [ext,shift,Int.zero_add,Int.add_comm d h,Option.map_some] using hh'

theorem sweepR (p : PartialMachine) (q : Fin 6) (lp rp I O : List Bool)
    (k : Nat) (d : Int)
    (one : ∀ h L R, zrun p k ⟨q,h,lp++L,rp++I++R⟩ =
      some ⟨q,h+d,lp++O++L,rp++R⟩)
    (n : Nat) (h : Int) (L R : List Bool) :
    zrun p (k*n) ⟨q,h,lp++L,rp++rep I n++R⟩ =
      some ⟨q,h+d*(n:Int),lp++rep O n++L,rp++R⟩ := by
  induction n generalizing h L with
  | zero => simp [rep,zrun]
  | succ n ih =>
    have h1 := one h L (rep I n++R)
    have h2 := ih (h+d) (O++L)
    have h1' : zrun p k ⟨q,h,lp++L,rp++rep I (n+1)++R⟩ =
        some ⟨q,h+d,lp++(O++L),rp++rep I n++R⟩ := by
      simpa only [rep,List.append_assoc] using h1
    have H := join h1' h2
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    have hd : h+d+d*(n:Int) = h+d*((n+1:Nat):Int) := by
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
      omega
    simpa only [rep,List.append_assoc,← List.append_assoc (rep O n) O L,
      rep_snoc O n,hd] using H

theorem sweepL (p : PartialMachine) (q : Fin 6) (lp rp I O : List Bool)
    (k : Nat) (d : Int)
    (one : ∀ h L R, zrun p k ⟨q,h,lp++I++L,rp++R⟩ =
      some ⟨q,h+d,lp++L,rp++O++R⟩)
    (n : Nat) (h : Int) (L R : List Bool) :
    zrun p (k*n) ⟨q,h,lp++rep I n++L,rp++R⟩ =
      some ⟨q,h+d*(n:Int),lp++L,rp++rep O n++R⟩ := by
  induction n generalizing h R with
  | zero => simp [rep,zrun]
  | succ n ih =>
    have h1 := one h (rep I n++L) R
    have h2 := ih (h+d) (O++R)
    have h1' : zrun p k ⟨q,h,lp++rep I (n+1)++L,rp++R⟩ =
        some ⟨q,h+d,lp++rep I n++L,rp++(O++R)⟩ := by
      simpa only [rep,List.append_assoc] using h1
    have H := join h1' h2
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    have hd : h+d+d*(n:Int) = h+d*((n+1:Nat):Int) := by
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
      omega
    simpa only [rep,List.append_assoc,← List.append_assoc (rep O n) O R,
      rep_snoc O n,hd] using H

def strip : List Bool → List Bool → Option (List Bool)
  | [],xs => some xs
  | _::_,[] => none
  | b::bs,c::cs => if b==c then strip bs cs else none

theorem strip_sound {pre xs tail : List Bool} (h : strip pre xs = some tail) :
    xs = pre++tail := by
  induction pre generalizing xs with
  | nil => simp [strip] at h; simp [h]
  | cons b bs ih =>
    cases xs with
    | nil => simp [strip] at h
    | cons c cs =>
      by_cases he : b=c
      · subst c
        simp [strip] at h
        rw [ih h]; rfl
      · simp [strip,he] at h

structure Sweep where
  right : Bool
  k : Nat
  n : Nat
  q : Fin 6
  d : Int
  lp : List Bool
  rp : List Bool
  input : List Bool
  output : List Bool
  deriving Repr

def Sweep.cost (s : Sweep) : Nat := s.k*s.n

def Sweep.valid (p : PartialMachine) (s : Sweep) : Bool :=
  if s.right then
    decide (wrun p s.k ⟨s.q,0,s.lp,s.rp++s.input⟩ =
      some ⟨s.q,s.d,s.lp++s.output,s.rp⟩)
  else
    decide (wrun p s.k ⟨s.q,0,s.lp++s.input,s.rp⟩ =
      some ⟨s.q,s.d,s.lp,s.rp++s.output⟩)

def Sweep.exec (p : PartialMachine) (s : Sweep) (z : Z) : Option Z := do
  if z.q != s.q || !s.valid p then none else
    if s.right then
      let L ← strip s.lp z.l
      let R ← strip (s.rp++rep s.input s.n) z.r
      some ⟨s.q,z.h+s.d*(s.n:Int),s.lp++rep s.output s.n++L,s.rp++R⟩
    else
      let L ← strip (s.lp++rep s.input s.n) z.l
      let R ← strip s.rp z.r
      some ⟨s.q,z.h+s.d*(s.n:Int),s.lp++L,s.rp++rep s.output s.n++R⟩

theorem Sweep.exec_sound (p : PartialMachine) (s : Sweep) (z z' : Z)
    (h : s.exec p z = some z') : zrun p s.cost z = some z' := by
  unfold Sweep.exec at h
  split at h
  · contradiction
  · rename_i hn
    have hq : z.q = s.q := by
      by_cases he : z.q = s.q
      · exact he
      · simp [he] at hn
    have hv : s.valid p = true := by
      simpa [hq] using hn
    split at h
    · rename_i hr
      have hw : wrun p s.k ⟨s.q,0,s.lp,s.rp++s.input⟩ =
          some ⟨s.q,s.d,s.lp++s.output,s.rp⟩ := by
        simpa [Sweep.valid,hr] using hv
      cases hl : strip s.lp z.l with
      | none => simp [hl] at h
      | some L =>
        cases hh : strip (s.rp++rep s.input s.n) z.r with
        | none => simp [hl,hh] at h
        | some R =>
          simp [hl,hh] at h
          subst z'
          have he : z = ⟨s.q,z.h,s.lp++L,s.rp++rep s.input s.n++R⟩ := by
            rcases z with ⟨q,h,l,r⟩
            simp only at *
            subst q
            rw [strip_sound hl,strip_sound hh]
          rw [he]
          simpa only [Sweep.cost,List.append_assoc] using sweepR p s.q s.lp s.rp s.input s.output s.k s.d
            (fun h L R => by
              simpa [List.append_assoc] using wrun_any p s.k s.q s.lp (s.rp++s.input)
                (s.lp++s.output) s.rp s.d hw h L R)
            s.n z.h L R
    · rename_i hr
      have hw : wrun p s.k ⟨s.q,0,s.lp++s.input,s.rp⟩ =
          some ⟨s.q,s.d,s.lp,s.rp++s.output⟩ := by
        simpa [Sweep.valid,hr] using hv
      cases hl : strip (s.lp++rep s.input s.n) z.l with
      | none => simp [hl] at h
      | some L =>
        cases hh : strip s.rp z.r with
        | none => simp [hl,hh] at h
        | some R =>
          simp [hl,hh] at h
          subst z'
          have he : z = ⟨s.q,z.h,s.lp++rep s.input s.n++L,s.rp++R⟩ := by
            rcases z with ⟨q,h,l,r⟩
            simp only at *
            subst q
            rw [strip_sound hl,strip_sound hh]
          rw [he]
          simpa only [Sweep.cost,List.append_assoc] using sweepL p s.q s.lp s.rp s.input s.output s.k s.d
            (fun h L R => by
              simpa [List.append_assoc] using wrun_any p s.k s.q (s.lp++s.input) s.rp
                s.lp (s.rp++s.output) s.d hw h L R)
            s.n z.h L R

inductive Command
  | raw (k : Nat)
  | sweep (s : Sweep)
  deriving Repr

def Command.cost : Command → Nat
  | .raw k => k
  | .sweep s => s.cost

def Command.exec (p : PartialMachine) (c : Command) (z : Z) : Option Z :=
  match c with
  | .raw k => zrun p k z
  | .sweep s => s.exec p z

theorem Command.exec_sound (p : PartialMachine) (c : Command) (z z' : Z)
    (h : c.exec p z = some z') : zrun p c.cost z = some z' := by
  cases c with
  | raw k => exact h
  | sweep s => exact s.exec_sound p z z' h

def total : List Command → Nat
  | [] => 0
  | c::cs => c.cost+total cs

def execute (p : PartialMachine) : List Command → Z → Option Z
  | [],z => some z
  | c::cs,z => (c.exec p z).bind (execute p cs)

theorem execute_sound (p : PartialMachine) (cs : List Command) (z z' : Z)
    (h : execute p cs z = some z') : zrun p (total cs) z = some z' := by
  induction cs generalizing z with
  | nil => exact h
  | cons c cs ih =>
    simp only [execute] at h
    cases hc : c.exec p z with
    | none => simp [hc] at h
    | some a =>
      rw [hc] at h
      exact join (c.exec_sound p z a hc) (ih a h)

theorem execute_sound_at (p : PartialMachine) (cs : List Command) (n : Nat) (z z' : Z)
    (hn : total cs = n) (h : execute p cs z = some z') : zrun p n z = some z' := by
  rw [← hn]
  exact execute_sound p cs z z' h

theorem join_at (p : PartialMachine) (a b c : Z) (n k t : Nat)
    (hn : n+k=t) (h : zrun p n a = some b) (g : zrun p k b = some c) :
    zrun p t a = some c := by
  rw [← hn]
  exact join h g

#print axioms execute_sound
#print axioms execute_sound_at
#print axioms join_at
end BB6Coverage.Agent10CompressedTrace
