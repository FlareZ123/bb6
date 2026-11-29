import SweepPumping
import WeightedTNF

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent17RunPrefix
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Finite bit words represent the same stack when their zero extensions agree. -/
def PadEq (a b : List Bool) : Prop := ∀ i, a.getD i false = b.getD i false

theorem PadEq.refl (a : List Bool) : PadEq a a := fun _ => rfl
theorem PadEq.symm {a b : List Bool} (h : PadEq a b) : PadEq b a := fun i => (h i).symm
theorem PadEq.trans {a b c : List Bool} (h : PadEq a b) (g : PadEq b c) : PadEq a c := fun i => (h i).trans (g i)
theorem PadEq.head {a b : List Bool} (h : PadEq a b) : a.headD false = b.headD false := by
  simpa only [headD_getD] using h 0
theorem PadEq.tail {a b : List Bool} (h : PadEq a b) : PadEq a.tail b.tail := by
  intro i; simpa only [getD_tail] using h (i+1)
theorem PadEq.cons {a b : List Bool} (h : PadEq a b) (x : Bool) : PadEq (x::a) (x::b) := by
  intro i; cases i with
  | zero => rfl
  | succ i => simpa only [List.getD_cons_succ] using h i

def bitEq : List Bool → List Bool → Bool
  | [], bs => bs.all (! ·)
  | a::as, [] => !a && bitEq as []
  | a::as, b::bs => (a == b) && bitEq as bs

theorem bitEq_sound {a b : List Bool} (h : bitEq a b = true) : PadEq a b := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => exact PadEq.refl []
    | cons b bs ih =>
      simp only [bitEq,List.all_cons,Bool.and_eq_true] at h
      have hb : b = false := by cases b <;> simp_all
      subst b
      intro i; cases i with
      | zero => rfl
      | succ i => exact ih h.2 i
  | cons a as ih =>
    cases b with
    | nil =>
      simp only [bitEq,Bool.and_eq_true] at h
      have ha : a = false := by cases a <;> simp_all
      subst a
      intro i; cases i with
      | zero => rfl
      | succ i => exact ih h.2 i
    | cons b bs =>
      simp only [bitEq,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨rfl,h⟩ := h
      exact (ih h).cons a

structure EqZ (x y : Z0) : Prop where
  state : x.q = y.q
  left : PadEq x.l y.l
  right : PadEq x.r y.r

theorem EqZ.refl (x : Z0) : EqZ x x := ⟨rfl,PadEq.refl _,PadEq.refl _⟩
theorem EqZ.symm {x y : Z0} (h : EqZ x y) : EqZ y x := ⟨h.state.symm,h.left.symm,h.right.symm⟩
theorem EqZ.trans {x y z : Z0} (h : EqZ x y) (g : EqZ y z) : EqZ x z :=
  ⟨h.state.trans g.state,h.left.trans g.left,h.right.trans g.right⟩

theorem EqZ.move {x y : Z0} (h : EqZ x y) (mv : Move) : EqZ (move0 mv x) (move0 mv y) := by
  cases hd : mv.right
  · simp only [move0,hd,Bool.false_eq_true,ite_false]
    exact ⟨rfl,h.left.tail,h.right.cons _⟩
  · simp only [move0,hd,ite_true]
    refine ⟨rfl,?_,h.right.tail⟩
    change PadEq (x.r.headD false :: mv.write :: x.l.tail) (y.r.headD false :: mv.write :: y.l.tail)
    rw [h.right.head]
    exact (h.left.tail.cons _).cons _

theorem EqZ.step {p : PartialMachine} {x y z : Z0} (h : EqZ x y)
    (hs : step0 p x = some z) : ∃ w, step0 p y = some w ∧ EqZ z w := by
  unfold step0 at hs ⊢
  rw [← h.state,← h.left.head]
  cases hp : (p (x.q,x.l.headD false)).bind id with
  | none => rw [hp] at hs; contradiction
  | some mv =>
    simp only [hp,Option.map_some,Option.some.injEq] at hs
    subst z
    exact ⟨_,rfl,h.move mv⟩

theorem EqZ.run {p : PartialMachine} {x y z : Z0} (h : EqZ x y) {n : Nat}
    (hr : run0 p n x = some z) : ∃ w, run0 p n y = some w ∧ EqZ z w := by
  induction n generalizing x y with
  | zero =>
    have e : x = z := Option.some.inj hr
    subst z; exact ⟨y,rfl,h⟩
  | succ n ih =>
    cases hx : step0 p x with
    | none => simp [run0,hx] at hr
    | some x' =>
      obtain ⟨y',hy,he⟩ := h.step hx
      have hrun : run0 p n x' = some z := by simpa [run0,hx] using hr
      obtain ⟨w,hw,hw'⟩ := ih he hrun
      exact ⟨w,by simpa [run0,hy] using hw,hw'⟩

/-- Open words have an arbitrary, untouched suffix. Closed words have a zero suffix. -/
structure Word where
  bits : List Bool
  closed : Bool
  deriving DecidableEq, Repr

def Word.realize (w : Word) (tail : List Bool) : List Bool := w.bits ++ if w.closed then [] else tail

def Word.pop (w : Word) : Option (Bool × Word) :=
  match w.bits with
  | b::bs => some (b,⟨bs,w.closed⟩)
  | [] => if w.closed then some (false,w) else none

def Word.push (w : Word) (b : Bool) : Word := ⟨b::w.bits,w.closed⟩

theorem Word.pop_sound {w rest : Word} {b : Bool} (h : w.pop = some (b,rest)) (t : List Bool) :
    (w.realize t).headD false = b ∧ (w.realize t).tail = rest.realize t := by
  rcases w with ⟨bits,c⟩
  cases bits with
  | nil =>
    cases c <;> simp [Word.pop] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  | cons x xs =>
    simp only [Word.pop,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem Word.push_realize (w : Word) (b : Bool) (t : List Bool) : (w.push b).realize t = b::w.realize t := rfl

def Word.matches (a b : Word) : Bool := (a.closed == b.closed) &&
  if a.closed then bitEq a.bits b.bits else a.bits == b.bits

theorem Word.matches_sound {a b : Word} (h : a.matches b = true) (t : List Bool) :
    PadEq (a.realize t) (b.realize t) := by
  simp only [Word.matches,Bool.and_eq_true,beq_iff_eq] at h
  rcases a with ⟨as,ac⟩; rcases b with ⟨bs,bc⟩
  dsimp at h; obtain ⟨hc,hm⟩ := h; subst bc
  cases ac
  · simp at hm; subst bs; exact PadEq.refl _
  · simpa [Word.realize] using bitEq_sound hm

structure Sym where
  q : Fin 6
  l : Word
  r : Word
  deriving DecidableEq, Repr

def Sym.realize (s : Sym) (L R : List Bool) : Z0 := ⟨s.q,s.l.realize L,s.r.realize R⟩

def Sym.step (p : PartialMachine) (s : Sym) : Option Sym := do
  let (a,l) ← s.l.pop
  let mv ← (p (s.q,a)).bind id
  if mv.right then
    let (b,r) ← s.r.pop
    pure ⟨mv.next,(l.push mv.write).push b,r⟩
  else pure ⟨mv.next,l,s.r.push mv.write⟩

theorem Sym.step_sound {p : PartialMachine} {s t : Sym} (h : s.step p = some t) (L R : List Bool) :
    step0 p (s.realize L R) = some (t.realize L R) := by
  unfold Sym.step at h
  cases hl : s.l.pop with
  | none => simp [hl] at h
  | some a =>
    rcases a with ⟨a,l⟩
    obtain ⟨ha,ht⟩ := Word.pop_sound hl L
    cases hm : (p (s.q,a)).bind id with
    | none => simp [hl,hm] at h
    | some mv =>
      cases hd : mv.right with
      | false =>
        simp [hl,hm,hd] at h
        subst t
        change (((p (s.q,(s.l.realize L).headD false)).bind id).map (fun mv => move0 mv (s.realize L R))) = _
        rw [ha,hm]
        simp only [Option.map_some,move0,Sym.realize,hd,Bool.false_eq_true,ite_false,ht,Word.push_realize]
      | true =>
        cases hr : s.r.pop with
        | none => simp [hl,hm,hd,hr] at h
        | some b =>
          rcases b with ⟨b,r⟩
          obtain ⟨hb,htr⟩ := Word.pop_sound hr R
          simp [hl,hm,hd,hr] at h
          subst t
          change (((p (s.q,(s.l.realize L).headD false)).bind id).map (fun mv => move0 mv (s.realize L R))) = _
          rw [ha,hm]
          simp only [Option.map_some,move0,Sym.realize,hd,ite_true,ht,hb,htr,Word.push_realize]

def Sym.matches (s t : Sym) : Bool := (s.q == t.q) && s.l.matches t.l && s.r.matches t.r

theorem Sym.matches_sound {s t : Sym} (h : s.matches t = true) (L R : List Bool) :
    EqZ (s.realize L R) (t.realize L R) := by
  simp only [Sym.matches,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,Word.matches_sound h.1.2 L,Word.matches_sound h.2 R⟩

def Sym.reaches (p : PartialMachine) (target : Sym) : Nat → Sym → Bool
  | 0,s => s.matches target
  | n+1,s => s.matches target || ((s.step p).map (Sym.reaches p target n)).getD false

def Sym.progress (p : PartialMachine) (target : Sym) (fuel : Nat) (s : Sym) : Bool :=
  ((s.step p).map (Sym.reaches p target fuel)).getD false

theorem Sym.reaches_sound {p : PartialMachine} {target s : Sym} {fuel : Nat}
    (h : Sym.reaches p target fuel s = true) (L R : List Bool) :
    ∃ n z, run0 p n (s.realize L R) = some z ∧ EqZ z (target.realize L R) := by
  induction fuel generalizing s with
  | zero => exact ⟨0,s.realize L R,rfl,Sym.matches_sound h L R⟩
  | succ n ih =>
    simp only [Sym.reaches,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0,s.realize L R,rfl,Sym.matches_sound h L R⟩
    · cases hs : s.step p with
      | none => simp [hs] at h
      | some t =>
        have ht : Sym.reaches p target n t = true := by simpa [hs] using h
        obtain ⟨k,z,hz,he⟩ := ih ht
        exact ⟨k+1,z,by simpa only [run0,Sym.step_sound hs L R,Option.bind_some] using hz,he⟩

theorem Sym.progress_sound {p : PartialMachine} {target s : Sym} {fuel : Nat}
    (h : Sym.progress p target fuel s = true) (L R : List Bool) :
    ∃ n z, 0 < n ∧ run0 p n (s.realize L R) = some z ∧ EqZ z (target.realize L R) := by
  unfold Sym.progress at h
  cases hs : s.step p with
  | none => simp [hs] at h
  | some t =>
    have ht : Sym.reaches p target fuel t = true := by simpa [hs] using h
    obtain ⟨k,z,hz,he⟩ := Sym.reaches_sound ht L R
    exact ⟨k+1,z,by omega,by simpa only [run0,Sym.step_sound hs L R,Option.bind_some] using hz,he⟩

/-- A positive-progress invariant for finite zero-padded zippers proves nonhalting. -/
theorem never_of_progress (p : PartialMachine) (Inv : Z0 → Prop)
    (first : Inv ⟨0,[],[]⟩)
    (progress : ∀ z, Inv z → ∃ n w, 0 < n ∧ run0 p n z = some w ∧ Inv w)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t z, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some z ∧ Inv z := by
    intro k; induction k with
    | zero => exact ⟨0,⟨0,[],[]⟩,by omega,rfl,first⟩
    | succ k ih =>
      obtain ⟨t,z,ht,hr,hi⟩ := ih
      obtain ⟨n,w,hn,hw,hi'⟩ := progress z hi
      exact ⟨t+n,w,by omega,join0 hr hw,hi'⟩
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := arbitrary n
  have hz : (zrun p t start).map project = some z := (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some w =>
    have H := zrun_sound p m hm t start w h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms Sym.progress_sound
#print axioms never_of_progress
end BB6.Agent17RunPrefix
