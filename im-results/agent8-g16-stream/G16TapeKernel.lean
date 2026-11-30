import RootShift
import Lean.Elab.Tactic.Omega

/-! A relative, infinite two-sided tape, with the scanned cell in the right
stream. All counted proofs transport to the repository's original integer-
indexed source machine, without restricting either exterior stream. -/
namespace G16TapeKernel
open BB6Coverage

abbrev Side := Nat → Bool
def zero : Side := fun _ => false
def push (b : Bool) (t : Side) : Side
  | 0 => b
  | n+1 => t n
def pop (t : Side) : Side := fun n => t (n+1)

@[simp] theorem push_head (b : Bool) (t : Side) : push b t 0 = b := rfl
@[simp] theorem pop_push (b : Bool) (t : Side) : pop (push b t) = t := rfl
@[simp] theorem push_pop (t : Side) : push (t 0) (pop t) = t := by
  funext n
  cases n <;> rfl
@[simp] theorem push_zero : push false zero = zero := by
  funext n
  cases n <;> rfl
@[simp] theorem pop_zero : pop zero = zero := rfl
@[simp] theorem zero_head : zero 0 = false := rfl

def rep (b : Bool) : Nat → Side → Side
  | 0,t => t
  | n+1,t => push b (rep b n t)

@[simp] theorem rep_zero (b : Bool) (t : Side) : rep b 0 t = t := rfl
theorem rep_succ (b : Bool) (n : Nat) (t : Side) :
    rep b (n+1) t = push b (rep b n t) := rfl
theorem rep_add (b : Bool) (n k : Nat) (t : Side) :
    rep b (n+k) t = rep b n (rep b k t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega,rep_succ,rep_succ,ih]
theorem rep_push (b : Bool) (n : Nat) (t : Side) :
    rep b n (push b t) = push b (rep b n t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep_succ,ih]
@[simp] theorem rep_false_zero (n : Nat) : rep false n zero = zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rep_succ,ih]

structure Z where
  q : Fin 6
  l : Side
  r : Side

def embed (h : Int) (z : Z) : Config :=
  ⟨z.q,h,fun x => if x < h then z.l (h-x-1).toNat else z.r (x-h).toNat⟩

@[simp] theorem embed_read (h : Int) (z : Z) :
    readSlot (embed h z) = (z.q,z.r 0) := by simp [embed]

def move (v : Move) (z : Z) : Z :=
  if v.right then ⟨v.next,push v.write z.l,pop z.r⟩
  else ⟨v.next,pop z.l,push (z.l 0) (push v.write (pop z.r))⟩

def step (m : Machine) (z : Z) : Option Z :=
  (m (z.q,z.r 0)).map (fun v => move v z)

def zrun (m : Machine) : Nat → Z → Option Z
  | 0,z => some z
  | n+1,z => (step m z).bind (zrun m n)

theorem embed_move (h : Int) (z : Z) (v : Move) :
    embed (h + (if v.right then 1 else -1)) (move v z) =
      applyMove (embed h z) v := by
  cases z with
  | mk q l r =>
    cases v with
    | mk b d s =>
      cases d
      · change Config.mk s (h + (-1)) _ = Config.mk s (h + (-1)) _
        congr 1
        funext x
        change (if x < h+(-1) then pop l (h+(-1)-x-1).toNat
          else push (l 0) (push b (pop r)) (x-(h+(-1))).toNat) =
          if x=h then b else if x<h then l (h-x-1).toNat else r (x-h).toNat
        by_cases ha : x < h-1
        · have hb : x < h+(-1) := by omega
          have hc : x<h := by omega
          have hd : x ≠ h := by omega
          have hi : (h+(-1)-x-1).toNat+1=(h-x-1).toNat := by omega
          simp [hb,hc,hd,pop] <;> congr 1 <;> omega
        · by_cases hb : x=h-1
          · subst x
            have hc : ¬ h-1 < h+(-1) := by omega
            have hd : h-1<h := by omega
            have he : h-1 ≠ h := by omega
            simp [hc,hd,he,show (h-1-(h+(-1))).toNat=0 by omega,
              show (h-(h-1)-1).toNat=0 by omega]
          · by_cases hc : x=h
            · subst x
              have hd : ¬ h < h+(-1) := by omega
              simp [hd,show (h-(h+(-1))).toNat=1 by omega,push]
            · have hd : ¬ x < h+(-1) := by omega
              have he : ¬ x < h := by omega
              have hi : (x-(h+(-1))).toNat = (x-h-1).toNat+1+1 := by omega
              have hj : (x-h-1).toNat+1=(x-h).toNat := by omega
              simp [hd,he,hc,hi,push,pop] <;> congr 1 <;> omega
      · change Config.mk s (h+1) _ = Config.mk s (h+1) _
        congr 1
        funext x
        change (if x<h+1 then push b l (h+1-x-1).toNat
          else pop r (x-(h+1)).toNat) =
          if x=h then b else if x<h then l (h-x-1).toNat else r (x-h).toNat
        by_cases ha : x<h
        · have hb : x<h+1 := by omega
          have hc : x ≠ h := by omega
          have hi : (h+1-x-1).toNat=(h-x-1).toNat+1 := by omega
          simp [ha,hb,hc,hi,push]
        · by_cases hb : x=h
          · subst x
            simp [show h<h+1 by omega,show (h+1-h-1).toNat=0 by omega]
          · have hc : ¬ x<h+1 := by omega
            have hi : (x-(h+1)).toNat+1=(x-h).toNat := by omega
            simp [ha,hb,hc,hi,pop]

theorem zrun_add (m : Machine) (n k : Nat) (z : Z) :
    zrun m (n+k) z = (zrun m n z).bind (zrun m k) := by
  induction n generalizing z with
  | zero => simp [zrun]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [zrun]
    cases step m z with
    | none => rfl
    | some v => exact ih v

theorem join {m : Machine} {n k : Nat} {z y w : Z}
    (h : zrun m n z = some y) (g : zrun m k y = some w) :
    zrun m (n+k) z = some w := by rw [zrun_add,h]; exact g

theorem source_sound (m : Machine) (n : Nat) (z w : Z)
    (hz : zrun m n z = some w) (h : Int) :
    ∃ h', run m n (embed h z) = some (embed h' w) := by
  induction n generalizing z h with
  | zero =>
    have he : z=w := Option.some.inj hz
    subst w
    exact ⟨h,rfl⟩
  | succ n ih =>
    cases hm : m (z.q,z.r 0) with
    | none => simp [zrun,step,hm] at hz
    | some v =>
      have ht : zrun m n (move v z) = some w := by simpa [zrun,step,hm] using hz
      let h₁ := h+(if v.right then 1 else -1)
      obtain ⟨h',hh⟩ := ih (move v z) ht h₁
      have hstep : run m 1 (embed h z) = some (embed h₁ (move v z)) := by
        simp [run,rawStep,hm,h₁,embed_move]
      refine ⟨h',?_⟩
      rw [show n+1=1+n by omega,run_append,hstep]
      exact hh

theorem source_halt (m : Machine) (n : Nat) (z w : Z)
    (hz : zrun m n z = some w) (hh : m (w.q,w.r 0) = none) (h : Int) :
    (run m n (embed h z)).isSome = true ∧ run m (n+1) (embed h z) = none := by
  obtain ⟨h',hs⟩ := source_sound m n z w hz h
  exact ⟨by simp [hs], by apply halting_entry m _ _ n hs; simpa using hh⟩

theorem right_one (m : Machine) (q s : Fin 6) (b w : Bool) (l r : Side)
    (hm : m (q,b) = some ⟨w,true,s⟩) :
    zrun m 1 ⟨q,l,push b r⟩ = some ⟨s,push w l,r⟩ := by
  simp [zrun,step,hm,move]

theorem left_one (m : Machine) (q s : Fin 6) (a b w : Bool) (l r : Side)
    (hm : m (q,b) = some ⟨w,false,s⟩) :
    zrun m 1 ⟨q,push a l,push b r⟩ = some ⟨s,l,push a (push w r)⟩ := by
  simp [zrun,step,hm,move]

theorem right_sweep (m : Machine) (q : Fin 6) (n : Nat) (l r : Side)
    (hm : m (q,true) = some ⟨true,true,q⟩) :
    zrun m n ⟨q,l,rep true n r⟩ = some ⟨q,rep true n l,r⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [rep_succ,rep_succ,show n+1=1+n by omega]
    have h := join (right_one m q q true true l (rep true n r) hm)
      (ih (push true l))
    rw [rep_push] at h
    exact h

theorem left_sweep (m : Machine) (q : Fin 6) (n : Nat) (b : Bool) (l r : Side)
    (hm : m (q,true) = some ⟨true,false,q⟩) :
    zrun m (n+1) ⟨q,rep true n (push b l),push true r⟩ =
      some ⟨q,l,push b (rep true (n+1) r)⟩ := by
  induction n generalizing r with
  | zero => exact left_one m q q b true true l r hm
  | succ n ih =>
    rw [rep_succ,show n+1+1=1+(n+1) by omega]
    have h := join (left_one m q q true true true (rep true n (push b l)) r hm)
      (ih (push true r))
    rw [rep_push] at h
    simpa only [show 1+(n+1)=n+1+1 by omega,rep_succ] using h

@[simp] theorem embed_blank : embed 0 ⟨0,zero,zero⟩ = blank := by
  change Config.mk 0 0 _ = Config.mk 0 0 _
  congr 1
  funext x
  simp [zero]

#print axioms embed_move
#print axioms source_sound
#print axioms source_halt
#print axioms right_sweep
#print axioms left_sweep
end G16TapeKernel
