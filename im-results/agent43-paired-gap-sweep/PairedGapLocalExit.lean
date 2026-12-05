import PairedGapSweep
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- A local computation stops exactly when it first crosses the original
    right boundary. The explicit right list counts cells still inside
    the block; its content, including zero cells, must not be trimmed. -/
inductive LocalResult where
  | inside (c : Cfg)
  | crossed (q : Q) (L : List Bool)
deriving DecidableEq, Repr

def attachRight (c : Cfg) (R : List Bool) : Cfg :=
  ⟨c.q,c.l,c.s,c.r++R⟩

def realizeLocal (z : LocalResult) (R : List Bool) : Cfg :=
  match z with
  | .inside c => attachRight c R
  | .crossed q L => rc q L R

def localStep (v : Variant) (c : Cfg) : Option LocalResult :=
  match table v c.q c.s with
  | none => none
  | some (w,d,q) =>
    if d then
      match c.r with
      | [] => some (.crossed q (w::c.l))
      | b::R => some (.inside ⟨q,w::c.l,b,R⟩)
    else some (.inside ⟨q,c.l.tail,c.l.headD false,w::c.r⟩)

def localIter (v : Variant) : Nat → Cfg → Option LocalResult
  | 0,c => some (.inside c)
  | n+1,c =>
    match localStep v c with
    | none => none
    | some (.inside d) => localIter v n d
    | some (.crossed q L) => if n=0 then some (.crossed q L) else none

theorem localStep_sound (v : Variant) (c : Cfg) (R : List Bool) (z : LocalResult)
    (h : localStep v c = some z) :
    step v (attachRight c R) = some (realizeLocal z R) := by
  rcases c with ⟨q,L,b,T⟩
  unfold localStep at h
  simp only at h
  cases ht : table v q b with
  | none => simp [ht] at h
  | some t =>
    rcases t with ⟨w,d,q'⟩
    cases d with
    | false =>
      simp only [ht, Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst z
      simp [stepWith,attachRight,realizeLocal,ht]
    | true =>
      cases T with
      | nil =>
        simp only [ht, ite_true, Option.some.injEq] at h
        subst z
        simp [stepWith,attachRight,realizeLocal,rc,ht]
      | cons a T =>
        simp only [ht, ite_true, Option.some.injEq] at h
        subst z
        simp [stepWith,attachRight,realizeLocal,ht]

theorem localIter_sound (v : Variant) (n : Nat) (c : Cfg) (z : LocalResult)
    (h : localIter v n c = some z) (R : List Bool) :
    run v n (attachRight c R) = some (realizeLocal z R) := by
  induction n generalizing c with
  | zero =>
    simp only [localIter,Option.some.injEq] at h
    subst z
    rfl
  | succ n ih =>
    cases hs : localStep v c with
    | none => simp [localIter,hs] at h
    | some zz =>
      cases zz with
      | inside d =>
        have h1 := localStep_sound v c R (.inside d) hs
        have h2 := ih d (by simpa only [localIter,hs] using h)
        have h1' : run v 1 (attachRight c R)=some (attachRight d R) := by
          change (step v (attachRight c R)).bind (run v 0)=_
          rw [h1]
          rfl
        have hh := chain v h1' h2
        rw [show 1+n=n+1 by omega] at hh
        exact hh
      | crossed q L =>
        cases n with
        | zero =>
          simp [localIter,hs] at h
          subst z
          have h1 := localStep_sound v c R (.crossed q L) hs
          change (step v (attachRight c R)).bind (run v 0)=_ 
          rw [h1]
          rfl
        | succ n => simp [localIter,hs] at h

theorem localIter_add_inside (v : Variant) (n m : Nat) (c d : Cfg)
    (h : localIter v n c = some (.inside d)) :
    localIter v (n+m) c = localIter v m d := by
  induction n generalizing c with
  | zero =>
    simp only [localIter,Option.some.injEq,LocalResult.inside.injEq] at h
    subst d
    simp
  | succ n ih =>
    cases hs : localStep v c with
    | none => simp [localIter,hs] at h
    | some zz =>
      cases zz with
      | inside c' =>
        rw [Nat.succ_add]
        simp only [localIter,hs]
        exact ih c' (by simpa only [localIter,hs] using h)
      | crossed q L =>
        cases n <;> simp [localIter,hs] at h

theorem localIter_chain (v : Variant) {n m k : Nat} {c d : Cfg} {z : LocalResult}
    (h1 : localIter v n c=some (.inside d)) (h2 : localIter v m d=some z)
    (hk : k=n+m) : localIter v k c=some z := by
  rw [hk,localIter_add_inside v n m c d h1]
  exact h2

theorem localExit_sound (v : Variant) (n : Nat) (q : Q) (W : List Bool) (p : Q) (U : List Bool)
    (h : localIter v n (lc q W []) = some (.crossed p U)) (R : List Bool) :
    run v n (lc q W R)=some (rc p U R) :=
  localIter_sound v n (lc q W []) (.crossed p U) h R

#print axioms localExit_sound
#print axioms localIter_chain
end BB6.Agent43.PairedGapSweep
