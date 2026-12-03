import G16MassAdjacentChain

namespace G16RopeKernel
open G16MassWords G16MassBridge G16MassRoot G16MassLengthCert
open G16MassRope G16MassAdjacentChain G16MassPeriodicCert

/-- An irreducible indexed proposition prevents elaboration from
unfolding the denoted astronomical lists while matching transfer types. -/
inductive Checked (w : Word) (x y b : Nat) (o : Word) : Prop
  | intro (h : Eval w x y b o) : Checked w x y b o

theorem Checked.sound {w o : Word} {x y b : Nat}
    (h : Checked w x y b o) : Eval w x y b o := by
  cases h with | intro h => exact h

theorem checked_nil (x : Nat) : Checked none x x 0 none :=
  .intro (eval_nil x)

theorem checked_cat {p q l r w o : Word} {x y z a b c : Nat}
    (hp : Checked p x y a l) (hq : Checked q y z b r)
    (hw : cat p q = w)
    (ho : cat l (bump a r) = o)
    (hc : (if r.isNone then a+b else b)=c) :
    Checked w x z c o := by
  subst w
  subst o
  subst c
  exact .intro (eval_cat hp.sound hq.sound)

/-- Root construction uses an indexed syntax certificate too:
all huge repeated-list identities are postponed to the single
generic soundness theorem, not elaborated in each generated node. -/
inductive RepeatCert : Word → Nat → Prop
  | zero : RepeatCert none 0
  | one : RepeatCert (some (64,.lit [])) 1
  | join {p q w : Word} {a b k : Nat}
      (hp : RepeatCert p a) (hq : RepeatCert q b)
      (hw : cat p q = w) (hk : a+b=k) : RepeatCert w k

theorem RepeatCert.sound {w : Word} {k : Nat}
    (h : RepeatCert w k) : list w=repeatWord [64] k := by
  induction h with
  | zero => rfl
  | one => rfl
  | join hp hq hw hk ihp ihq =>
    rw [←hw]
    exact repeat_cat ihp ihq hk

def seed : Word := some (25,.lit [18,75])

inductive RootCert : Word → Nat → Prop
  | intro {w p : Word} {k : Nat} (h : RepeatCert p k)
      (hw : cat seed p=w) : RootCert w k

theorem RootCert.sound {w : Word} {k : Nat} (h : RootCert w k) :
    list w=rootPrefix k := by
  cases h with
  | intro h hw =>
    rw [←hw]
    exact root_cat (by rfl : list seed=[25,18,75]) h.sound

/-- All indices are explicit finite syntax. Each nontrivial layer
requires only a checked transfer of the smaller prefix and one
additional even step. -/
inductive BirthCert : Nat → Word → Nat → Word → Nat → Prop
  | nil (w : Word) (u : Nat) : BirthCert 0 w u w u
  | cons {d : Nat} {w v z : Word} {u u' t y b x m : Nat}
      (hh : (w.map Prod.fst).getD u ≠ 6)
      (he : Checked w 0 y b v)
      (hs : step y u = (x,false,m))
      (hb : b+m=u')
      (ht : BirthCert d v u' z t) :
      BirthCert (d+1) w u z t

theorem BirthCert.sound {d : Nat} {w z : Word} {u t : Nat}
    (h : BirthCert d w u z t) : AdjacentChain d w u z t := by
  induction h with
  | nil => exact .nil _ _
  | cons hh he hs hb ht ih =>
    refine AdjacentChain.cons ?_ he.sound hs ?_
    · rw [head_append_one]
      intro hbad
      exact hh (Option.some.inj hbad)
    · rw [hb]
      exact ih

theorem source_safe_of_birth {k d t : Nat} {w : Word}
    (hr : RootCert w k) (hc : BirthCert d w 64 none t) :
    prefixSafe (15+8*k) :=
  source_safe_of_adjacent hr.sound hc.sound

theorem first_live_of_birth {k d t : Nat} {w : Word}
    (hr : RootCert w k) (hc : BirthCert d w 64 none t) :
    G16MassRankCert.FirstLive d (k+1) :=
  first_live_of_adjacent_chain hr.sound hc.sound

theorem universal_depth_of_birth {k d t : Nat} {w z : Word}
    (hr : RootCert w k) (hc : BirthCert d w 64 z t) :
    ∀ j,sixAvoid d (rootPrefix j) :=
  universal_depth_of_adjacent hr.sound hc.sound

#print axioms source_safe_of_birth
#print axioms first_live_of_birth
#print axioms universal_depth_of_birth
end G16RopeKernel
