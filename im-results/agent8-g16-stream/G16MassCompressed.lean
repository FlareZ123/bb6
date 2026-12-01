import G16MassLengthCert

namespace G16MassCompressed
open G16MassWords G16MassBridge G16MassRoot G16MassPeriodicCert G16MassLengthCert

/-- A nonempty word stores its head separately. Consequently shifting
the first output group never needs to reduce its potentially enormous tail. -/
abbrev Word := Option (Nat × List Nat)

def list : Word → List Nat
  | none => []
  | some (u,us) => u::us

def singleton (u : Nat) : Word := some (u,[])

def cat : Word → Word → Word
  | none,q => q
  | p,none => p
  | some (u,us),some (v,vs) => some (u,us++v::vs)

def bump (a : Nat) : Word → Word
  | none => none
  | some (u,us) => some (u+a,us)

def rep (q : Word) : Nat → Word
  | 0 => none
  | k+1 => cat (rep q k) q

theorem list_cat (p q : Word) : list (cat p q)=list p++list q := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨u,us⟩
    cases q with
    | none => simp [cat,list]
    | some q => rcases q with ⟨v,vs⟩; rfl

theorem list_rep (q : Word) (k : Nat) : list (rep q k)=repeatWord (list q) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep,list_cat,repeatWord,ih]

def addPending (a : Nat) : Nat × Nat × List Nat → Nat × Nat × List Nat
  | (y,b,[]) => (y,a+b,[])
  | (y,b,u::us) => (y,b,(u+a)::us)

/-- The input pending mass does not affect the ordinary state or the
locations of active emissions. It changes only the first group, or the
final pending mass when no active emission occurs. -/
theorem run_add_pending (x a b : Nat) (w : List Nat) :
    G16MassWords.run x (a+b) w=addPending a (G16MassWords.run x b w) := by
  induction w generalizing x b with
  | nil => rfl
  | cons u us ih =>
    rcases h : step x u with ⟨y,e,m⟩
    cases e
    · rcases hr : G16MassWords.run y 0 us with ⟨z,c,vs⟩
      simp [G16MassWords.run,h,hr,addPending,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simpa [G16MassWords.run,h,Nat.add_assoc] using ih y (b+m)

theorem run_pending (x a : Nat) (w : List Nat) :
    G16MassWords.run x a w=addPending a (G16MassWords.run x 0 w) := by
  simpa only [Nat.add_zero] using run_add_pending x a 0 w

/-- A transfer certificate has zero initial pending mass, and retains
the exact residual pending mass as well as the emitted word. -/
def Eval (w : Word) (x y b : Nat) (o : Word) : Prop :=
  G16MassWords.run x 0 (list w)=(y,b,list o)

theorem eval_with_pending {w o : Word} {x y b : Nat}
    (h : Eval w x y b o) (a : Nat) :
    G16MassWords.run x a (list w)=(y,if o.isNone then a+b else b,list (bump a o)) := by
  unfold Eval at h
  rw [run_pending,h]
  cases o with
  | none => rfl
  | some p => rcases p with ⟨u,us⟩; rfl

theorem eval_cat {p q l r : Word} {x y z a b : Nat}
    (hp : Eval p x y a l) (hq : Eval q y z b r) :
    Eval (cat p q) x z (if r.isNone then a+b else b) (cat l (bump a r)) := by
  unfold Eval at hp ⊢
  rw [list_cat,G16MassWords.run_append,hp]
  change (let (z,c,ws) := G16MassWords.run y a (list q); (z,c,list l++ws)) =
    (z,if r.isNone then a+b else b,list (cat l (bump a r)))
  rw [eval_with_pending hq a,list_cat]

theorem eval_nil (x : Nat) : Eval none x x 0 none := rfl

theorem eval_single_even (x u y m : Nat) (h : step x u=(y,false,m)) :
    Eval (singleton u) x y 0 (singleton m) := by
  simp [Eval,list,singleton,G16MassWords.run,h]

theorem eval_single_odd (x u y m : Nat) (h : step x u=(y,true,m)) :
    Eval (singleton u) x y m none := by
  simp [Eval,list,singleton,G16MassWords.run,h]

/-- Every checked depth certificate extends to all lengths of a root
prefix, even when its words were built by a shared straight-line program. -/
theorem cert_step {d s c x a u : Nat} {p q p' q' : Word}
    (hp : (list p).head?=some u) (hu : u≠6) (hc : 0<c)
    (hs : Eval (cat p (rep q s)) 0 x a p')
    (hq : G16MassWords.run x a (list (rep q c))=(x,a,list q'))
    (ht : DepthCert d (list p') (list q')) :
    DepthCert (d+1) (list p) (list q) := by
  exact DepthCert.cons hp hu hc
    (by simpa only [Eval,list_cat,list_rep] using hs)
    (by simpa only [list_rep] using hq) ht

/-- Safety of a finite prefix is downward closed. In particular a
nonempty witness at every checked depth suffices for arbitrary lengths,
without constructing any ultimately periodic output. -/
theorem sixAvoid_of_pref (d : Nat) {w v : List Nat} (h : Pref w v)
    (hs : sixAvoid d v) : sixAvoid d w := by
  induction d generalizing w v with
  | zero => trivial
  | succ d ih =>
    refine ⟨?_,ih (pref_run 0 0 h) hs.2⟩
    intro he
    obtain ⟨t,ht⟩ := h
    cases w with
    | nil => simp at he
    | cons u us =>
      apply hs.1
      simpa [ht] using he

theorem iter_pref (d : Nat) {w v : List Nat} (h : Pref w v) :
    Pref (iter d w) (iter d v) := by
  induction d generalizing w v with
  | zero => exact h
  | succ d ih => exact ih (pref_run 0 0 h)

theorem root_prefix_le (k j : Nat) (h : k≤j) : Pref (rootPrefix k) (rootPrefix j) := by
  have he (n : Nat) : rootPrefix n=[25,18,75]++repeatWord [64] n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [rootPrefix,repeatWord,ih,List.append_assoc]
  rw [he k,he j]
  exact pref_repeat _ _ _ _ h

theorem safe_heads_of_witness (d : Nat) (k : Nat)
    (hs : sixAvoid d (rootPrefix k))
    (hne : iter d (rootPrefix k)≠[]) :
    ∀ j,sixAvoid d (rootPrefix j) := by
  have lift_aux (n : Nat) (w v : List Nat) (hp : Pref w v)
      (hs : sixAvoid n w) (hne : iter n w≠[]) : sixAvoid n v := by
    induction n generalizing w v with
    | zero => trivial
    | succ n ih =>
      have hw : w≠[] := by
        intro he
        subst w
        have hn : ∀ i,iter i []=[] := by
          intro i
          induction i with
          | zero => rfl
          | succ i hi => simpa [iter,massNext,G16MassWords.run] using hi
        exact hne (hn (n+1))
      obtain ⟨t,ht⟩ := hp
      refine ⟨?_,?_⟩
      · cases w with
        | nil => contradiction
        | cons u us => simpa [ht] using hs.1
      · exact ih _ _ (pref_run 0 0 ⟨t,ht⟩) hs.2 hne
  intro j
  by_cases h : j≤k
  · exact sixAvoid_of_pref d (root_prefix_le j k h) hs
  · exact lift_aux d _ _ (root_prefix_le k j (by omega)) hs hne

/-- Local splitting identities used by a certificate generator. The
semantic words need not be unfolded when proving a compressed prefix. -/
theorem split_cat_left {l r p s : Word} (h : list l=list p++list s) :
    list (cat l r)=list p++list (cat s r) := by
  rw [list_cat,h,list_cat,List.append_assoc]

theorem split_cat_right {l r p s : Word} (h : list r=list p++list s) :
    list (cat l r)=list (cat l p)++list s := by
  rw [list_cat,h,list_cat,List.append_assoc]

theorem root_length (k : Nat) : (rootPrefix k).length=3+k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rootPrefix,List.length_append,ih,Nat.add_assoc]

#print axioms run_pending
#print axioms eval_cat
#print axioms cert_step
#print axioms safe_heads_of_witness
end G16MassCompressed
