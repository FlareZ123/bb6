import G16MassCompressed

namespace G16MassRope
open G16MassWords G16MassBridge G16MassRoot G16MassPeriodicCert G16MassLengthCert

/-- Syntactic shared tails: kernel unification of ropes need not unfold
their denoted (potentially astronomical) lists. Literal chunks stay small. -/
inductive Tail where
  | lit (xs : List Nat)
  | join (l : Tail) (v : Nat) (r : Tail)

def Tail.denote : Tail → List Nat
  | .lit xs => xs
  | .join l v r => l.denote++v::r.denote

def joinTail (l : Tail) (v : Nat) (r : Tail) : Tail :=
  match l,r with
  | .lit ls,.lit rs =>
      if ls.length+rs.length+2≤64 then .lit (ls++v::rs) else .join l v r
  | _,_ => .join l v r

theorem joinTail_denote (l : Tail) (v : Nat) (r : Tail) :
    (joinTail l v r).denote=l.denote++v::r.denote := by
  cases l with
  | lit ls =>
    cases r with
    | lit rs =>
      by_cases h : ls.length+rs.length+2≤64 <;> simp [joinTail,h,Tail.denote]
    | join a b c => rfl
  | join a b c => cases r <;> rfl

abbrev Word := Option (Nat × Tail)

def toWord : Word → G16MassCompressed.Word
  | none => none
  | some (u,t) => some (u,t.denote)

def list (w : Word) : List Nat := G16MassCompressed.list (toWord w)

def cat : Word → Word → Word
  | none,q => q
  | p,none => p
  | some (u,l),some (v,r) => some (u,joinTail l v r)

def bump (a : Nat) : Word → Word
  | none => none
  | some (u,t) => some (u+a,t)

theorem toWord_cat (p q : Word) :
    toWord (cat p q)=G16MassCompressed.cat (toWord p) (toWord q) := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨u,l⟩
    cases q with
    | none => rfl
    | some q =>
      rcases q with ⟨v,r⟩
      simp [cat,toWord,G16MassCompressed.cat,joinTail_denote]

theorem toWord_bump (a : Nat) (w : Word) :
    toWord (bump a w)=G16MassCompressed.bump a (toWord w) := by
  cases w with
  | none => rfl
  | some p => rcases p with ⟨u,t⟩; rfl

theorem toWord_isNone (w : Word) : (toWord w).isNone=w.isNone := by
  cases w with
  | none => rfl
  | some p => rcases p with ⟨u,t⟩; rfl

theorem list_cat (p q : Word) : list (cat p q)=list p++list q := by
  simp only [list,toWord_cat,G16MassCompressed.list_cat]

theorem list_head (w : Word) : (list w).head?=w.map Prod.fst := by
  cases w with
  | none => rfl
  | some p => rcases p with ⟨u,t⟩; rfl

def Eval (w : Word) (x y b : Nat) (o : Word) : Prop :=
  G16MassCompressed.Eval (toWord w) x y b (toWord o)

theorem eval_cat {p q l r : Word} {x y z a b : Nat}
    (hp : Eval p x y a l) (hq : Eval q y z b r) :
    Eval (cat p q) x z (if r.isNone then a+b else b) (cat l (bump a r)) := by
  unfold Eval at hp hq ⊢
  simp only [toWord_cat,toWord_bump]
  simpa only [toWord_isNone] using G16MassCompressed.eval_cat hp hq

theorem eval_nil (x : Nat) : Eval none x x 0 none := rfl

theorem massNext_eval {w o : Word} {y b : Nat}
    (h : Eval w 0 y b o) : massNext (list w)=list o := by
  unfold Eval G16MassCompressed.Eval at h
  change (G16MassWords.run 0 0 (G16MassCompressed.list (toWord w))).2.2 =
    G16MassCompressed.list (toWord o)
  rw [h]

/-- Every checked finite lift chain proves exact source-layer safety and
the final residual word, without periodic-driver materialization. -/
inductive Chain : Nat → Word → Word → Prop
  | nil (w : Word) : Chain 0 w w
  | cons {d : Nat} {w v z : Word} {y b : Nat}
      (hs : w.map Prod.fst ≠ some 6) (he : Eval w 0 y b v)
      (ht : Chain d v z) : Chain (d+1) w z

theorem Chain.safe {d : Nat} {w z : Word} (h : Chain d w z) :
    sixAvoid d (list w) := by
  induction h with
  | nil => trivial
  | cons hs he ht ih =>
    refine ⟨?_,?_⟩
    · simpa only [list_head] using hs
    · rw [massNext_eval he]
      exact ih

theorem Chain.iter_eq {d : Nat} {w z : Word} (h : Chain d w z) :
    iter d (list w)=list z := by
  induction h with
  | nil => rfl
  | cons hs he ht ih =>
    rw [iter,massNext_eval he]
    exact ih

theorem repeat_cat {p q : Word} {a b k : Nat}
    (hp : list p=repeatWord [64] a) (hq : list q=repeatWord [64] b)
    (hk : a+b=k) : list (cat p q)=repeatWord [64] k := by
  rw [list_cat,hp,hq,←repeat_add,hk]

theorem root_eq (k : Nat) : rootPrefix k=[25,18,75]++repeatWord [64] k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rootPrefix,repeatWord,ih,List.append_assoc]

theorem root_cat {p q : Word} {k : Nat}
    (hp : list p=[25,18,75]) (hq : list q=repeatWord [64] k) :
    list (cat p q)=rootPrefix k := by
  rw [list_cat,hp,hq,root_eq]

theorem source_safe_of_chain {k d : Nat} {w : Word}
    (hr : list w=rootPrefix k) (hc : Chain d w none) :
    prefixSafe (15+8*k) := by
  apply root_prefixSafe_of_empty k d
  · rw [←hr]
    exact hc.safe
  · rw [←hr]
    exact hc.iter_eq

theorem universal_depth_of_chain {k d : Nat} {w z : Word}
    (hr : list w=rootPrefix k) (hc : Chain d w z) (hn : z≠none) :
    ∀ j,sixAvoid d (rootPrefix j) := by
  apply G16MassCompressed.safe_heads_of_witness d k
  · rw [←hr]; exact hc.safe
  · rw [←hr,hc.iter_eq]
    cases z with
    | none => contradiction
    | some p => rcases p with ⟨u,t⟩; simp [list,toWord,G16MassCompressed.list]

#print axioms source_safe_of_chain
#print axioms universal_depth_of_chain
#print axioms eval_cat
end G16MassRope
