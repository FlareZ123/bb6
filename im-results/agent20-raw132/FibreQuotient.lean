import Std

/- A finite or infinite relational stack-graph invariant; independent of the
   discovery representation.  Edges read (symbol, predecessor, destination).
   No claim of decidability or of automatic existence of a finite quotient. -/
namespace BB6.FibreQuotient

structure Graph (S : Type) where
  zero : S
  push : S → Bool → S
  edge : Bool → S → S → Prop

abbrev Table (Q : Type) := Q → Bool → Option (Bool × Bool × Q)
abbrev Rel (Q L R : Type) := Q → Bool → L → R → Prop

/-- Right = true. Relation uses the scanned symbol separately from the stacks. -/
structure Closed {Q L R : Type} (δ : Table Q) (q0 : Q)
    (gL : Graph L) (gR : Graph R) (I : Rel Q L R) : Prop where
  blankL : gL.edge false gL.zero gL.zero
  blankR : gR.edge false gR.zero gR.zero
  initial : I q0 false gL.zero gR.zero
  step : ∀ q a l r, I q a l r →
    ∃ w d q', δ q a = some (w,d,q') ∧
      if d then gL.edge w l (gL.push l w) ∧
        (∀ b r', gR.edge b r' r → I q' b (gL.push l w) r')
      else gR.edge w r (gR.push r w) ∧
        (∀ b l', gL.edge b l' l → I q' b l' (gR.push r w))

/-- A graph quotient has the image edge relation, not just an arbitrary
    superset. The push map must factor through the quotient. -/
structure GraphQuot {S T : Type} (g : Graph S) (h : Graph T) (f : S → T) : Prop where
  zero_eq : f g.zero = h.zero
  push_eq : ∀ x b, f (g.push x b) = h.push (f x) b
  edge_iff : ∀ b u v, h.edge b u v ↔
    ∃ x y, f x = u ∧ f y = v ∧ g.edge b x y

def leftImage {Q L R T : Type} (f : L → T) (I : Rel Q L R) : Rel Q T R :=
  fun q a u r => ∃ l, f l = u ∧ I q a l r

def rightImage {Q L R T : Type} (f : R → T) (I : Rel Q L R) : Rel Q L T :=
  fun q a l u => ∃ r, f r = u ∧ I q a l r

/-- Equal relation fibres and a push congruence are sufficient for left
    quotienting, even though incoming edges from distinct representatives
    are pooled. This is the potentially delicate pop case. -/
theorem left_closed {Q L R T : Type} {δ : Table Q} {q0 : Q}
    {gL : Graph L} {gR : Graph R} {hL : Graph T} {f : L → T} {I : Rel Q L R}
    (hc : Closed δ q0 gL gR I) (hq : GraphQuot gL hL f)
    (fib : ∀ q a x y r, f x = f y → I q a x r → I q a y r) :
    Closed δ q0 hL gR (leftImage f I) := by
  refine ⟨?_,hc.blankR,?_,?_⟩
  · exact (hq.edge_iff _ _ _).2 ⟨gL.zero,gL.zero,hq.zero_eq,hq.zero_eq,hc.blankL⟩
  · exact ⟨gL.zero,hq.zero_eq,hc.initial⟩
  · intro q a u r hi
    obtain ⟨l,rfl,hl⟩ := hi
    obtain ⟨w,d,q',ht,hs⟩ := hc.step q a l r hl
    refine ⟨w,d,q',ht,?_⟩
    cases d with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at hs ⊢
      refine ⟨hs.1,?_⟩
      intro b v he
      obtain ⟨x,y,hx,hy,he'⟩ := (hq.edge_iff _ _ _).1 he
      have hyI := fib q a l y r hy.symm hl
      obtain ⟨w2,d2,q2,ht2,hs2⟩ := hc.step q a y r hyI
      rw [ht] at ht2
      simp only [Option.some.injEq,Prod.mk.injEq] at ht2
      obtain ⟨rfl,rfl,rfl⟩ := ht2
      simp only [Bool.false_eq_true,ite_false] at hs2
      exact ⟨x,hx,hs2.2 b x he'⟩
    | true =>
      simp only [ite_true] at hs ⊢
      refine ⟨(hq.edge_iff _ _ _).2 ⟨l,gL.push l w,rfl,hq.push_eq l w,hs.1⟩,?_⟩
      intro b r' he
      exact ⟨gL.push l w,hq.push_eq l w,hs.2 b r' he⟩

/-- The symmetric right-stack quotient, with the same fibre condition. -/
theorem right_closed {Q L R T : Type} {δ : Table Q} {q0 : Q}
    {gL : Graph L} {gR : Graph R} {hR : Graph T} {f : R → T} {I : Rel Q L R}
    (hc : Closed δ q0 gL gR I) (hq : GraphQuot gR hR f)
    (fib : ∀ q a l x y, f x = f y → I q a l x → I q a l y) :
    Closed δ q0 gL hR (rightImage f I) := by
  refine ⟨hc.blankL,?_,?_,?_⟩
  · exact (hq.edge_iff _ _ _).2 ⟨gR.zero,gR.zero,hq.zero_eq,hq.zero_eq,hc.blankR⟩
  · exact ⟨gR.zero,hq.zero_eq,hc.initial⟩
  · intro q a l u hi
    obtain ⟨r,rfl,hr⟩ := hi
    obtain ⟨w,d,q',ht,hs⟩ := hc.step q a l r hr
    refine ⟨w,d,q',ht,?_⟩
    cases d with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at hs ⊢
      refine ⟨(hq.edge_iff _ _ _).2 ⟨r,gR.push r w,rfl,hq.push_eq r w,hs.1⟩,?_⟩
      intro b l' he
      exact ⟨gR.push r w,hq.push_eq r w,hs.2 b l' he⟩
    | true =>
      simp only [ite_true] at hs ⊢
      refine ⟨hs.1,?_⟩
      intro b v he
      obtain ⟨x,y,hx,hy,he'⟩ := (hq.edge_iff _ _ _).1 he
      have hyI := fib q a l r y hy.symm hr
      obtain ⟨w2,d2,q2,ht2,hs2⟩ := hc.step q a l y hyI
      rw [ht] at ht2
      simp only [Option.some.injEq,Prod.mk.injEq] at ht2
      obtain ⟨rfl,rfl,rfl⟩ := ht2
      simp only [ite_true] at hs2
      exact ⟨x,hx,hs2.2 b x he'⟩

#print axioms left_closed
#print axioms right_closed
end BB6.FibreQuotient
