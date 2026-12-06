import D116A1Cap
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0
namespace BB6.Agent7D116A1Summary
open BB6.Agent7D116A1RunTokens BB6.Agent7D116A1Cap

/-- Two reverse DFAs and a relation on their state pair.  The alphabet is
    restricted by the finite checks to 0,...,K. -/
structure Summary (m n : Nat) where
  l0 : Fin m
  r0 : Fin n
  L : Nat → Fin m → Fin m
  R : Nat → Fin n → Fin n
  ok : Section → Fin m → Fin n → Bool

def Summary.left (S : Summary m n) (W : List Nat) := W.foldr S.L S.l0
def Summary.right (S : Summary m n) (W : List Nat) := W.foldr S.R S.r0
def Summary.Accept (S : Summary m n) (t : Tokens) : Prop :=
  S.ok t.mode (S.left t.l) (S.right t.r) = true

def Bounded (K : Nat) (t : Tokens) : Prop :=
  ∀ x ∈ t.l ++ t.r, x ≤ K

theorem bounded_clip (K : Nat) (t : Tokens) : Bounded K (clipT K t) := by
  intro x hx
  simp only [clipT,List.mem_append,clipW,List.mem_map] at hx
  rcases hx with ⟨y,_,rfl⟩ | ⟨y,_,rfl⟩ <;> exact clip_bound K y

/-- A bump changes either an empty stack or its leading token. -/
def Summary.bumpPair (S : Summary m n) (K : Nat) (l : Fin m)
    (x : Option (Fin (K+1))) : Fin m × Fin m :=
  match x with
  | none => (S.l0,S.L 1 (S.L 1 S.l0))
  | some x => (S.L x.val l,S.L 1 (S.L (clip K (x.val+1)) l))

theorem bump_pair (S : Summary m n) (K : Nat) (W : List Nat)
    (h : ∀ x ∈ W, x ≤ K) :
    ∃ l x, S.bumpPair K l x = (S.left W,S.left (cbump K W)) := by
  cases W with
  | nil => exact ⟨S.l0,none,rfl⟩
  | cons a W =>
    have ha := h a (by simp)
    exact ⟨S.left W,some ⟨a,by omega⟩,rfl⟩

/-- Exclude exactly the dead prefixes (possibly conservatively for
    unreachable summary states). All quantifiers here are finite. -/
def Summary.Safe (S : Summary m n) (K : Nat) : Prop :=
  (∀ l r, S.ok .A l (S.R 0 r) = false ∧
          S.ok .A l (S.R 3 (S.R 0 r)) = false ∧
          S.ok .A l (S.R 1 (S.R 1 (S.R 0 r))) = false ∧
          S.ok .A l (S.R 1 (S.R 3 (S.R 0 r))) = false ∧
          S.ok .E (S.L 0 l) r = false) ∧
  (∀ l r (x : Fin (K+1)), x.val ≠ 2 →
          S.ok .E (S.L x.val l) (S.R 0 r) = false)

def Summary.Closed (S : Summary m n) (K : Nat) : Prop :=
  (∀ l r,
     (S.ok .A l (S.R 3 r) = true → S.ok .A (S.L 3 l) r = true) ∧
     (S.ok .A l (S.R 1 (S.R 1 r)) = true → S.ok .A (S.L 3 l) r = true) ∧
     (S.ok .A l (S.R 1 (S.R 3 r)) = true → S.ok .A (S.L 1 (S.L 3 l)) r = true) ∧
     (S.ok .A l (S.R 2 r) = true → S.ok .E l (S.R 1 (S.R 0 r)) = true) ∧
     (S.ok .A l S.r0 = true → S.ok .E l (S.R 1 S.r0) = true) ∧
     (S.ok .A l (S.R 1 (S.R 0 S.r0)) = true → S.ok .E l S.r0 = true) ∧
     (S.ok .E (S.L 1 l) r = true → S.ok .E l (S.R 1 r) = true) ∧
     (S.ok .E S.l0 r = true → S.ok .A (S.L 1 S.l0) r = true)) ∧
  (∀ l r (b c : Fin (K+1)), 4 ≤ b.val → Dec K 2 b.val c.val →
     S.ok .A l (S.R b.val r) = true → S.ok .E l (S.R 1 (S.R c.val r)) = true) ∧
  (∀ l r (k : Fin (K+1)),
     (S.ok .A l (S.R 1 (S.R 0 (S.R k.val r))) = true →
       S.ok .E l (S.R (clip K (k.val+3)) r) = true) ∧
     (3 ≤ k.val → S.ok .E (S.L k.val l) r = true → S.ok .E l (S.R k.val r) = true)) ∧
  (∀ l r x,
     let p := S.bumpPair K l x
     (S.ok .A p.1 (S.R 1 (S.R 2 r)) = true → S.ok .A p.2 (S.R 1 r) = true) ∧
     (S.ok .A p.1 (S.R 1 S.r0) = true → S.ok .A p.2 S.r0 = true) ∧
     (S.ok .E (S.L 2 p.1) r = true → S.ok .A p.2 r = true)) ∧
  (∀ l r x (b c : Fin (K+1)), 4 ≤ b.val → Dec K 1 b.val c.val →
     let p := S.bumpPair K l x
     S.ok .A p.1 (S.R 1 (S.R b.val r)) = true → S.ok .A p.2 (S.R c.val r) = true)

theorem head_some {W : List Nat} {a : Nat} (h : W.head? = some a) :
    ∃ T, W = a::T := by
  cases W with
  | nil => simp at h
  | cons b T => simp at h; exact ⟨T,by simp [h]⟩

theorem accepted_guard {S : Summary m n} {K : Nat} (safe : S.Safe K)
    {t : Tokens} (hb : Bounded K t) (ha : S.Accept t) : Guard t := by
  rcases t with ⟨mode,L,G⟩
  cases mode with
  | A =>
    change AGuard G
    constructor
    · intro h
      obtain ⟨T,rfl⟩ := head_some h
      have hs := (safe.1 (S.left L) (S.right T)).1
      simp [Summary.Accept,Summary.right] at ha
      exact Bool.false_ne_true (hs.symm.trans ha)
    · constructor
      · intro h3 h0
        obtain ⟨T,rfl⟩ := head_some h3
        obtain ⟨U,hu⟩ := head_some h0
        change T = 0::U at hu
        subst T
        have hs := (safe.1 (S.left L) (S.right U)).2.1
        simp [Summary.Accept,Summary.right] at ha
        exact Bool.false_ne_true (hs.symm.trans ha)
      · rintro ⟨h1,hb⟩ h0
        obtain ⟨T,rfl⟩ := head_some h1
        change T.head? = some 1 ∨ T.head? = some 3 at hb
        rcases hb with h | h
        · obtain ⟨U,rfl⟩ := head_some h
          obtain ⟨V,hv⟩ := head_some h0
          change U = 0::V at hv
          subst U
          have hs := (safe.1 (S.left L) (S.right V)).2.2.1
          simp [Summary.Accept,Summary.right] at ha
          exact Bool.false_ne_true (hs.symm.trans ha)
        · obtain ⟨U,rfl⟩ := head_some h
          obtain ⟨V,hv⟩ := head_some h0
          change U = 0::V at hv
          subst U
          have hs := (safe.1 (S.left L) (S.right V)).2.2.2.1
          simp [Summary.Accept,Summary.right] at ha
          exact Bool.false_ne_true (hs.symm.trans ha)
  | E =>
    change EGuard L G
    constructor
    · intro h0
      obtain ⟨T,rfl⟩ := head_some h0
      have hs := (safe.1 (S.left T) (S.right G)).2.2.2.2
      simp [Summary.Accept,Summary.left] at ha
      exact Bool.false_ne_true (hs.symm.trans ha)
    · intro hne h0
      obtain ⟨T,rfl⟩ := head_some h0
      cases L with
      | nil => exact hne.1 rfl
      | cons a L =>
        have ab := hb a (by simp)
        have a2 : a ≠ 2 := by simpa using hne.2
        have hs := safe.2 (S.left L) (S.right T) ⟨a,by omega⟩ a2
        simp [Summary.Accept,Summary.left,Summary.right] at ha
        exact Bool.false_ne_true (hs.symm.trans ha)

/-- Every capped rewrite from a bounded word is certified by one of the
    finite summary constraints. The guarded cases are harmless because Safe
    excludes their failed guards. -/
theorem accepted_step {S : Summary m n} {K : Nat} (closed : S.Closed K)
    {t u : Tokens} (hb : Bounded K t) (ha : S.Accept t) (h : CStep K t u) :
    S.Accept u := by
  rcases closed with ⟨core,large,other,bump,bumplarge⟩
  cases h with
  | a3 L G hg => exact (core (S.left L) (S.right G)).1 ha
  | a11 L G hg => exact (core (S.left L) (S.right G)).2.1 ha
  | a13 L G hg => exact (core (S.left L) (S.right G)).2.2.1 ha
  | a12 L G =>
    obtain ⟨l,x,hp⟩ := bump_pair S K L (fun a h => hb a (by simp [h]))
    have H := (bump l (S.right G) x).1
    rw [hp] at H
    exact H ha
  | a1large b c L G h4 hd =>
    have hbc : b ≤ K := hb b (by simp)
    have hcc : c ≤ K := by rcases hd with ⟨_,rfl⟩ | ⟨_,_,h⟩ <;> omega
    obtain ⟨l,x,hp⟩ := bump_pair S K L (fun a h => hb a (by simp [h]))
    have H := bumplarge l (S.right G) x ⟨b,by omega⟩ ⟨c,by omega⟩ h4 hd
    rw [hp] at H
    exact H ha
  | a1end L =>
    obtain ⟨l,x,hp⟩ := bump_pair S K L (fun a h => hb a (by simp [h]))
    have H := (bump l S.r0 x).2.1
    rw [hp] at H
    exact H ha
  | a2 L G => exact (core (S.left L) (S.right G)).2.2.2.1 ha
  | alarge b c L G h4 hd =>
    have hbc : b ≤ K := hb b (by simp)
    have hcc : c ≤ K := by rcases hd with ⟨_,rfl⟩ | ⟨_,_,h⟩ <;> omega
    exact large (S.left L) (S.right G) ⟨b,by omega⟩ ⟨c,by omega⟩ h4 hd ha
  | aend L => exact (core (S.left L) S.r0).2.2.2.2.1 ha
  | a10 k L G =>
    have hkc : k ≤ K := hb k (by simp)
    exact (other (S.left L) (S.right G) ⟨k,by omega⟩).1 ha
  | a10end L => exact (core (S.left L) S.r0).2.2.2.2.2.1 ha
  | e1 L G hg => exact (core (S.left L) (S.right G)).2.2.2.2.2.2.1 ha
  | e2 L G =>
    obtain ⟨l,x,hp⟩ := bump_pair S K L (fun a h => hb a (by simp [h]))
    have H := (bump l (S.right G) x).2.2
    rw [hp] at H
    exact H ha
  | eLarge k L G hk hg =>
    have hkc : k ≤ K := hb k (by simp)
    exact (other (S.left L) (S.right G) ⟨k,by omega⟩).2 hk ha
  | eEnd G => exact (core S.l0 (S.right G)).2.2.2.2.2.2.2 ha

/-- The finite obligations suffice for the original unbounded token relation. -/
theorem summary_lift {S : Summary m n} {K : Nat} (hk : 4≤K)
    (safe : S.Safe K) (closed : S.Closed K) :
    ∀ t, S.Accept (clipT K t) → ∃ u, S.Accept (clipT K u) ∧ Step t u := by
  intro t ht
  have hg := accepted_guard safe (bounded_clip K t) ht
  obtain ⟨u,hu⟩ := guard_step t ((clip_guard hk t).1 hg)
  exact ⟨u,accepted_step closed (bounded_clip K t) ht (clip_step hk hu),hu⟩

/-- Finite kernel-checkable condition. The loops are bounded by the automaton
    state counts and K, never the stack lengths. -/
instance (S : Summary m n) (K : Nat) : Decidable (S.Safe K) := by
  unfold Summary.Safe
  infer_instance
instance (S : Summary m n) (K : Nat) : Decidable (S.Closed K) := by
  unfold Summary.Closed Dec
  simp only [Option.forall]
  infer_instance

def Summary.check (S : Summary m n) (K : Nat) : Bool :=
  decide (S.ok .A S.l0 S.r0 = true ∧ S.Safe K ∧ S.Closed K)

theorem check_sound {S : Summary m n} {K : Nat} (hk : 4≤K) (h : S.check K = true) :
    S.Accept (clipT K seed) ∧
      (∀ t, S.Accept (clipT K t) → ∃ u, S.Accept (clipT K u) ∧ Step t u) := by
  have H := of_decide_eq_true h
  exact ⟨H.1,summary_lift hk H.2.1 H.2.2⟩

/-- A successful finite check certifies every compatible original machine. -/
open BB6Coverage in
theorem summary_never {S : Summary m n} {K : Nat} (hk : 4≤K)
    (h : S.check K = true) (mach : Machine) (hm : compatible table mach) : NeverHalts mach :=
  conditional_never (fun t => S.Accept (clipT K t))
    (check_sound hk h).1 (check_sound hk h).2 mach hm

#print axioms summary_never
#print axioms summary_lift
#print axioms check_sound
end BB6.Agent7D116A1Summary
