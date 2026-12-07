import D116A1Summary
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0
namespace BB6.Agent7D116A1Cut
open BB6.Agent7D116A1RunTokens BB6.Agent7D116A1Cap BB6.Agent7D116A1Summary

/-- Generalize a summary closure test to two distinct acceptance predicates.
This allows proving that the only ways to escape a regular safety envelope
pass through a specified cut set, without asserting that the cut is unreachable. -/
def AcceptWith (S : Summary m n) (pre : Section → Fin m → Fin n → Bool)
    (t : Tokens) : Prop :=
  pre t.mode (S.left t.l) (S.right t.r) = true

def ClosedInto (S : Summary m n) (K : Nat)
    (pre : Section → Fin m → Fin n → Bool) : Prop :=
  (∀ l r,
     (pre .A l (S.R 3 r) = true → S.ok .A (S.L 3 l) r = true) ∧
     (pre .A l (S.R 1 (S.R 1 r)) = true → S.ok .A (S.L 3 l) r = true) ∧
     (pre .A l (S.R 1 (S.R 3 r)) = true → S.ok .A (S.L 1 (S.L 3 l)) r = true) ∧
     (pre .A l (S.R 2 r) = true → S.ok .E l (S.R 1 (S.R 0 r)) = true) ∧
     (pre .A l S.r0 = true → S.ok .E l (S.R 1 S.r0) = true) ∧
     (pre .A l (S.R 1 (S.R 0 S.r0)) = true → S.ok .E l S.r0 = true) ∧
     (pre .E (S.L 1 l) r = true → S.ok .E l (S.R 1 r) = true) ∧
     (pre .E S.l0 r = true → S.ok .A (S.L 1 S.l0) r = true)) ∧
  (∀ l r (b c : Fin (K+1)), 4 ≤ b.val → Dec K 2 b.val c.val →
     pre .A l (S.R b.val r) = true → S.ok .E l (S.R 1 (S.R c.val r)) = true) ∧
  (∀ l r (k : Fin (K+1)),
     (pre .A l (S.R 1 (S.R 0 (S.R k.val r))) = true →
       S.ok .E l (S.R (clip K (k.val+3)) r) = true) ∧
     (3 ≤ k.val → pre .E (S.L k.val l) r = true → S.ok .E l (S.R k.val r) = true)) ∧
  (∀ l r x,
     let p := S.bumpPair K l x
     (pre .A p.1 (S.R 1 (S.R 2 r)) = true → S.ok .A p.2 (S.R 1 r) = true) ∧
     (pre .A p.1 (S.R 1 S.r0) = true → S.ok .A p.2 S.r0 = true) ∧
     (pre .E (S.L 2 p.1) r = true → S.ok .A p.2 r = true)) ∧
  (∀ l r x (b c : Fin (K+1)), 4 ≤ b.val → Dec K 1 b.val c.val →
     let p := S.bumpPair K l x
     pre .A p.1 (S.R 1 (S.R b.val r)) = true → S.ok .A p.2 (S.R c.val r) = true)

theorem accepted_step_into {S : Summary m n} {K : Nat}
    {pre : Section → Fin m → Fin n → Bool} (closed : ClosedInto S K pre)
    {t u : Tokens} (hb : Bounded K t) (ha : AcceptWith S pre t) (h : CStep K t u) :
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


instance (S : Summary m n) (K : Nat)
    (pre : Section → Fin m → Fin n → Bool) : Decidable (ClosedInto S K pre) := by
  unfold ClosedInto Dec
  simp only [Option.forall]
  infer_instance

#print axioms accepted_step_into
end BB6.Agent7D116A1Cut
