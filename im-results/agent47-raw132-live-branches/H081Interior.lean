import H081Predecessor

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Occurrence of 201 anywhere in a finite left word (implicit zero padding
    cannot create a terminal 1). -/
def Has201 : List Nat → Prop
  | [] => False
  | a::L => Prefix201 (a::L) ∨ Has201 L

theorem has201_cons_ne {a : Nat} {L : List Nat} (ha : a≠2) :
    Has201 (a::L) ↔ Has201 L := by
  change (Prefix201 (a::L) ∨ Has201 L) ↔ Has201 L
  unfold Prefix201
  simp [ha]

theorem has201_ones (k : Nat) (L : List Nat) :
    Has201 (List.replicate k 1 ++ L) ↔ Has201 L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,has201_cons_ne (by decide : (1:Nat)≠2),ih]

theorem new201_increment (a k : Nat) (L : List Nat)
    (h : Has201 (List.replicate k 1 ++ (a+1)::L)) :
    Has201 L ∨ (a=1 ∧ L.headD 0=0 ∧ L.tail.headD 0=1) := by
  rw [has201_ones] at h
  rcases h with h|h
  · right
    change a+1=2 ∧ L.headD 0=0 ∧ L.tail.headD 0=1 at h
    exact ⟨by omega,h.2⟩
  · exact Or.inl h

/-- Sweeps can introduce an internal 201 only by incrementing the leading
    one in a phase-one input of form 101; old internal copies may persist. -/
theorem sweep1_internal201 (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (he : sweep1 a L n R=some (t,s)) (h : Has201 s.left.tail) :
    Has201 L ∨ (a=1 ∧ L.headD 0=0 ∧ L.tail.headD 0=1) := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s
      change Has201 (0::(List.replicate (n/2-1) 1 ++ (a+1)::L)) at h
      rw [has201_cons_ne (by decide : (0:Nat)≠2)] at h
      exact new201_increment _ _ _ h
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        change Has201 (0::(List.replicate (n/2) 1 ++ (a+1)::L)) at h
        rw [has201_cons_ne (by decide : (0:Nat)≠2)] at h
        exact new201_increment _ _ _ h
      · contradiction
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        exact new201_increment _ _ _ h

#print axioms sweep1_internal201
end BB6Coverage.Agent47H081
