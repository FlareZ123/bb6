import F421CreditSource

namespace F421CreditLedger
open F421SecondaryLifetimes

/-- Consecutive cumulative credits either have the exact newborn gap or
    clear it by at least three. Surviving deletions only increase slack. -/
def CreditGap (B prev : Nat) : List Tag → Prop
  | [] => True
  | (_,q)::ts => (q=prev+4*B-1 ∨ prev+4*B+2≤q) ∧ CreditGap (2*B) q ts

theorem gapOrdered (B p : Nat) (ts : List Tag) (hB : 1≤B) (h : CreditGap B p ts) : Ordered p ts := by
  induction ts generalizing B p with
  | nil => trivial
  | cons t ts ih =>
    rcases t with ⟨l,q⟩
    rcases h with ⟨hg,ht⟩
    exact ⟨by rcases hg with hg|hg <;> omega,ih _ _ (by omega) ht⟩

theorem tagAuxGap (B C p q d : Nat) (ts : List Tag)
    (hC : 1≤C) (hCB : C≤B) (hpq : p≤q) (heq : C=B → p=q)
    (h : CreditGap B q ts) : CreditGap C p (tagAux d ts).1 := by
  induction ts generalizing B C p q d with
  | nil => trivial
  | cons t ts ih =>
    rcases t with ⟨l,v⟩
    rcases h with ⟨hg,ht⟩
    have hv : q+4*B-1≤v := by rcases hg with hg|hg <;> omega
    by_cases hl : l=1
    · simp only [tagAux,if_pos hl]
      exact ih (2*B) C p v (d+1) hC (by omega) (by omega) (by omega) ht
    · rcases hx : tagAux d ts with ⟨ys,D⟩
      simp only [tagAux,if_neg hl,hx,Prod.fst,CreditGap]
      constructor
      · by_cases hEq : C=B
        · have hp := heq hEq
          subst C; subst p; exact hg
        · right; omega
      · have hh := ih (2*B) (2*C) v v d (by omega) (by omega) (by omega) (by omega) ht
        simpa only [hx,Prod.fst] using hh

theorem gapSnoc (B p : Nat) (ts : List Tag) (t : Tag) (h : CreditGap B p ts)
    (ht : t.2=creditLast p ts+4*(B*2^ts.length)-1 ∨ creditLast p ts+4*(B*2^ts.length)+2≤t.2) :
    CreditGap B p (ts++[t]) := by
  induction ts generalizing B p with
  | nil => simpa [CreditGap,creditLast] using ht
  | cons v ts ih =>
    rcases v with ⟨l,q⟩
    refine ⟨h.1,ih (2*B) q h.2 ?_⟩
    simp only [creditLast,List.length_cons,Nat.pow_succ] at ht
    simpa only [show B*(2^ts.length*2)=2*B*2^ts.length by ac_rfl] using ht

theorem tagAuxLength (d : Nat) (ts : List Tag) : (tagAux d ts).1.length+(tagAux d ts).2=ts.length+d := by
  have H:=advanceAux_length d (ts.map Prod.fst)
  rw [←tagAuxP] at H
  simpa only [List.length_map,Prod.fst,Prod.snd] using H

theorem tagAuxCounter (d : Nat) (ts : List Tag) : d≤(tagAux d ts).2 := by
  induction ts generalizing d with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rcases t with ⟨l,q⟩
    by_cases hl : l=1
    · simp only [tagAux,if_pos hl]
      have H:=ih (d+1); omega
    · rcases hx : tagAux d ts with ⟨ys,D⟩
      have H:=ih d
      rw [hx] at H
      simpa only [tagAux,if_neg hl,hx,Prod.snd] using H

theorem tagAuxLastNoDrop (d p : Nat) (ts : List Tag) (h : (tagAux d ts).2=d) :
    creditLast p (tagAux d ts).1=creditLast p ts := by
  induction ts generalizing d p with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨l,q⟩
    by_cases hl : l=1
    · simp only [tagAux,if_pos hl] at h
      have H := tagAuxCounter (d+1) ts
      omega
    · rcases hx : tagAux d ts with ⟨ys,D⟩
      simp only [tagAux,if_neg hl,hx,Prod.snd] at h
      have H:=ih d q (by simpa only [hx,Prod.snd] using h)
      simpa only [tagAux,if_neg hl,hx,Prod.fst,creditLast] using H

theorem tagNextGap (ts : List Tag) (h : CreditGap 4 0 ts) : CreditGap 4 0 (tagNext ts) := by
  have H:=tagAuxGap 4 4 0 0 0 ts (by decide) (by decide) (by decide) (by simp) h
  have HO:=tagAuxOrdered 0 0 ts (gapOrdered 4 0 ts (by decide) h)
  have HL:=tagAuxLength 0 ts
  rcases he : tagAux 0 ts with ⟨ys,D⟩
  rw [he] at H HO HL
  simp only [Prod.fst,Prod.snd,Nat.add_zero] at H HO HL
  simp only [tagNext,he]
  apply gapSnoc 4 0 ys _ H
  simp only [Prod.snd]
  by_cases hd : D=0
  · have hlen : ys.length=ts.length := by omega
    have hlast := tagAuxLastNoDrop 0 0 ts (by simpa only [he,Prod.snd] using hd)
    rw [he] at hlast
    simp only [Prod.fst] at hlast
    left
    rw [hlast,hlen]
    have hpos : 0<2^ts.length := Nat.pow_pos (by decide)
    omega
  · right
    have hlt : ys.length<ts.length := by omega
    have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (show ys.length+1≤ts.length by omega)
    rw [Nat.pow_succ] at hpow
    have hpos : 0<2^ys.length := Nat.pow_pos (by decide)
    omega

theorem tagIterGap (k : Nat) (ts : List Tag) (h : CreditGap 4 0 ts) : CreditGap 4 0 (tagIter k ts) := by
  induction k generalizing ts with
  | zero => exact h
  | succ k ih => exact ih _ (tagNextGap ts h)

theorem firstTagsGap : CreditGap 4 0 firstTags := by simp [CreditGap,firstTags]

#print axioms tagIterGap
#print axioms firstTagsGap
end F421CreditLedger
