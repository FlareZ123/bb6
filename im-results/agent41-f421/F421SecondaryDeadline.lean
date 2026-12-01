import F421MixedFour

namespace BB6Coverage.Agent41F421.EpochWords.Deadline

def safeScan (H : Nat) : List Nat → Prop
  | [] => True
  | p::ps => 3≤p ∧ (if p≤H then p%2=0 ∧ safeScan (H+p) ps
                    else 3≤p-H ∧ safeScan (2*H) ps)

def endH (H : Nat) : List Nat → Nat
  | [] => H
  | p::ps => endH (if p≤H then H+p else 2*H) ps

def outP (H : Nat) : List Nat → List Nat
  | [] => []
  | p::ps => if p≤H then outP (H+p) ps else (p-H)::outP (2*H) ps

theorem endAppend (H : Nat) (xs ys : List Nat) :
    endH H (xs++ys)=endH (endH H xs) ys := by
  induction xs generalizing H with
  | nil => rfl
  | cons p ps ih => simpa only [List.cons_append,endH] using ih (if p≤H then H+p else 2*H)

theorem safeAppend (H : Nat) (xs ys : List Nat) :
    safeScan H (xs++ys) ↔ safeScan H xs ∧ safeScan (endH H xs) ys := by
  induction xs generalizing H with
  | nil => simp [safeScan,endH]
  | cons p ps ih =>
    by_cases h : p≤H
    · simp [safeScan,endH,h,ih,and_assoc]
    · simp [safeScan,endH,h,ih,and_assoc]

theorem outAppend (H : Nat) (xs ys : List Nat) :
    outP H (xs++ys)=outP H xs++outP (endH H xs) ys := by
  induction xs generalizing H with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p≤H <;> simp [outP,endH,h,ih]

def AllFour (xs : List Nat) : Prop := ∀ p ∈ xs, 4≤p ∧ p%4=0

theorem fourScan (H : Nat) (xs : List Nat) (hH : H%4=0) (hx : AllFour xs) :
    safeScan H xs ∧ AllFour (outP H xs) ∧ endH H xs%4=0 := by
  induction xs generalizing H with
  | nil => simp [safeScan,outP,endH,AllFour,hH]
  | cons p ps ih =>
    have hp := hx p (by simp)
    have ht : AllFour ps := fun q hq => hx q (by simp [hq])
    by_cases hd : p≤H
    · have hr := ih (H+p) (by omega) ht
      simp only [safeScan,outP,endH,if_pos hd]
      exact ⟨⟨by omega,by omega,hr.1⟩,hr.2⟩
    · have hr := ih (2*H) (by omega) ht
      simp only [safeScan,outP,endH,if_neg hd]
      refine ⟨⟨by omega,by omega,hr.1⟩,?_,hr.2.2⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨by omega,by omega⟩
      · exact hr.2.1 q hq

/-- Prefix-only recurrence: no births are added to the tracked prefix. -/
def prefixGood (H : Nat) : Nat → List Nat → Prop
  | 0,_ => True
  | k+1,xs => safeScan H xs ∧ endH H xs%4=0 ∧ prefixGood H k (outP H xs)

def flexAdvance (H : Nat) (xs : List Nat) : List Nat :=
    outP H xs ++ [H*2^xs.length+endH H xs]

def flexSafe (H : Nat) : Nat → List Nat → Prop
  | 0,_ => True
  | k+1,xs => safeScan H xs ∧ flexSafe H k (flexAdvance H xs)

/-- Arbitrary evolving prefix, no protected-row assumption; an invariant
    boundary clock suffices to leave the entire divisible-by-four suffix
    and all future births unenumerated. -/
theorem prefixTail (k : Nat) (xs ys : List Nat)
    (hne : xs++ys ≠ []) (hp : prefixGood 2 k xs) (hy : AllFour ys) :
    flexSafe 2 k (xs++ys) := by
  induction k generalizing xs ys with
  | zero => trivial
  | succ k ih =>
    obtain ⟨hs,hmod,hn⟩ := hp
    have ht := fourScan (endH 2 xs) ys hmod hy
    refine ⟨(safeAppend 2 xs ys).mpr ⟨hs,ht.1⟩,?_⟩
    let B := 2*2^(xs++ys).length+endH 2 (xs++ys)
    have hB : 4≤B ∧ B%4=0 := by
      have hlen : 0<(xs++ys).length := by
        cases he : xs++ys with
        | nil => exact False.elim (hne he)
        | cons p ps => simp
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
      have hpow : 0<(2:Nat)^l := Nat.pow_pos (by decide)
      dsimp [B]
      rw [hl,Nat.pow_succ,endAppend]
      have hmod' := ht.2.2
      omega
    have htail : AllFour (outP (endH 2 xs) ys ++ [B]) := by
      intro p hm
      rcases List.mem_append.mp hm with hm|hm
      · exact ht.2.1 p hm
      · simp at hm
        simpa [hm] using hB
    have hnext : outP 2 xs ++ (outP (endH 2 xs) ys ++ [B]) ≠ [] := by simp
    have he := ih (outP 2 xs) (outP (endH 2 xs) ys ++ [B]) hnext hn htail
    simpa only [flexAdvance,outAppend,List.append_assoc,B] using he

/-- A scalar row survives a sequence of positive or zero incoming
    thresholds exactly when their sum leaves at least three. -/
def rowSurvives (P : Nat) : List Nat → Prop
  | [] => 3≤P
  | H::hs => 3≤P-H ∧ rowSurvives (P-H) hs

theorem rowSurvives_iff (P : Nat) (hs : List Nat) :
    rowSurvives P hs ↔ hs.sum+3≤P := by
  induction hs generalizing P with
  | nil => simp [rowSurvives]
  | cons H hs ih =>
    simp only [rowSurvives,ih,List.sum_cons]
    omega

/-- At the first critical threshold there is either a terminal deletion
    (legal exactly for even P), or a short survivor of length 1 or 2. -/
theorem firstCritical (P paid H : Nat) (hprev : paid+3≤P)
    (hnow : P≤paid+H+2) :
    3≤P-paid ∧ ((P-paid≤H) ∨ (1≤P-paid-H ∧ P-paid-H≤2)) := by omega

theorem sourceScan (h : Nat) (xs : List Nat) (hs : safeScan (2*(h+1)) xs) :
    pOnlyDrainSafe h (xs.map (·-1)) ∧
    (pOnlyDrain h (xs.map (·-1))).1=outP (2*(h+1)) xs ∧
    2*((pOnlyDrain h (xs.map (·-1))).2+1)=endH (2*(h+1)) xs := by
  induction xs generalizing h with
  | nil => simp [pOnlyDrainSafe,pOnlyDrain,outP,endH]
  | cons p ps ih =>
    have hpL : 3≤p := hs.1
    by_cases hp : p≤2*(h+1)
    · have hs' : p%2=0 ∧ safeScan (2*(h+1)+p) ps := by
        simpa only [if_pos hp] using hs.2
      have hd : p-1≤2*h+1 := by omega
      let h' := h+(p-1+1)/2
      have hh : 2*(h'+1)=2*(h+1)+p := by dsimp [h']; omega
      have htail : safeScan (2*(h'+1)) ps := by rw [hh]; exact hs'.2
      have hr := ih h' htail
      refine ⟨?_,?_,?_⟩
      · change 1≤p-1 ∧ (p-1≤2*h+1 → (p-1)%2=1) ∧
          (2*h+1<p-1 → 3≤p-1-(2*h+1)) ∧
          pOnlyDrainSafe (h+(min (p-1) (2*h+1)+1)/2) (ps.map (·-1))
        rw [Nat.min_eq_left hd]
        exact ⟨by omega,fun _ => by omega,fun _ => by omega,hr.1⟩
      · simp only [List.map_cons,pOnlyDrain,if_pos hd,outP,if_pos hp]
        rw [←hh]
        exact hr.2.1
      · simp only [List.map_cons,pOnlyDrain,if_pos hd,endH,if_pos hp]
        rw [←hh]
        exact hr.2.2
    · have hs' : 3≤p-2*(h+1) ∧ safeScan (2*(2*(h+1))) ps := by
        simpa only [if_neg hp] using hs.2
      have hd : ¬p-1≤2*h+1 := by omega
      let h' := 2*h+1
      have hh : 2*(h'+1)=2*(2*(h+1)) := by dsimp [h']; omega
      have htail : safeScan (2*(h'+1)) ps := by rw [hh]; exact hs'.2
      have hr := ih h' htail
      have hnext : h+(min (p-1) (2*h+1)+1)/2=h' := by
        rw [Nat.min_eq_right (by omega : 2*h+1≤p-1)]
        dsimp [h']; omega
      rcases he : pOnlyDrain h' (ps.map (·-1)) with ⟨zs,j⟩
      rw [he] at hr
      have he' : pOnlyDrain (2*h+1) (ps.map (·-1))=(zs,j) := he
      refine ⟨?_,?_,?_⟩
      · change 1≤p-1 ∧ (p-1≤2*h+1 → (p-1)%2=1) ∧
          (2*h+1<p-1 → 3≤p-1-(2*h+1)) ∧
          pOnlyDrainSafe (h+(min (p-1) (2*h+1)+1)/2) (ps.map (·-1))
        rw [hnext]
        exact ⟨by omega,fun _ => by omega,fun _ => by omega,hr.1⟩
      · simp only [List.map_cons,pOnlyDrain,if_neg hd,he',outP,if_neg hp,Prod.fst]
        rw [←hh,←hr.2.1]
        congr 1 <;> omega
      · simp only [List.map_cons,pOnlyDrain,if_neg hd,he',endH,if_neg hp,Prod.snd]
        rw [←hh]
        exact hr.2.2

theorem flexAdvanceSource (xs : List Nat) (hs : safeScan 2 xs) :
    (pOnlyFlexStep (2*2^xs.length-1) xs).2=flexAdvance 2 xs := by
  have hr := sourceScan 0 xs hs
  rcases he : pOnlyDrain 0 (xs.map (·-1)) with ⟨zs,j⟩
  rw [he] at hr
  have hz : zs=outP 2 xs := hr.2.1
  have hj : 2*(j+1)=endH 2 xs := hr.2.2
  simp only [pOnlyFlexStep,he,Prod.snd,flexAdvance,hz]
  have hpow : 0<(2:Nat)^xs.length := Nat.pow_pos (by decide)
  rw [←hj]
  have hb : 2*2^xs.length-1+3+2*j=2*2^xs.length+2*(j+1) := by omega
  rw [hb]

theorem flexSafeSource (k : Nat) (xs : List Nat) (hs : flexSafe 2 k xs) :
    pOnlyFlexSafeIter k xs := by
  induction k generalizing xs with
  | zero => trivial
  | succ k ih =>
    obtain ⟨h1,h2⟩ := hs
    refine ⟨(sourceScan 0 xs h1).1,?_⟩
    rw [flexAdvanceSource xs h1]
    exact ih _ h2

theorem prefixTailSource (k : Nat) (xs ys : List Nat)
    (hne : xs++ys ≠ []) (hp : prefixGood 2 k xs) (hy : AllFour ys) :
    pOnlyFlexSafeIter k (xs++ys) :=
  flexSafeSource k _ (prefixTail k xs ys hne hp hy)

#print axioms rowSurvives_iff
#print axioms firstCritical
#print axioms prefixTailSource
end BB6Coverage.Agent41F421.EpochWords.Deadline
