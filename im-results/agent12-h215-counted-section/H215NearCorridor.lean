import H215NearSuffix
import H215CorridorBoundary

namespace H215

/-- Left payload cut retaining the near-balance which is lost by LeftPayload.
    The mass floor refers only to the left side, not the corridor. -/
inductive NearLeft (mass : Nat) : Tape → Prop
  | terminal (k j tag : Nat) (hk : 3≤k) (ht : tag≤2)
      (hj : tag=2 → j=0) (hb : 3*j≤2*k+3)
      (hm : mass≤2*k+j+terminalSize tag) :
      NearLeft mass (P k (Ones j (terminalTail tag)))
  | pair (k j tag : Nat) (hk : 3≤k) (ht : tag≤1)
      (hb : 3*j≤2*k+3) (hm : mass≤2*k+j+2+3*tag) :
      NearLeft mass (P k (Ones j (pairSuffix tag)))
  | extended (k : Nat) (hk : 3≤k) (hm : mass≤2*k+21) :
      NearLeft mass (P k (ZZ (Ones 4 (P 6 markTail))))

theorem near_left_weaken {a b : Nat} {l : Tape}
    (h : a≤b) (hl : NearLeft b l) : NearLeft a l := by
  cases hl with
  | terminal k j tag hk ht hj hb hm => exact .terminal k j tag hk ht hj hb (by omega)
  | pair k j tag hk ht hb hm => exact .pair k j tag hk ht hb (by omega)
  | extended k hk hm => exact .extended k hk (by omega)

theorem near_left_prepend {a : Nat} {l : Tape} (n : Nat)
    (h : NearLeft a l) : NearLeft (a+2*n) (P n l) := by
  cases h with
  | terminal k j tag hk ht hj hb hm =>
    rw [Padd]
    exact .terminal _ j tag (by omega) ht hj (by omega) (by omega)
  | pair k j tag hk ht hb hm =>
    rw [Padd]
    exact .pair _ j tag (by omega) ht (by omega) (by omega)
  | extended k hk hm =>
    rw [Padd]
    exact .extended _ (by omega) (by omega)

theorem near_suffix_extract {w : Tape} {mass : Nat} {c : Config}
    (h : NearSuffix w mass c) :
    ∃ l r, r≤1 ∧ NearLeft (mass-3*r) l ∧
      c=A0 (pre [true,true] l) (cons true (Z r w)) := by
  cases h with
  | terminal k j r tag hk hr ht hj hb hm =>
    exact ⟨_,r,hr,.terminal k j tag hk ht hj hb (by omega),rfl⟩
  | pair k j r tag hk hr ht hb hm =>
    exact ⟨_,r,hr,.pair k j tag hk ht hb (by omega),rfl⟩
  | extended k r hk hr hm =>
    exact ⟨_,r,hr,.extended k hk (by omega),rfl⟩

/-- The noncritical corridor step either consumes every remaining pair,
    or consumes two and increases the left mass floor by four. -/
inductive NearCorridorStep (a m z : Nat) : Config → Prop
  | closed (l : Tape) (hl : NearLeft (a+2*m+1) l) :
      NearCorridorStep a m z (B1 l (K (Z z blank)))
  | openCut (l : Tape) (hl : NearLeft (a+4) l) :
      NearCorridorStep a m z (B1 l (K (V (m-2) (cons false (Z z blank)))))

theorem near_corridor_suffix_step {a m z : Nat} {c : Config}
    (hm : 2≤m)
    (h : NearSuffix (V m (cons false (Z z blank))) (a+1) c) :
    ∃ n e, 0<n ∧ run n c=some e ∧ NearCorridorStep a m z e := by
  obtain ⟨l,r,hr,hl,heq⟩ := near_suffix_extract h
  rw [heq]
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with rfl|rfl
  · have hh := corridor_long m l (Z z blank)
    exact ⟨_,_,by omega,hh,.closed _ (near_left_weaken (by omega) (near_left_prepend m hl))⟩
  · have hh := corridor_open_odd (m-2) l (Z z blank)
    rw [show m-2+2=m by omega] at hh
    exact ⟨_,_,by omega,hh,.openCut _ (near_left_weaken (by omega) (near_left_prepend 3 hl))⟩

/-- A finite-phase exit. No claim is made here that the critical pair,
    extended payload or short-corridor cuts have been discharged. -/
inductive NearCorridorExit (total floor z : Nat) : Config → Prop
  | closed (l : Tape) (a : Nat) (hl : NearLeft a l)
      (hf : floor≤a) (ht : total≤a) :
      NearCorridorExit total floor z (B1 l (K (Z z blank)))
  | short (l : Tape) (a m : Nat) (hl : NearLeft a l)
      (hf : floor≤a) (ht : total≤a+2*m) (hm : m<2) :
      NearCorridorExit total floor z (B1 l (K (V m (cons false (Z z blank)))))
  | critical (k j tag a m : Nat)
      (hl : NearLeft a (P k (Ones j (pairSuffix tag))))
      (hk : 7≤k) (htag : tag≤1) (hj : j%3=1)
      (hf : floor≤a) (ht : total≤a+2*m) :
      NearCorridorExit total floor z
        (B1 (P k (Ones j (pairSuffix tag))) (K (V m (cons false (Z z blank)))))
  | extended (k a m : Nat)
      (hl : NearLeft a (P k (ZZ (Ones 4 (P 6 markTail)))))
      (hk : 7≤k) (hf : floor≤a) (ht : total≤a+2*m) :
      NearCorridorExit total floor z
        (B1 (P k (ZZ (Ones 4 (P 6 markTail)))) (K (V m (cons false (Z z blank)))))

/-- Strong induction on the corridor width, with a nondecreasing left
    floor and conserved total floor. This is a finite exact computation
    theorem, not a bounded simulation or a guessed recurrence. -/
theorem near_corridor_reduce (m a z floor total : Nat) (l : Tape)
    (ha : 64≤a) (hf : floor≤a) (ht : total≤a+2*m)
    (hl : NearLeft a l) :
    ∃ n c, run n (B1 l (K (V m (cons false (Z z blank)))))=some c ∧
      NearCorridorExit total floor z c := by
  by_cases hm : m<2
  · exact ⟨0,_,rfl,.short l a m hl hf ht hm⟩
  · have hm2 : 2≤m := by omega
    cases hl with
    | terminal k j tag hk htag hj hb hmass =>
      have hk7 : 7≤k := by
        have hc : tag=0 ∨ tag=1 ∨ tag=2 := by omega
        rcases hc with rfl|rfl|rfl <;> simp [terminalSize] at hmass <;> omega
      obtain ⟨n,d,hn,hr,ho⟩ := terminal_near_scan k j 0 tag hk7 htag hj
        (V m (cons false (Z z blank)))
      change run n (B1 (P k (Ones j (terminalTail tag))) (K (V m (cons false (Z z blank)))))=some d at hr
      have ho' : NearSuffix (V m (cons false (Z z blank))) (a+1) d :=
        nearSuffix_weaken (by omega) ho
      obtain ⟨p,e,hp,hs,he⟩ := near_corridor_suffix_step hm2 ho'
      cases he with
      | closed l' hl' =>
        exact ⟨n+p,_,chain hr hs,.closed l' _ hl' (by omega) (by omega)⟩
      | openCut l' hl' =>
        obtain ⟨q,c,hq,hc⟩ := near_corridor_reduce (m-2) (a+4) z floor total l'
          (by omega) (by omega) (by omega) hl'
        exact ⟨n+p+q,c,chain (chain hr hs) hq,hc⟩
    | pair k j tag hk htag hb hmass =>
      have hk7 : 7≤k := by omega
      by_cases hj : j%3=1
      · exact ⟨0,_,rfl,.critical k j tag a m (.pair k j tag hk htag hb hmass) hk7 htag hj hf ht⟩
      · obtain ⟨n,d,hn,hr,ho⟩ := pair_near_even_residue k j 0 tag hk7 htag hj
          (V m (cons false (Z z blank)))
        change run n (B1 (P k (Ones j (pairSuffix tag))) (K (V m (cons false (Z z blank)))))=some d at hr
        have ho' : NearSuffix (V m (cons false (Z z blank))) (a+1) d :=
          nearSuffix_weaken (by omega) ho
        obtain ⟨p,e,hp,hs,he⟩ := near_corridor_suffix_step hm2 ho'
        cases he with
        | closed l' hl' =>
          exact ⟨n+p,_,chain hr hs,.closed l' _ hl' (by omega) (by omega)⟩
        | openCut l' hl' =>
          obtain ⟨q,c,hq,hc⟩ := near_corridor_reduce (m-2) (a+4) z floor total l'
            (by omega) (by omega) (by omega) hl'
          exact ⟨n+p+q,c,chain (chain hr hs) hq,hc⟩
    | extended k hk hmass =>
      exact ⟨0,_,rfl,.extended k a m (.extended k hk hmass) (by omega) hf ht⟩
termination_by m
decreasing_by omega

end H215
