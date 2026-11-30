import ExcursionCounterSource

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace BB6.Agent3C1Code5Nested
open BB6Coverage BB6Coverage.FAR
open BB6.Agent3ExcursionCounter (ZConfig ZRep zstep zrun zrun_sound run_append)

def machine : PartialMachine := fromCodes [7,20,11,2,14,5,24,16,1,7,12,0]

def cfg (q : Fin 6) (l r : List Bool) : ZConfig := ⟨q,l,r⟩

def back (q : Fin 6) (l r : List Bool) : ZConfig :=
  cfg q l.tail (l.headD false::r)

def pair (a b : Bool) : Nat → List Bool → List Bool
  | 0,r => r
  | n+1,r => a::b::pair a b n r

abbrev Z := pair false false
abbrev I := pair false true
-- Transient physical 10, reversed on the nearest-first left stack.
abbrev J := pair false true

@[simp] theorem pair_push (a b : Bool) (n : Nat) (r : List Bool) :
    pair a b n (a::b::r) = a::b::pair a b n r := by
  induction n <;> simp [pair, *]

@[simp] theorem z_push (n : Nat) (r : List Bool) :
    Z n (false::r) = false::Z n r := by
  induction n <;> simp [Z,pair, *]

theorem pair_append (a b : Bool) (n : Nat) (r s : List Bool) :
    pair a b n (r++s) = pair a b n r ++ s := by
  induction n <;> simp [pair, *]

theorem zrun_append (p : PartialMachine) (a b : Nat) (c : ZConfig) :
    zrun p (a+b) c = (zrun p a c).bind (zrun p b) := by
  induction b with
  | zero => cases h : zrun p a c <;> simp [zrun,h]
  | succ b ih =>
    rw [Nat.add_succ,zrun,ih]
    cases h : zrun p a c <;> simp [zrun,h]

def Reach (a b : ZConfig) : Prop :=
  ∃ n, zrun machine n a = some b

theorem Reach.refl (a : ZConfig) : Reach a a := ⟨0,rfl⟩

theorem Reach.trans {a b c : ZConfig} (h : Reach a b) (g : Reach b c) :
    Reach a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk⟩ := g
  exact ⟨n+k,by simp [zrun_append,hn,hk]⟩

def Unwind (a : Nat) : Prop :=
  ∀ l r, Reach (cfg 4 (true::l) (false::Z a (false::true::r)))
    (back 4 l (false::false::Z a (false::true::r)))

def Overflow (a : Nat) : Prop :=
  ∀ l r, Reach (cfg 4 l (true::I a (true::r)))
    (cfg 0 l (true::Z a (true::r)))

structure Bank (N : Nat) : Prop where
  unwind : ∀ a, a<N → Unwind a
  overflow : ∀ a, a<N → Overflow a

/-- B0/C1 scans a physical 01 pair and converts it to transient 10. -/
theorem scan (n : Nat) (l r : List Bool) :
    Reach (cfg 1 l (I n r)) (cfg 1 (J n l) r) := by
  induction n generalizing l with
  | zero => exact Reach.refl _
  | succ n ih =>
    have h : Reach (cfg 1 l (false::true::I n r))
        (cfg 1 (false::true::l) (I n r)) := ⟨2,rfl⟩
    simpa [I,J,pair] using h.trans (ih (false::true::l))

/-- Each unwind clears the next transient pair, increasing the restored
    zero prefix; all calls have widths less than N. -/
theorem unwindLoop {N : Nat} (B : Bank N) (k a : Nat) (hN : k+a ≤ N)
    (l r : List Bool) :
    Reach (back 4 (J k (true::l)) (Z a (false::true::r)))
      (cfg 4 l (true::Z (k+a) (false::true::r))) := by
  induction k generalizing a with
  | zero =>
    simpa [J,pair,back,cfg] using Reach.refl
      (cfg 4 l (true::Z a (false::true::r)))
  | succ k ih =>
    have h₁ := B.unwind a (by omega) (J k (true::l)) r
    have h₂ := ih (a+1) (by omega)
    have h := h₁.trans h₂
    have e : k+(a+1) = k+1+a := by omega
    rw [e] at h
    exact h

theorem incrementEntered {N : Nat} (B : Bank N) (k : Nat) (hk : k≤N)
    (l r : List Bool) :
    Reach (cfg 1 (true::l) (I k (false::false::r)))
      (cfg 4 l (true::Z k (false::true::r))) := by
  have h₁ := scan k (true::l) (false::false::r)
  have h₂ : Reach (cfg 1 (J k (true::l)) (false::false::r))
      (back 4 (J k (true::l)) (false::true::r)) := ⟨3,rfl⟩
  have h₃ := unwindLoop B k 0 (by omega) l r
  exact h₁.trans (h₂.trans h₃)

theorem increment {N : Nat} (B : Bank N) (k : Nat) (hk : k≤N)
    (l r : List Bool) :
    Reach (cfg 4 l (true::I k (false::false::r)))
      (cfg 4 l (true::Z k (false::true::r))) := by
  have h : Reach (cfg 4 l (true::I k (false::false::r)))
      (cfg 1 (true::l) (I k (false::false::r))) := ⟨1,rfl⟩
  exact h.trans (incrementEntered B k hk l r)

/-- Enumerate a fixed-width binary counter from zero to all ones, without
    inspecting its arbitrary more-significant suffix. -/
theorem countZero {N : Nat} (B : Bank N) (n : Nat) (hn : n≤N+1)
    (l r : List Bool) :
    Reach (cfg 4 l (true::Z n r)) (cfg 4 l (true::I n r)) := by
  induction n generalizing r with
  | zero => exact Reach.refl _
  | succ n ih =>
    have h₁ := ih (by omega) (false::false::r)
    have h₂ := increment B n (by omega) l r
    have h₃ := ih (by omega) (false::true::r)
    simpa [Z,I,pair] using h₁.trans (h₂.trans h₃)

/-- Enumerate n+1 digits starting at value one. -/
theorem countOne {N : Nat} (B : Bank N) (n : Nat) (hn : n≤N)
    (l r : List Bool) :
    Reach (cfg 4 l (true::false::true::Z n r))
      (cfg 4 l (true::I (n+1) r)) := by
  induction n generalizing r with
  | zero => exact Reach.refl _
  | succ n ih =>
    have h₁ := ih (by omega) (false::false::r)
    have h₂ := increment B (n+1) (by omega) l r
    have h₃ := countZero B (n+1) (by omega) l (false::true::r)
    simpa [Z,I,pair] using h₁.trans (h₂.trans h₃)

/-- During overflow the right suffix already contains j cleared pairs.
    Recount the smaller suffix, overflow it, and clear one more transient
    pair. Termination is structural in the remaining k pairs. -/
theorem overflowLoop {N : Nat} (B : Bank N) (k j : Nat)
    (hj : 1≤j) (hN : k+j≤N) (l r : List Bool) :
    Reach (back 0 (J k (true::l)) (Z j (true::r)))
      (cfg 0 l (true::Z (k+j) (true::r))) := by
  induction k generalizing j with
  | zero =>
    simpa [J,pair,back,cfg] using Reach.refl
      (cfg 0 l (true::Z j (true::r)))
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      have h₁ : Reach (back 0 (J (k+1) (true::l)) (Z (j+1) (true::r)))
          (cfg 4 (true::J k (true::l)) (true::false::true::Z j (true::r))) :=
        ⟨4,rfl⟩
      have h₂ := countOne B j (by omega) (true::J k (true::l)) (true::r)
      have h₃ := B.overflow (j+1) (by omega) (true::J k (true::l)) r
      have h₄ : Reach (cfg 0 (true::J k (true::l)) (true::Z (j+1) (true::r)))
          (back 0 (J k (true::l)) (Z (j+2) (true::r))) := ⟨2,rfl⟩
      have h₅ := ih (j+2) (by omega) (by omega)
      have e : k+(j+2) = k+1+(j+1) := by omega
      rw [e] at h₅
      exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

theorem overflowNext {N : Nat} (B : Bank N) : Overflow N := by
  intro l r
  cases N with
  | zero => exact ⟨2,rfl⟩
  | succ n =>
    have h₁ : Reach (cfg 4 l (true::I (n+1) (true::r)))
        (cfg 1 (true::l) (I (n+1) (true::r))) := ⟨1,rfl⟩
    have h₂ := scan (n+1) (true::l) (true::r)
    have h₃ : Reach (cfg 1 (J (n+1) (true::l)) (true::r))
        (back 0 (J n (true::l)) (Z 1 (true::r))) := ⟨5,rfl⟩
    have h₄ := overflowLoop B n 1 (by omega) (by omega) l r
    exact h₁.trans (h₂.trans (h₃.trans h₄))

theorem unwindNext {N : Nat} (B : Bank N) (o : Overflow N) : Unwind N := by
  intro l r
  cases N with
  | zero => exact ⟨6,rfl⟩
  | succ n =>
    have h₁ : Reach (cfg 4 (true::l) (false::Z (n+1) (false::true::r)))
        (cfg 4 (false::true::l) (true::false::true::Z n (true::r))) := by
      refine ⟨5,?_⟩
      change zrun machine 5 (cfg 4 (true::l) (false::false::false::Z n (false::true::r))) = _
      rw [z_push]
      rfl
    have h₂ := countOne B n (by omega) (false::true::l) (true::r)
    have h₃ := o (false::true::l) r
    have h₄ : Reach (cfg 0 (false::true::l) (true::Z (n+1) (true::r)))
        (back 4 l (false::false::false::Z (n+1) (true::r))) := ⟨3,rfl⟩
    simpa only [z_push] using h₁.trans (h₂.trans (h₃.trans h₄))

/-- Simultaneous strong induction, with overflow established before unwind
    at each new width. -/
theorem bank (N : Nat) : Bank N := by
  induction N with
  | zero => constructor <;> intros <;> omega
  | succ N ih =>
    have o := overflowNext ih
    have u := unwindNext ih o
    constructor
    · intro a ha
      by_cases h : a=N
      · subst a; exact u
      · exact ih.unwind a (by omega)
    · intro a ha
      by_cases h : a=N
      · subst a; exact o
      · exact ih.overflow a (by omega)

def checkpoint (n : Nat) : ZConfig := cfg 4 [] (true::I (n+1) [])

def padded (n : Nat) : ZConfig := cfg 4 [] (true::I (n+1) [false,false])

theorem bitAt_pad (w : List Bool) (i : Nat) :
    bitAt (w++[false,false]) i = bitAt w i := by
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem pad_rep (c : Config) (n : Nat) (h : ZRep c (checkpoint n)) :
    ZRep c (padded n) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  have e : true::I (n+1) [false,false] =
      (true::I (n+1) []) ++ [false,false] := by
    simpa [I] using congrArg (List.cons true)
      (pair_append false true (n+1) [] [false,false])
  change c.tape (c.head + (i : Int)) = bitAt (true::I (n+1) [false,false]) i
  rw [e,bitAt_pad]
  exact h.2.2 i

theorem grow (n : Nat) :
    ∃ t, 0<t ∧ zrun machine t (padded n) = some (checkpoint (n+1)) := by
  have h₁ := incrementEntered (bank (n+1)) (n+1) (by omega) [] []
  have h₂ := countZero (bank (n+1)) (n+1) (by omega) [] [false,true]
  have h : Reach (cfg 1 [true] (I (n+1) [false,false])) (checkpoint (n+1)) := by
    simpa [checkpoint,I,pair] using h₁.trans h₂
  obtain ⟨k,hk⟩ := h
  have he : zrun machine 1 (padded n) =
      some (cfg 1 [true] (I (n+1) [false,false])) := rfl
  exact ⟨1+k,by omega,by simp [zrun_append,he,hk]⟩

theorem initial : zrun machine 4 (cfg 0 [] []) = some (checkpoint 0) := rfl

theorem checkpoints (m : Machine) (hm : compatible machine m) :
    ∀ k, ∃ n c, k+1≤n ∧ run m n blank = some c ∧ ZRep c (checkpoint k) := by
  intro k
  induction k with
  | zero =>
    have hb : ZRep blank (cfg 0 [] []) := ⟨rfl,rep_blank⟩
    obtain ⟨c,hc,hr⟩ := zrun_sound machine m hm 4 hb initial
    exact ⟨4,c,by decide,hc,hr⟩
  | succ k ih =>
    obtain ⟨n,c,hn,hc,hr⟩ := ih
    obtain ⟨j,hj,hstep⟩ := grow k
    obtain ⟨d,hd,hrep⟩ := zrun_sound machine m hm j (pad_rep c k hr) hstep
    exact ⟨n+j,d,by omega,by simp [run_append,hc,hd],hrep⟩

theorem never (m : Machine) (hm : compatible machine m) : NeverHalts m := by
  intro k
  obtain ⟨n,c,hn,hc,_⟩ := checkpoints m hm k
  cases hk : run m k blank with
  | some d => rfl
  | none =>
    have he : n = k+(n-k) := by omega
    have hnone : run m n blank = none := by
      rw [he]
      exact run_none_add m blank k (n-k) hk
    simp [hc] at hnone

theorem cover : Cover NeverHalts machine := .leaf _ never

#print axioms bank
#print axioms grow
#print axioms cover
end BB6.Agent3C1Code5Nested
