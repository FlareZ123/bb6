import ExcursionCounterSource

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace BB6.Agent3C1Code9Sweep
open BB6Coverage BB6Coverage.FAR
open BB6.Agent3ExcursionCounter (ZConfig ZRep zstep zrun zrun_sound run_append)

def machine : PartialMachine := fromCodes [7,6,11,17,14,9,20,16,24,7,22,2]

def cfg (q : Fin 6) (l r : List Bool) : ZConfig := ⟨q,l,r⟩

def fill (b : Bool) : Nat → List Bool → List Bool
  | 0,r => r
  | n+1,r => b::fill b n r

@[simp] theorem fill_push (b : Bool) (n : Nat) (r : List Bool) :
    fill b n (b::r) = b::fill b n r := by
  induction n <;> simp [fill, *]

def pairs : Nat → List Bool → List Bool
  | 0,l => l
  | n+1,l => true::false::pairs n l

def alt : Nat → List Bool → List Bool
  | 0,l => l
  | n+1,l => false::true::alt n l

@[simp] theorem pairs_push (n : Nat) (l : List Bool) :
    pairs n (true::false::l) = true::false::pairs n l := by
  induction n <;> simp [pairs, *]

theorem pairs_head (n : Nat) : pairs n [true] = true::alt n [] := by
  induction n <;> simp [pairs,alt, *]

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

/-- B1/E1 scans two ones, writes 01, and returns to B. -/
theorem be_pairs (n : Nat) (l r : List Bool) :
    Reach (cfg 1 l (fill true (2*n) r)) (cfg 1 (pairs n l) r) := by
  induction n generalizing l with
  | zero => exact Reach.refl _
  | succ n ih =>
    have h : Reach (cfg 1 l (true::true::fill true (2*n) r))
        (cfg 1 (true::false::l) (fill true (2*n) r)) := ⟨2,rfl⟩
    simpa [Nat.mul_succ,fill,pairs] using h.trans (ih (true::false::l))

/-- C1 erases a finite unary run. -/
theorem cscan (n : Nat) (l r : List Bool) :
    Reach (cfg 2 l (fill true n r)) (cfg 2 (fill false n l) r) := by
  induction n generalizing l with
  | zero => exact Reach.refl _
  | succ n ih =>
    have h : Reach (cfg 2 l (true::fill true n r))
        (cfg 2 (false::l) (fill true n r)) := ⟨1,rfl⟩
    simpa [fill] using h.trans (ih (false::l))

/-- F0 restores the erased zeros, stopping at the one sentinel. -/
theorem fscan (n : Nat) (l r : List Bool) :
    Reach (cfg 5 (fill false n (true::l)) (false::r))
      (cfg 5 l (true::fill true (n+1) r)) := by
  induction n generalizing r with
  | zero => exact ⟨1,rfl⟩
  | succ n ih =>
    have h : Reach (cfg 5 (false::fill false n (true::l)) (false::r))
        (cfg 5 (fill false n (true::l)) (false::true::r)) := ⟨1,rfl⟩
    simpa [fill] using h.trans (ih (true::r))

/-- C scans n+2 ones, moves the delimiter left by one and exits left
    across the sentinel. The suffix can be explicit or implicit blank. -/
theorem sweep (n : Nat) (l r : List Bool) (h0 : r.headD false = false) :
    Reach (cfg 2 (true::l) (fill true (n+2) r))
      (cfg 0 l.tail (l.headD false::fill true (n+2) (false::true::r.tail))) := by
  have h₁ := cscan (n+2) (true::l) r
  have h₂ : Reach (cfg 2 (fill false (n+2) (true::l)) r)
        (cfg 5 (fill false n (true::l)) (false::false::true::r.tail)) := by
    refine ⟨2,?_⟩
    cases r with
    | nil => rfl
    | cons b r =>
      cases b
      · rfl
      · simp at h0
  have h₃ := fscan n l (false::true::r.tail)
  have h₄ : Reach (cfg 5 l (true::fill true (n+1) (false::true::r.tail)))
      (cfg 0 l.tail (l.headD false::fill true (n+2) (false::true::r.tail))) := ⟨1,rfl⟩
  exact h₁.trans (h₂.trans (h₃.trans h₄))

def stage (k m r : Nat) : ZConfig :=
  cfg 0 (alt k []) (fill true (m+2) (false::fill true r []))

/-- The A/B sentinel preparation followed by C/D/F sweep consumes
    one pair from the alternating left prefix. -/
theorem inner (k m r : Nat) :
    Reach (stage (k+1) m r) (stage k (m+1) (r+1)) := by
  have h₁ : Reach (stage (k+1) m r)
      (cfg 2 (true::true::alt k []) (fill true (m+2) (false::fill true r []))) :=
    ⟨2,rfl⟩
  have h₂ := sweep m (true::alt k []) (false::fill true r []) rfl
  exact h₁.trans h₂

theorem iterate (k m r : Nat) :
    Reach (stage k m r) (stage 0 (m+k) (r+k)) := by
  induction k generalizing m r with
  | zero => exact Reach.refl _
  | succ k ih =>
    have h := (inner k m r).trans (ih (m+1) (r+1))
    have hm : m+1+k = m+(k+1) := by omega
    have hr : r+1+k = r+(k+1) := by omega
    rw [hm,hr] at h
    exact h

/-- The last sweep crosses the blank left boundary and grows the family. -/
theorem finish (m r : Nat) :
    Reach (stage 0 m r)
      (cfg 0 [] (false::fill true (m+2) (false::fill true (r+1) []))) := by
  have h₁ : Reach (stage 0 m r)
      (cfg 2 [true] (fill true (m+2) (false::fill true r []))) := ⟨2,rfl⟩
  have h₂ := sweep m [] (false::fill true r []) rfl
  exact h₁.trans h₂

/-- Index n represents paper checkpoint S(n+1). -/
def checkpoint (n : Nat) : ZConfig :=
  cfg 0 [] (false::fill true (2*(n+1)) (false::fill true (n+2) []))

def entered (n : Nat) : ZConfig :=
  cfg 1 [true] (fill true (2*(n+1)) (false::fill true (n+2) []))

theorem enter (n : Nat) : zrun machine 1 (checkpoint n) = some (entered n) := rfl

theorem setup (n : Nat) :
    Reach (entered n) (stage (n+1) (n+1) 1) := by
  have h₁ := be_pairs (n+1) [true] (false::fill true (n+2) [])
  have h₂ : Reach (cfg 1 (pairs (n+1) [true]) (false::fill true (n+2) []))
      (cfg 2 (true::pairs (n+1) [true]) (fill true (n+2) [])) := ⟨1,rfl⟩
  have h₃ := sweep n (pairs (n+1) [true]) [] rfl
  have h₄ := h₁.trans (h₂.trans h₃)
  rw [pairs_head] at h₄
  exact h₄

theorem return_from_entered (n : Nat) :
    Reach (entered n) (checkpoint (n+1)) := by
  have h₁ := setup n
  have h₂ := iterate (n+1) (n+1) 1
  have h₃ := finish (n+1+(n+1)) (1+(n+1))
  have h := h₁.trans (h₂.trans h₃)
  have hm : n+1+(n+1)+2 = 2*(n+1+1) := by omega
  have hr : 1+(n+1)+1 = n+1+2 := by omega
  rw [hm,hr] at h
  exact h

theorem grow (n : Nat) :
    ∃ t, 0<t ∧ zrun machine t (checkpoint n) = some (checkpoint (n+1)) := by
  obtain ⟨k,hk⟩ := return_from_entered n
  exact ⟨1+k,by omega,by simp [zrun_append,enter,hk]⟩

theorem initial : zrun machine 18 (cfg 0 [] []) = some (checkpoint 0) := rfl

theorem checkpoints (m : Machine) (hm : compatible machine m) :
    ∀ k, ∃ n c, k+1 ≤ n ∧ run m n blank = some c ∧ ZRep c (checkpoint k) := by
  intro k
  induction k with
  | zero =>
    have hb : ZRep blank (cfg 0 [] []) := ⟨rfl,rep_blank⟩
    obtain ⟨c,hc,hr⟩ := zrun_sound machine m hm 18 hb initial
    exact ⟨18,c,by decide,hc,hr⟩
  | succ k ih =>
    obtain ⟨n,c,hn,hc,hr⟩ := ih
    obtain ⟨j,hj,hstep⟩ := grow k
    obtain ⟨d,hd,hrep⟩ := zrun_sound machine m hm j hr hstep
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

#print axioms grow
#print axioms checkpoints
#print axioms cover
end BB6.Agent3C1Code9Sweep
