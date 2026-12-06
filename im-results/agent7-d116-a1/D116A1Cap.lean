import D116A1RunTokens
set_option maxHeartbeats 0
namespace BB6.Agent7D116A1Cap
open BB6.Agent7D116A1RunTokens
open BB6Coverage

def clip (K n : Nat) := min n K
def clipW (K : Nat) (W : List Nat) := W.map (clip K)
def clipT (K : Nat) (t : Tokens) : Tokens :=
  ⟨t.mode,clipW K t.l,clipW K t.r⟩
def cbump (K : Nat) : List Nat → List Nat
  | [] => [1,1]
  | n::L => 1::clip K (n+1)::L

theorem clip_small {K n : Nat} (h : n≤K) : clip K n=n := Nat.min_eq_left h
theorem clip_lower {K n a : Nat} (hk : a≤K) (hn : a≤n) : a≤clip K n := by
  simp [clip, Nat.le_min, hk, hn]
theorem clip_bound (K n : Nat) : clip K n ≤ K := Nat.min_le_right _ _
theorem clip_inc (K n d : Nat) : clip K (clip K n+d)=clip K (n+d) := by
  by_cases h : n≤K
  · rw [clip_small h]
  · have hn : clip K n=K := Nat.min_eq_right (by omega)
    rw [hn]
    unfold clip
    rw [Nat.min_eq_right (by omega : K≤K+d), Nat.min_eq_right (by omega : K≤n+d)]
theorem clip_zero_iff {K n : Nat} (hk : 0<K) : clip K n=0 ↔ n=0 := by
  unfold clip
  simp only [Nat.min_def]
  split <;> omega
theorem clip_good {K : Nat} (hk : 0<K) (G : List Nat) :
    RightGood (clipW K G) ↔ RightGood G := by
  cases G with
  | nil => simp [RightGood,clipW]
  | cons n G => simp [RightGood,clipW,clip_zero_iff hk]
theorem clip_bump {K : Nat} (hk : 4≤K) (L : List Nat) :
    clipW K (bump L)=cbump K (clipW K L) := by
  cases L with
  | nil => simp [bump,cbump,clipW,clip_small (by omega : 1≤K)]
  | cons n L =>
    simp [bump,cbump,clipW,clip_small (by omega : 1≤K),clip_inc]

/-- Relation on clipped values for subtraction by a fixed small integer.
The boundary class K represents all n ≥ K, not just n=K. -/
def Dec (K d b c : Nat) : Prop :=
  (b<K ∧ c=b-d) ∨ (b=K ∧ K-d≤c ∧ c≤K)

theorem clip_dec (K d n : Nat) : Dec K d (clip K n) (clip K (n-d)) := by
  unfold Dec clip
  simp only [Nat.min_def]
  split <;> split <;> omega

/-- Finite rule scheme for the clipped run-token semantics.
When input tokens are ≤ K, all outputs are ≤ K for K ≥ 4. -/
inductive CStep (K : Nat) : Tokens → Tokens → Prop
  | a3 (L G : List Nat) (hg : RightGood G) :
      CStep K ⟨.A,L,3::G⟩ ⟨.A,3::L,G⟩
  | a11 (L G : List Nat) (hg : RightGood G) :
      CStep K ⟨.A,L,1::1::G⟩ ⟨.A,3::L,G⟩
  | a13 (L G : List Nat) (hg : RightGood G) :
      CStep K ⟨.A,L,1::3::G⟩ ⟨.A,1::3::L,G⟩
  | a12 (L G : List Nat) :
      CStep K ⟨.A,L,1::2::G⟩ ⟨.A,cbump K L,1::G⟩
  | a1large (b c : Nat) (L G : List Nat) (hb : 4≤b) (hc : Dec K 1 b c) :
      CStep K ⟨.A,L,1::b::G⟩ ⟨.A,cbump K L,c::G⟩
  | a1end (L : List Nat) :
      CStep K ⟨.A,L,[1]⟩ ⟨.A,cbump K L,[]⟩
  | a2 (L G : List Nat) :
      CStep K ⟨.A,L,2::G⟩ ⟨.E,L,1::0::G⟩
  | alarge (b c : Nat) (L G : List Nat) (hb : 4≤b) (hc : Dec K 2 b c) :
      CStep K ⟨.A,L,b::G⟩ ⟨.E,L,1::c::G⟩
  | aend (L : List Nat) :
      CStep K ⟨.A,L,[]⟩ ⟨.E,L,[1]⟩
  | a10 (k : Nat) (L G : List Nat) :
      CStep K ⟨.A,L,1::0::k::G⟩ ⟨.E,L,clip K (k+3)::G⟩
  | a10end (L : List Nat) :
      CStep K ⟨.A,L,[1,0]⟩ ⟨.E,L,[]⟩
  | e1 (L G : List Nat) (hg : RightGood G) :
      CStep K ⟨.E,1::L,G⟩ ⟨.E,L,1::G⟩
  | e2 (L G : List Nat) :
      CStep K ⟨.E,2::L,G⟩ ⟨.A,cbump K L,G⟩
  | eLarge (k : Nat) (L G : List Nat) (hk : 3≤k) (hg : RightGood G) :
      CStep K ⟨.E,k::L,G⟩ ⟨.E,L,k::G⟩
  | eEnd (G : List Nat) :
      CStep K ⟨.E,[],G⟩ ⟨.A,[1],G⟩

theorem clip_step {K : Nat} (hk : 4≤K) {x y : Tokens} (h : Step x y) :
    CStep K (clipT K x) (clipT K y) := by
  have h0 : clip K 0=0 := clip_small (by omega)
  have h1 : clip K 1=1 := clip_small (by omega)
  have h2 : clip K 2=2 := clip_small (by omega)
  have h3 : clip K 3=3 := clip_small (by omega)
  cases h with
  | a3 L G hg =>
    simpa [clipT,clipW,h3] using CStep.a3 (K:=K) (clipW K L) (clipW K G) ((clip_good (by omega) G).2 hg)
  | a11 L G hg =>
    simpa [clipT,clipW,h1,h3] using CStep.a11 (K:=K) (clipW K L) (clipW K G) ((clip_good (by omega) G).2 hg)
  | a13 L G hg =>
    simpa [clipT,clipW,h1,h3] using CStep.a13 (K:=K) (clipW K L) (clipW K G) ((clip_good (by omega) G).2 hg)
  | a12 L G =>
    simp only [clipT]
    rw [clip_bump hk L]
    simpa [clipW,h1,h2] using CStep.a12 (K:=K) (clipW K L) (clipW K G)
  | a1large k L G =>
    have hd : Dec K 1 (clip K (k+4)) (clip K (k+3)) := by
      simpa only [show k+4-1=k+3 by omega] using clip_dec K 1 (k+4)
    have hl : 4≤clip K (k+4) := clip_lower hk (by omega)
    simp only [clipT]
    rw [clip_bump hk L]
    simpa [clipW,h1] using
      CStep.a1large (K:=K) _ _ (clipW K L) (clipW K G) hl hd
  | a1end L =>
    simp only [clipT]
    rw [clip_bump hk L]
    simpa [clipW,h1] using CStep.a1end (K:=K) (clipW K L)
  | a2 L G => simpa [clipT,clipW,h0,h1,h2] using CStep.a2 (K:=K) (clipW K L) (clipW K G)
  | alarge k L G =>
    have hd : Dec K 2 (clip K (k+4)) (clip K (k+2)) := by
      simpa only [show k+4-2=k+2 by omega] using clip_dec K 2 (k+4)
    have hl : 4≤clip K (k+4) := clip_lower hk (by omega)
    simpa [clipT,clipW,h1] using CStep.alarge (K:=K) _ _ (clipW K L) (clipW K G) hl hd
  | aend L => simpa [clipT,clipW,h1] using CStep.aend (K:=K) (clipW K L)
  | a10 k L G =>
    simpa [clipT,clipW,h0,h1,clip_inc] using CStep.a10 (K:=K) (clip K k) (clipW K L) (clipW K G)
  | a10end L => simpa [clipT,clipW,h0,h1] using CStep.a10end (K:=K) (clipW K L)
  | e1 L G hg =>
    simpa [clipT,clipW,h1] using CStep.e1 (K:=K) (clipW K L) (clipW K G) ((clip_good (by omega) G).2 hg)
  | e2 L G =>
    simp only [clipT]
    rw [clip_bump hk L]
    simpa [clipW,h2] using CStep.e2 (K:=K) (clipW K L) (clipW K G)
  | eLarge k L G hg =>
    have hl : 3≤clip K (k+3) := clip_lower (by omega) (by omega)
    simpa [clipT,clipW] using CStep.eLarge (K:=K) _ (clipW K L) (clipW K G) hl ((clip_good (by omega) G).2 hg)
  | eEnd G => simpa [clipT,clipW,h1] using CStep.eEnd (K:=K) (clipW K G)

def AGuard (G : List Nat) : Prop :=
  RightGood G ∧ (G.head? = some 3 → RightGood G.tail) ∧
    (G.head? = some 1 ∧ (G.tail.head? = some 1 ∨ G.tail.head? = some 3) →
      RightGood G.tail.tail)
def EGuard (L G : List Nat) : Prop :=
  RightGood L ∧ (L ≠ [] ∧ L.head? ≠ some 2 → RightGood G)
def Guard (t : Tokens) : Prop :=
  match t.mode with
  | .A => AGuard t.r
  | .E => EGuard t.l t.r

theorem clip_eq_small {K n a : Nat} (ha : a<K) : clip K n=a ↔ n=a := by
  unfold clip
  simp only [Nat.min_def]
  split <;> omega
theorem clip_head {K a : Nat} (ha : a<K) (W : List Nat) :
    (clipW K W).head?=some a ↔ W.head?=some a := by
  cases W <;> simp [clipW,clip_eq_small ha]
theorem clip_tail (K : Nat) (W : List Nat) :
    (clipW K W).tail=clipW K W.tail := by
  cases W <;> rfl
theorem clip_nil (K : Nat) (W : List Nat) :
    clipW K W=[] ↔ W=[] := by
  cases W <;> simp [clipW]
theorem clip_guard {K : Nat} (hk : 4≤K) (t : Tokens) :
    Guard (clipT K t) ↔ Guard t := by
  have h1 : 1<K := by omega
  have h2 : 2<K := by omega
  have h3 : 3<K := by omega
  cases t with
  | mk m L G =>
    cases m <;>
      simp [Guard,AGuard,EGuard,clipT,clip_good (by omega : 0<K),clip_head h1,
        clip_head h2,clip_head h3,clip_tail,clip_nil]

theorem cstep_guard {K : Nat} {t u : Tokens} (h : CStep K t u) : Guard t := by
  cases h with
  | a3 L G hg => simp [Guard,AGuard,RightGood] at *; exact hg
  | a11 L G hg => simp [Guard,AGuard,RightGood] at *; exact hg
  | a13 L G hg => simp [Guard,AGuard,RightGood] at *; exact hg
  | a12 L G => simp [Guard,AGuard,RightGood]
  | a1large b c L G hb hc =>
    have h1 : b≠1 := by omega
    have h3 : b≠3 := by omega
    simp [Guard,AGuard,RightGood,h1,h3]
  | a1end L => simp [Guard,AGuard,RightGood]
  | a2 L G => simp [Guard,AGuard,RightGood]
  | alarge b c L G hb hc =>
    have h0 : b≠0 := by omega
    have h1 : b≠1 := by omega
    have h3 : b≠3 := by omega
    simp [Guard,AGuard,RightGood,h0,h1,h3]
  | aend L => simp [Guard,AGuard,RightGood]
  | a10 k L G => simp [Guard,AGuard,RightGood]
  | a10end L => simp [Guard,AGuard,RightGood]
  | e1 L G hg => simpa [Guard,EGuard,RightGood] using hg
  | e2 L G => simp [Guard,EGuard,RightGood]
  | eLarge k L G hk hg =>
    have h0 : k≠0 := by omega
    have h2 : k≠2 := by omega
    simpa [Guard,EGuard,RightGood,h0,h2] using hg
  | eEnd G => simp [Guard,EGuard,RightGood]

theorem guard_step (t : Tokens) (h : Guard t) : ∃ u, Step t u := by
  cases t with
  | mk m L G =>
    cases m with
    | A =>
      cases G with
      | nil => exact ⟨_,Step.aend L⟩
      | cons a G =>
        cases a with
        | zero => simp [Guard,AGuard,RightGood] at h
        | succ a =>
          cases a with
          | zero =>
            cases G with
            | nil => exact ⟨_,Step.a1end L⟩
            | cons b G =>
              cases b with
              | zero =>
                cases G with
                | nil => exact ⟨_,Step.a10end L⟩
                | cons k G => exact ⟨_,Step.a10 k L G⟩
              | succ b =>
                cases b with
                | zero =>
                  have hg : RightGood G := by simpa [Guard,AGuard,RightGood] using h
                  exact ⟨_,Step.a11 L G hg⟩
                | succ b =>
                  cases b with
                  | zero => exact ⟨_,Step.a12 L G⟩
                  | succ b =>
                    cases b with
                    | zero =>
                      have hg : RightGood G := by simpa [Guard,AGuard,RightGood] using h
                      exact ⟨_,Step.a13 L G hg⟩
                    | succ k => exact ⟨_,Step.a1large k L G⟩
          | succ a =>
            cases a with
            | zero => exact ⟨_,Step.a2 L G⟩
            | succ a =>
              cases a with
              | zero =>
                have hg : RightGood G := by simpa [Guard,AGuard,RightGood] using h
                exact ⟨_,Step.a3 L G hg⟩
              | succ k => exact ⟨_,Step.alarge k L G⟩
    | E =>
      cases L with
      | nil => exact ⟨_,Step.eEnd G⟩
      | cons a L =>
        cases a with
        | zero => simp [Guard,EGuard,RightGood] at h
        | succ a =>
          cases a with
          | zero =>
            have hg : RightGood G := by simpa [Guard,EGuard,RightGood] using h
            exact ⟨_,Step.e1 L G hg⟩
          | succ a =>
            cases a with
            | zero => exact ⟨_,Step.e2 L G⟩
            | succ k =>
              have hg : RightGood G := by simpa [Guard,EGuard,RightGood] using h
              exact ⟨_,Step.eLarge k L G hg⟩

/-- A clipped successor can exist only when a genuine guarded successor exists. -/
theorem cap_total {K : Nat} (hk : 4≤K) {t u : Tokens}
    (h : CStep K (clipT K t) u) : ∃ v, Step t v :=
  guard_step t ((clip_guard hk t).1 (cstep_guard h))

/-- Nondeterminism of the boundary class requires universal closure,
not merely existence of a safe abstract successor. -/
theorem liftInvariant {K : Nat} (hk : 4≤K) (I : Tokens → Prop)
    (total : ∀ t, I t → ∃ u, CStep K t u)
    (closed : ∀ t u, I t → CStep K t u → I u) :
    ∀ t, I (clipT K t) → ∃ u, I (clipT K u) ∧ Step t u := by
  intro t ht
  obtain ⟨v,hv⟩ := total _ ht
  obtain ⟨u,hu⟩ := cap_total hk hv
  exact ⟨u,closed _ _ ht (clip_step hk hu),hu⟩

/-- The finite-alphabet certificate need not bound either stack length or any
concrete token value. This is a conditional theorem, not a closed certificate. -/
theorem capped_never {K : Nat} (hk : 4≤K) (I : Tokens → Prop)
    (h0 : I seed)
    (total : ∀ t, I t → ∃ u, CStep K t u)
    (closed : ∀ t u, I t → CStep K t u → I u)
    (m : Machine) (hm : compatible table m) : NeverHalts m :=
  conditional_never (fun t => I (clipT K t)) h0 (liftInvariant hk I total closed) m hm

#print axioms clip_step
#print axioms cap_total
#print axioms liftInvariant
#print axioms capped_never
end BB6.Agent7D116A1Cap
