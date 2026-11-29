import Std
namespace F368.BoundedExcursion

abbrev Rule (S : Type) := S → Bool → Option (S × List Bool)

def cleanOK {S : Type} [BEq S] (C : List S) (T : Rule S) (s : S) : Bool :=
  (T s false).any fun x => C.contains x.1

def checkRow {S : Type} [BEq S] (C : List S) (T : Rule S) : Nat → S → Bool
  | 0,s => cleanOK C T s
  | n+1,s => cleanOK C T s &&
      (T s true).any (fun x => x.2.all (! ·) && checkRow C T n x.1)

def RowSafe {S : Type} (C : List S) (T : Rule S) : Nat → S → Prop
  | 0,s => ∃ t v, T s false = some (t,v) ∧ t ∈ C
  | n+1,s => (∃ t v, T s false = some (t,v) ∧ t ∈ C) ∧
      ∃ t v, T s true = some (t,v) ∧ (∀ b ∈ v, b = false) ∧ RowSafe C T n t

theorem cleanOK_sound {S : Type} [BEq S] [LawfulBEq S] (C : List S) (T : Rule S) (s : S)
    (h : cleanOK C T s = true) : ∃ t v, T s false = some (t,v) ∧ t ∈ C := by
  cases h' : T s false with
  | none => simp [cleanOK,h'] at h
  | some x =>
    rcases x with ⟨t,v⟩
    exact ⟨t,v,rfl,by simpa [cleanOK,h'] using h⟩

theorem checkRow_sound {S : Type} [BEq S] [LawfulBEq S] (C : List S) (T : Rule S)
    (n : Nat) (s : S) (h : checkRow C T n s = true) : RowSafe C T n s := by
  induction n generalizing s with
  | zero => exact cleanOK_sound C T s h
  | succ n ih =>
    simp only [checkRow,Bool.and_eq_true] at h
    refine ⟨cleanOK_sound C T s h.1,?_⟩
    cases h' : T s true with
    | none => simp [h'] at h
    | some x =>
      rcases x with ⟨t,v⟩
      have hh := h.2
      simp only [h',Option.any_some,Bool.and_eq_true,List.all_eq_true] at hh
      refine ⟨t,v,rfl,?_,ih t hh.2⟩
      intro b hb
      have := hh.1 b hb
      simpa using this

theorem RowSafe.clean {S : Type} {C : List S} {T : Rule S} {n : Nat} {s : S}
    (h : RowSafe C T n s) : ∃ t v, T s false = some (t,v) ∧ t ∈ C := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

def Invariant {S : Type} (C : List S) (T : Rule S) (K : Nat) (s : S) (r : Nat) : Prop :=
  r ≤ K ∧ RowSafe C T (K-r) s

theorem init {S : Type} {C : List S} {T : Rule S} {K : Nat} {s : S}
    (H : ∀ t ∈ C, RowSafe C T K t) (h : s ∈ C) : Invariant C T K s 0 := by
  exact ⟨Nat.zero_le _,by simpa using H s h⟩

theorem step {S : Type} {C : List S} {T : Rule S} {K : Nat}
    (H : ∀ t ∈ C, RowSafe C T K t) {s : S} {r : Nat}
    (h : Invariant C T K s r) (p : Bool) (hp : p = true → r < K) :
    ∃ t v, T s p = some (t,v) ∧ Invariant C T K t (if p then r+1 else 0) ∧
       (p = true → ∀ b ∈ v, b = false) := by
  cases p with
  | false =>
    obtain ⟨t,v,ht,hm⟩ := h.2.clean
    exact ⟨t,v,ht,init H hm,by simp⟩
  | true =>
    have hr := hp rfl
    have he : K-r = (K-(r+1))+1 := by omega
    have hh := h.2
    rw [he] at hh
    obtain ⟨t,v,ht,hv,hnext⟩ := hh.2
    exact ⟨t,v,ht,⟨by simpa using (Nat.succ_le_of_lt hr),hnext⟩,fun _ => hv⟩

def Allowed (K : Nat) : Nat → List Bool → Prop
  | _,[] => True
  | r,p::ps => (p = true → r < K) ∧ Allowed K (if p then r+1 else 0) ps

def runTrace {S : Type} (T : Rule S) : S → List Bool → Option S
  | s,[] => some s
  | s,p::ps => (T s p).bind fun x => runTrace T x.1 ps

theorem allowed_succeeds {S : Type} {C : List S} {T : Rule S} {K : Nat}
    (H : ∀ t ∈ C, RowSafe C T K t) (ps : List Bool) (s : S) (r : Nat)
    (h : Invariant C T K s r) (ha : Allowed K r ps) : ∃ t, runTrace T s ps = some t := by
  induction ps generalizing s r with
  | nil => exact ⟨s,rfl⟩
  | cons p ps ih =>
    obtain ⟨t,v,ht,hs,_⟩ := step H h p ha.1
    obtain ⟨u,hu⟩ := ih t _ hs ha.2
    exact ⟨u,by simp [runTrace,ht,hu]⟩

#print axioms checkRow_sound
#print axioms step
#print axioms allowed_succeeds
end F368.BoundedExcursion
