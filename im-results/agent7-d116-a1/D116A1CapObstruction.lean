import D116A1Cap
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent7D116A1CapObstruction
open BB6.Agent7D116A1RunTokens BB6.Agent7D116A1Cap

local instance (G : List Nat) : Decidable (RightGood G) := by unfold RightGood; infer_instance
local instance (K d b c : Nat) : Decidable (Dec K d b c) := by unfold Dec; infer_instance

/-- The selected successor carries a proof of the actual capped rule. -/
def choose (K i : Nat) (t : Tokens) : Option {u // CStep K t u} :=
  match t with
  | ⟨.A,L,[]⟩ => some ⟨_,.aend L⟩
  | ⟨.A,_,0::_⟩ => none
  | ⟨.A,L,[1]⟩ => some ⟨_,.a1end L⟩
  | ⟨.A,L,[1,0]⟩ => some ⟨_,.a10end L⟩
  | ⟨.A,L,1::0::k::G⟩ => some ⟨_,.a10 k L G⟩
  | ⟨.A,L,1::1::G⟩ => if h : RightGood G then some ⟨_,.a11 L G h⟩ else none
  | ⟨.A,L,1::2::G⟩ => some ⟨_,.a12 L G⟩
  | ⟨.A,L,1::3::G⟩ => if h : RightGood G then some ⟨_,.a13 L G h⟩ else none
  | ⟨.A,L,1::(k+4)::G⟩ =>
    if h : Dec K 1 (k+4) (k+3+i) then some ⟨_,.a1large _ _ L G (by omega) h⟩ else none
  | ⟨.A,L,2::G⟩ => some ⟨_,.a2 L G⟩
  | ⟨.A,L,3::G⟩ => if h : RightGood G then some ⟨_,.a3 L G h⟩ else none
  | ⟨.A,L,(k+4)::G⟩ =>
    if h : Dec K 2 (k+4) (k+2+i) then some ⟨_,.alarge _ _ L G (by omega) h⟩ else none
  | ⟨.E,[],G⟩ => some ⟨_,.eEnd G⟩
  | ⟨.E,0::_,_⟩ => none
  | ⟨.E,1::L,G⟩ => if h : RightGood G then some ⟨_,.e1 L G h⟩ else none
  | ⟨.E,2::L,G⟩ => some ⟨_,.e2 L G⟩
  | ⟨.E,(k+3)::L,G⟩ => if h : RightGood G then some ⟨_,.eLarge _ L G (by omega) h⟩ else none

def next (K i : Nat) (t : Tokens) : Option Tokens := (choose K i t).map Subtype.val

theorem next_sound {K i : Nat} {t u : Tokens} (h : next K i t = some u) : CStep K t u := by
  unfold next at h
  cases e : choose K i t with
  | none => simp [e] at h
  | some v => simp [e] at h; rw [← h]; exact v.property

def choiceAt (exceptions : List (Nat × Nat)) (j : Nat) : Nat :=
  ((exceptions.find? (fun p => p.1 == j)).map Prod.snd).getD 0

def run (K : Nat) (exceptions : List (Nat × Nat)) : Nat → Nat → Tokens → Option Tokens
  | 0,_,t => some t
  | steps+1,j,t => (next K (choiceAt exceptions j) t).bind (run K exceptions steps (j+1))

theorem run_closed {K : Nat} (I : Tokens → Prop)
    (closed : ∀ t u, I t → CStep K t u → I u) (exc : List (Nat × Nat))
    (steps j : Nat) (t u : Tokens) (ht : I t) (h : run K exc steps j t = some u) : I u := by
  induction steps generalizing j t with
  | zero => simp [run] at h; simpa [← h] using ht
  | succ k ih =>
    simp only [run] at h
    cases e : next K (choiceAt exc j) t with
    | none => simp [e] at h
    | some v => exact ih (j+1) v (closed t v ht (next_sound e)) (by simpa [e] using h)

def dead110 : Tokens → Bool
  | ⟨.A,_,1::1::0::_⟩ => true
  | _ => false

theorem dead110_guard {t : Tokens} (h : dead110 t = true) : ¬ Guard t := by
  rcases t with ⟨m,L,R⟩
  cases m with
  | E => simp [dead110] at h
  | A =>
    unfold dead110 at h
    split at h
    · rename_i L' G
      cases G
      simp [Guard,AGuard,RightGood]
    · contradiction

theorem obstruction (K steps : Nat) (exc : List (Nat × Nat))
    (h : (run K exc steps 0 seed).map dead110 = some true) :
    ¬ ∃ I : Tokens → Prop, I seed ∧
      (∀ t, I t → ∃ u, CStep K t u) ∧
      (∀ t u, I t → CStep K t u → I u) := by
  rintro ⟨I,hs,ht,hc⟩
  cases e : run K exc steps 0 seed with
  | none => simp [e] at h
  | some t =>
    have hd : dead110 t = true := by simpa [e] using h
    have hi := run_closed I hc exc steps 0 seed t hs e
    obtain ⟨u,hu⟩ := ht t hi
    exact dead110_guard hd (cstep_guard hu)

def ex4 : List (Nat × Nat) := [(22,2),(29,2),(37,1),(51,1),(62,1),(81,2),(89,1),(114,1),(115,2)]
def ex5 : List (Nat × Nat) := [(77,1),(78,2),(82,2),(91,1),(92,2),(96,2),(145,1),(146,1),(196,1),(524,2),(673,1)]
def ex6 : List (Nat × Nat) := [(2647,2),(2879,1),(2880,2),(2884,2),(3340,1),(3341,1),(4629,2),(4727,1),(5158,2),(5173,2),(5356,1),(5357,2),(5361,1),(6328,1)]

theorem cap4_impossible : ¬ ∃ I : Tokens → Prop, I seed ∧ (∀ t, I t → ∃ u, CStep 4 t u) ∧ (∀ t u, I t → CStep 4 t u → I u) :=
  obstruction 4 138 ex4 (by decide)
theorem cap5_impossible : ¬ ∃ I : Tokens → Prop, I seed ∧ (∀ t, I t → ∃ u, CStep 5 t u) ∧ (∀ t u, I t → CStep 5 t u → I u) :=
  obstruction 5 727 ex5 (by decide)
theorem cap6_impossible : ¬ ∃ I : Tokens → Prop, I seed ∧ (∀ t, I t → ∃ u, CStep 6 t u) ∧ (∀ t u, I t → CStep 6 t u → I u) :=
  obstruction 6 6752 ex6 (by decide)

#print axioms cap4_impossible
#print axioms cap5_impossible
#print axioms cap6_impossible
end BB6.Agent7D116A1CapObstruction
