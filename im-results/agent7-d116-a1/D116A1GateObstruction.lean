import D116A1Gate
import D116A1CapObstruction
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent7D116A1GateObstruction
open BB6.Agent7D116A1RunTokens BB6.Agent7D116A1Cap BB6.Agent7D116A1Gate

local instance (G : List Nat) : Decidable (RightGood G) := by unfold RightGood; infer_instance

/-- Exact guarded successor, never clipping any natural number. -/
def choose (t : Tokens) : Option {u // Step t u} :=
  match t with
  | ⟨.A,L,[]⟩ => some ⟨_,.aend L⟩
  | ⟨.A,_,0::_⟩ => none
  | ⟨.A,L,[1]⟩ => some ⟨_,.a1end L⟩
  | ⟨.A,L,[1,0]⟩ => some ⟨_,.a10end L⟩
  | ⟨.A,L,1::0::k::G⟩ => some ⟨_,.a10 k L G⟩
  | ⟨.A,L,1::1::G⟩ => if h : RightGood G then some ⟨_,.a11 L G h⟩ else none
  | ⟨.A,L,1::2::G⟩ => some ⟨_,.a12 L G⟩
  | ⟨.A,L,1::3::G⟩ => if h : RightGood G then some ⟨_,.a13 L G h⟩ else none
  | ⟨.A,L,1::(k+4)::G⟩ => some ⟨_,.a1large k L G⟩
  | ⟨.A,L,2::G⟩ => some ⟨_,.a2 L G⟩
  | ⟨.A,L,3::G⟩ => if h : RightGood G then some ⟨_,.a3 L G h⟩ else none
  | ⟨.A,L,(k+4)::G⟩ => some ⟨_,.alarge k L G⟩
  | ⟨.E,[],G⟩ => some ⟨_,.eEnd G⟩
  | ⟨.E,0::_,_⟩ => none
  | ⟨.E,1::L,G⟩ => if h : RightGood G then some ⟨_,.e1 L G h⟩ else none
  | ⟨.E,2::L,G⟩ => some ⟨_,.e2 L G⟩
  | ⟨.E,(k+3)::L,G⟩ => if h : RightGood G then some ⟨_,.eLarge k L G h⟩ else none

def next (t : Tokens) : Option Tokens := (choose t).map Subtype.val
theorem next_sound {t u : Tokens} (h : next t = some u) : Step t u := by
  unfold next at h
  cases e : choose t with
  | none => simp [e] at h
  | some v => simp [e] at h; rw [← h]; exact v.property

def g1 : Tokens → Bool
  | ⟨.A,_,4::1::0::_⟩ => true
  | _ => false

def runAvoid : Nat → Tokens → Option Tokens
  | 0,t => if g1 t then none else some t
  | n+1,t => if g1 t then none else (next t).bind (runAvoid n)

theorem run_closed (I : Tokens → Prop)
    (closed : ∀ t u, I t → g1 t = false → Step t u → I u)
    (n : Nat) (t u : Tokens) (ht : I t) (h : runAvoid n t = some u) : I u := by
  induction n generalizing t with
  | zero =>
    simp only [runAvoid] at h
    split at h
    · contradiction
    · have h' : t=u := Option.some.inj h
      simpa [← h'] using ht
  | succ k ih =>
    simp only [runAvoid] at h
    split at h
    · contradiction
    · rename_i hg
      have hg' : g1 t = false := by cases e : g1 t <;> simp_all
      cases e : next t with
      | none => simp [e] at h
      | some v => exact ih v (closed t v ht hg' (next_sound e)) (by simpa [e] using h)

def prepared : Tokens := ⟨.A,[1,5,5,7,1,5,8],[1,0,1,2]⟩
def dead : Tokens := ⟨.A,[3,3,1,3,3,1,3,3,3,1,3,3,1,2,3,3,1,3,1,3,3,1,3,1,3,3,1,2],[1,1,0]⟩

theorem prepared_P : P prepared := by
  change accepts .A 1 21 = true
  decide
theorem prepared_gate : Gate prepared := by simp [Gate,GateWord,prepared]
theorem prepared_not_first : g1 prepared = false := by decide
theorem exact_dead_path : runAvoid 785 prepared = some dead := by decide
theorem dead_no_step : ¬ ∃ u, Step dead u := by
  rintro ⟨u,hu⟩
  have hg := cstep_guard (clip_step (K:=5) (by decide) hu)
  exact BB6.Agent7D116A1CapObstruction.dead110_guard (t:=dead) (by decide)
    ((clip_guard (K:=5) (by decide) dead).1 hg)

/-- The second gateway cannot simply be admitted wholesale into a total
invariant that is closed except at the first gateway. This is a prepared
counterexample, not a reachability statement from the blank seed. -/
theorem second_gateway_obstruction :
    ¬ ∃ I : Tokens → Prop,
      I prepared ∧
      (∀ t, I t → ∃ u, Step t u) ∧
      (∀ t u, I t → g1 t = false → Step t u → I u) := by
  rintro ⟨I,hi,ht,hc⟩
  exact dead_no_step (ht dead (run_closed I hc 785 prepared dead hi exact_dead_path))

/-- The first gateway also has a short exact prepared counterexample. -/
def first0 : Tokens := ⟨.A,[],[4,1,0]⟩
def first1 : Tokens := ⟨.E,[],[1,2,1,0]⟩
def first2 : Tokens := ⟨.A,[1],[1,2,1,0]⟩
def first3 : Tokens := ⟨.A,[1,2],[1,1,0]⟩

theorem first_gateway_obstruction :
    P first0 ∧ g1 first0 = true ∧
    Step first0 first1 ∧ Step first1 first2 ∧ Step first2 first3 ∧
    ¬ ∃ u, Step first3 u := by
  refine ⟨?_,by decide,.alarge 0 [] [1,0],.eEnd [1,2,1,0],.a12 [1] [1,0],?_⟩
  · change accepts .A 6 16 = true
    decide
  · rintro ⟨u,hu⟩
    have hg := cstep_guard (clip_step (K:=5) (by decide) hu)
    exact BB6.Agent7D116A1CapObstruction.dead110_guard (t:=first3) (by decide)
      ((clip_guard (K:=5) (by decide) first3).1 hg)

#print axioms first_gateway_obstruction
#print axioms exact_dead_path
#print axioms second_gateway_obstruction
end BB6.Agent7D116A1GateObstruction
