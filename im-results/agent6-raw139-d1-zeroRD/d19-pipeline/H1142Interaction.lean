import H1142Section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

abbrev Q := Fin 6
abbrev Pair := Q × Q

/-- The exact H1142 action, with true denoting a right move. -/
def act (q : Q) (b : Bool) : Option (Bool × Q) :=
  match q.val,b with
  | 0,false => some (true,1)
  | 0,true => some (true,5)
  | 1,false => some (true,2)
  | 1,true => some (false,4)
  | 2,false => some (false,3)
  | 2,true => some (false,2)
  | 3,false => some (true,4)
  | 3,true => some (true,3)
  | 4,false => some (false,1)
  | 4,true => some (true,0)
  | 5,false => some (true,2)
  | _,_ => none

/-- A completed leftward excursion with an arbitrary untouched right
    boundary symbol and right context. -/
def Exc (a c : Q) (u v : List Bool) (n : Nat) : Prop :=
  0 < n ∧ ∀ (b : Bool) (r : List Bool), run0 p n (cfg a u (b::r)) = some (cfg c (b::v) r)

/-- A sequence of leftward excursions, separated by arbitrary exterior
    computations. The external context is quantified independently in each Exc. -/
inductive Script : List Pair → List Bool → List Bool → Prop where
  | nil (u) : Script [] u u
  | cons {a c : Q} {w : List Pair} {u v x : List Bool} {n : Nat} :
      Exc a c u v n → Script w v x → Script ((a,c)::w) u x

/-- A cell-local crossing witness. Every visit contributes one local transition. -/
inductive CellPlan : Bool → List Pair → List Pair → Bool → Nat → Prop where
  | nil (b) : CellPlan b [] [] b 0
  | near {b c : Bool} {a z : Q} {near far : List Pair} {n : Nat} :
      act a b = some (true,z) → CellPlan (!b) near far c n →
      CellPlan b ((a,z)::near) far c (n+1)
  | far {b c : Bool} {a z x y : Q} {near far : List Pair} {n : Nat} :
      act a b = some (false,x) → CellPlan (!b) ((y,z)::near) far c n →
      CellPlan b ((a,z)::near) ((x,y)::far) c (n+1)

theorem step_near {a z : Q} {b : Bool} (h : act a b = some (true,z))
    (u : List Bool) (c : Bool) (r : List Bool) :
    run0 p 1 (cfg a (b::u) (c::r)) = some (cfg z (c::(!b)::u) r) := by
  rcases a with ⟨a,ha⟩
  have hq : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;>
    simp [act] at h <;> subst z <;> rfl

theorem step_far {a x : Q} {b : Bool} (h : act a b = some (false,x))
    (u : List Bool) (r : List Bool) :
    run0 p 1 (cfg a (b::u) r) = some (cfg x u ((!b)::r)) := by
  rcases a with ⟨a,ha⟩
  have hq : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;>
    simp [act] at h <;> subst x <;> rfl

/-- Glue a valid cell to an already certified farther half-tape script.
    This constructs genuine source runs, rather than inferring feasibility
    from crossing counts or disconnected local diagrams. -/
theorem plan_sound {b c : Bool} {near far : List Pair} {v : Nat}
    (h : CellPlan b near far c v) {u w : List Bool}
    (s : Script far u w) : Script near (b::u) (c::w) := by
  induction h generalizing u w with
  | nil b => cases s; exact Script.nil _
  | @near b c a z near far m ha hp ih =>
    have hs := ih s
    have he : Exc a z (b::u) ((!b)::u) 1 := ⟨by decide, fun c r => step_near ha u c r⟩
    exact Script.cons he hs
  | @far b c a z x y near far m ha hp ih =>
    cases s with
    | @cons _ _ _ _ mid _ nf he ht =>
      have hs := ih ht
      cases hs with
      | @cons _ _ _ _ mid2 _ ni hi hr =>
        have ex : Exc a z (b::u) mid2 (1+nf+ni) := by
          refine ⟨by omega, ?_⟩
          intro d r
          exact join0 (join0 (step_far ha u (d::r)) (he.2 (!b) (d::r))) (hi.2 d r)
        exact Script.cons ex hr

/-- Fuel bounds local visits. The final bit and both crossing scripts must match. -/
def checkCell : Nat → Bool → List Pair → List Pair → Bool → Bool
  | 0,b,near,far,c => near.isEmpty && far.isEmpty && b == c
  | _n+1,b,[],far,c => far.isEmpty && b == c
  | n+1,b,(a,z)::near,far,c =>
    match act a b with
    | none => false
    | some (true,q) => q == z && checkCell n (!b) near far c
    | some (false,q) => match far with
      | [] => false
      | (x,y)::rest => q == x && checkCell n (!b) ((y,z)::near) rest c

theorem check_sound (fuel : Nat) (b c : Bool) (near far : List Pair)
    (h : checkCell fuel b near far c = true) : ∃ v, CellPlan b near far c v := by
  induction fuel generalizing b c near far with
  | zero =>
    cases near <;> cases far <;> simp [checkCell] at h
    subst c
    exact ⟨0,CellPlan.nil _⟩
  | succ n ih =>
    cases near with
    | nil =>
      cases far <;> simp [checkCell] at h
      subst c
      exact ⟨0,CellPlan.nil _⟩
    | cons az near =>
      rcases az with ⟨a,z⟩
      cases ha : act a b with
      | none => simp [checkCell,ha] at h
      | some move =>
        rcases move with ⟨d,q⟩
        cases d with
        | true =>
          simp [checkCell,ha] at h
          rcases h with ⟨rfl,h⟩
          obtain ⟨v,hv⟩ := ih (!b) c near far h
          exact ⟨v+1,CellPlan.near ha hv⟩
        | false =>
          cases far with
          | nil => simp [checkCell,ha] at h
          | cons xy rest =>
            rcases xy with ⟨x,y⟩
            simp [checkCell,ha] at h
            rcases h with ⟨rfl,h⟩
            obtain ⟨v,hv⟩ := ih (!b) c ((y,z)::near) rest h
            exact ⟨v+1,CellPlan.far ha hv⟩

theorem cell_checked {fuel : Nat} {b c : Bool} {near far : List Pair}
    (h : checkCell fuel b near far c = true) {u w : List Bool} (s : Script far u w) :
    Script near (b::u) (c::w) := by
  obtain ⟨v,hv⟩ := check_sound fuel b c near far h
  exact plan_sound hv s

structure Row where
  before : Bool
  after : Bool
  near : List Pair

def beforeRows : List Row → List Bool → List Bool
  | [],u => u
  | r::rs,u => beforeRows rs (r.before::u)

def afterRows : List Row → List Bool → List Bool
  | [],u => u
  | r::rs,u => afterRows rs (r.after::u)

def chainCheck (fuel : Nat) : List Pair → List Row → List Pair → Bool
  | far,[],near => far == near
  | far,r::rs,near => checkCell fuel r.before r.near far r.after && chainCheck fuel r.near rs near

theorem chain_sound (fuel : Nat) (rows : List Row) (far near : List Pair)
    (h : chainCheck fuel far rows near = true) {u v : List Bool} (s : Script far u v) :
    Script near (beforeRows rows u) (afterRows rows v) := by
  induction rows generalizing far u v with
  | nil => simp [chainCheck] at h; subst near; exact s
  | cons r rs ih =>
    simp only [chainCheck,Bool.and_eq_true] at h
    exact ih r.near h.2 (cell_checked h.1 s)

#print axioms chain_sound
end BB6.Agent6H1142.Interaction
