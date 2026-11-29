import TernaryController
import RootZeroFARPaths

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent7F344Controller
open BB6Coverage BB6Coverage.Agent31Pump

theorem literal_source : table = BB6.Agent45Raw0FARPaths.f344_final := by
  funext s
  rcases s with ⟨q,b⟩
  cases q using Fin.cases with
  | zero => cases b <;> decide
  | succ q =>
    cases q using Fin.cases with
    | zero => cases b <;> decide
    | succ q =>
      cases q using Fin.cases with
      | zero => cases b <;> decide
      | succ q =>
        cases q using Fin.cases with
        | zero => cases b <;> decide
        | succ q =>
          cases q using Fin.cases with
          | zero => cases b <;> decide
          | succ q =>
            cases q using Fin.cases with
            | zero => cases b <;> decide
            | succ q => exact Fin.elim0 q

def idx (n i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => idx n i k + 3^(n+k)

def family (t : Nat → List Bool) (n i k : Nat) : Z0 :=
  ent B 6 (sixes (n+k) ++ false::t (idx n i k)) []

theorem family_step (t : Nat → List Bool) (g : G (fun j => false::t j))
    (n i k : Nat) : Exec (family t n i k) (family t n i (k+1)) := by
  simpa only [family,idx,Nat.add_assoc] using frontier t g (n+k) (idx n i k)

/-- Conditional original-machine theorem. The suffix orbit and entry are hypotheses. -/
theorem conditional_never (t : Nat → List Bool) (g : G (fun j => false::t j))
    (n i entry : Nat)
    (first : run0 table entry ⟨0,[],[]⟩ = some (family t n i 0))
    (m : Machine) (hm : compatible BB6.Agent45Raw0FARPaths.f344_final m) :
    NeverHalts m := by
  classical
  let cost : Nat → Nat := fun k => Classical.choose (family_step t g n i k)
  have hp : ∀ k, 0 < cost k := fun k => (Classical.choose_spec (family_step t g n i k)).1
  have hg : ∀ k, run0 table (cost k) (family t n i k) = some (family t n i (k+1)) :=
    fun k => (Classical.choose_spec (family_step t g n i k)).2
  have hc : compatible table m := by rw [literal_source]; exact hm
  exact never_of_growth table (family t n i) entry cost first hp hg m hc

#print axioms literal_source
#print axioms family_step
#print axioms conditional_never
end BB6.Agent7F344Controller
