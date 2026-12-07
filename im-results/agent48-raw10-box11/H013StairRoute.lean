import H013NeedStair
import H013StairLocal

namespace H013Separator
open H013Dyadic

/-- Chronological threshold trace, including every dormant replay.
Its termination is the existing exact recovery rank. -/
def exactStairTrace (v : ExactControl) (ts : List ExtendedToken) : List Stair :=
  match ts with
  | [] => []
  | t::rest =>
    let p := exactStep v t rest
    needStairOne v t :: exactStairTrace p.1 p.2
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t rest

theorem exactStairTrace_route (v : ExactControl) (ts : List ExtendedToken) :
    Stair.route (exactStairTrace v ts) = needStair v ts := by
  cases ts with
  | nil => rw [exactStairTrace, Stair.route, needStair]
  | cons t ts =>
    rw [exactStairTrace, Stair.route, needStair, exactStairTrace_route]
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem needStairOne_positive (v : ExactControl) (t : ExtendedToken) :
    0 < (needStairOne v t).eval 1 := by
  have H := needStairOne_eval v t 1 (by decide)
  have K := exactNeedOne_pos v t (b:=1) (by decide)
  rw [← Int.natCast_one, H]
  omega

theorem exactStairTrace_positive (v : ExactControl) (ts : List ExtendedToken) :
    ∀ f ∈ exactStairTrace v ts, 0 < f.eval 1 := by
  cases ts with
  | nil => simp [exactStairTrace]
  | cons t ts =>
    intro f hf
    rw [exactStairTrace] at hf
    simp only [List.mem_cons] at hf
    rcases hf with he|hf
    · subst f
      exact needStairOne_positive v t
    · exact exactStairTrace_positive _ _ f hf
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem needStair_local_jump_iff (v : ExactControl) (ts : List ExtendedToken) (w : Int) :
    ((needStair v ts).up : Int) ≤ w ↔ Stair.routeFits w (exactStairTrace v ts) := by
  rw [← exactStairTrace_route, Stair.route_up_iff]

theorem needStair_shadow_eq (v : ExactControl) (ts : List ExtendedToken) (y : Int) :
    (needStair v ts).maxInput y = Stair.shadow (exactStairTrace v ts) y := by
  rw [← exactStairTrace_route, Stair.route_maxInput]

theorem needStair_shadow_nonpos (v : ExactControl) (ts : List ExtendedToken)
    {y : Int} (hy : y≤0) :
    (needStair v ts).maxInput y≤0 := by
  rw [needStair_shadow_eq]
  exact Stair.shadow_nonpos _ (exactStairTrace_positive v ts) hy

/-- A fitting exact source route acts on the nominal power independently
of its initial signed deficit. -/
theorem needStair_shadow_shift (v : ExactControl) (ts : List ExtendedToken)
    (w : Nat) (hf : Stair.routeFits w (exactStairTrace v ts)) (y : Int) :
    (needStair v ts).maxInput (2^w+y) =
      Stair.shadow (exactStairTrace v ts) y +
        2^(w-(needStair v ts).up+(needStair v ts).down) := by
  rw [← exactStairTrace_route]
  exact Stair.route_shift _ _ hf _

#print axioms exactStairTrace_route
#print axioms needStair_local_jump_iff
#print axioms needStair_shadow_nonpos
#print axioms needStair_shadow_shift

end H013Separator
