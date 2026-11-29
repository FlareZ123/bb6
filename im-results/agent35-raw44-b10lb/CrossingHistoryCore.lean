import SweepPumping
import Lean.Elab.Tactic.Omega

/-!
Composable crossing histories. This kernel-facing core interprets a
rightward crossing and its matching return as a call to an arbitrary
suffix. Local validity is an inductive proof, never an assumed execution
oracle. The finite row/DFA checker is a separate consumer.
-/
namespace BB6Coverage.Agent35.CrossingHistory
open BB6Coverage Agent31Pump

abbrev Bits := List Bool
abbrev History := List (Fin 6 × Fin 6)

/-- A positive exact excursion into a nonempty word, returning to the
immediate left neighbor, with both outer tails arbitrary. -/
def Excursion (p : PartialMachine) (a b : Fin 6) (u v : Bits) : Prop :=
  u ≠ [] ∧ ∀ L R : Bits, ∃ n, 0 < n ∧
    run0 p n ⟨a,u.headD false::L,u.tail++R⟩ =
      some ⟨b,L,v++R⟩

/-- Calls to a suffix are executed in chronological order. -/
inductive HistRun (p : PartialMachine) : History → Bits → Bits → Prop
  | nil (w : Bits) : HistRun p [] w w
  | cons {a b : Fin 6} {h : History} {u v w : Bits}
      (he : Excursion p a b u v) (hr : HistRun p h v w) :
      HistRun p ((a,b)::h) u w

/-- During one visit from the left, each right move makes one complete
suffix call. Eventually a left move returns to the caller. -/
inductive Visit (p : PartialMachine) : Fin 6 → Bool → History → Fin 6 → Bool → Prop
  | leave {q q' : Fin 6} {x y : Bool}
      (hm : p (q,x) = some (some ⟨y,false,q'⟩)) :
      Visit p q x [] q' y
  | call {q : Fin 6} {x : Bool} {a b : Fin 6} {z : Bool}
      {rs : History} {q' : Fin 6} {y : Bool}
      (hm : p (q,x) = some (some ⟨z,true,a⟩))
      (hv : Visit p b z rs q' y) :
      Visit p q x ((a,b)::rs) q' y

/-- A cell's successive visits from the left concatenate its calls to
the right. The cell bit persists from one left visit to the next. -/
inductive Cell (p : PartialMachine) : History → Bool → History → Bool → Prop
  | idle (x : Bool) : Cell p [] x [] x
  | more {a b : Fin 6} {ls : History} {x c y : Bool}
      {r1 r2 : History}
      (hv : Visit p a x r1 b c) (hc : Cell p ls c r2 y) :
      Cell p ((a,b)::ls) x (r1++r2) y

theorem visit_sound {p : PartialMachine} {a b : Fin 6}
    {x y : Bool} {h : History} (hv : Visit p a x h b y)
    {rest : History} {u v : Bits} (hr : HistRun p (h++rest) u v) :
    ∃ w, Excursion p a b (x::u) (y::w) ∧ HistRun p rest w v := by
  induction hv generalizing rest u v with
  | leave hm =>
    refine ⟨u,⟨by simp,?_⟩,hr⟩
    intro L R
    exact ⟨1,by decide,by simp [run0,step0,move0,hm]⟩
  | @call q x a b z rs q' y hm hv ih =>
    change HistRun p ((a,b)::(rs++rest)) u v at hr
    cases hr with
    | cons he hs =>
      obtain ⟨w,hex,hremaining⟩ := ih hs
      refine ⟨w,⟨by simp,?_⟩,hremaining⟩
      intro L R
      have hfirst : run0 p 1 ⟨q,x::L,u++R⟩ =
          some ⟨a,u.headD false::z::L,u.tail++R⟩ := by
        cases u with
        | nil => exact False.elim (he.1 rfl)
        | cons c cs => simp [run0,step0,move0,hm]
      obtain ⟨k,hk,hkRun⟩ := he.2 (z::L) R
      obtain ⟨l,hl,hlRun⟩ := hex.2 L R
      exact ⟨1+k+l,by omega,join0 (join0 hfirst hkRun) hlRun⟩

theorem cell_sound {p : PartialMachine} {l r : History} {x y : Bool}
    (hc : Cell p l x r y) {u v : Bits} (hr : HistRun p r u v) :
    HistRun p l (x::u) (y::v) := by
  induction hc generalizing u v with
  | idle x =>
    cases hr
    exact HistRun.nil _
  | more hv hc ih =>
    obtain ⟨w,hex,hremaining⟩ := visit_sound hv hr
    exact HistRun.cons hex (ih hremaining)

/-- Adjacent boundary histories are identical. The outer right history
is empty, so no excursion reads beyond the certified word. -/
inductive Chain (p : PartialMachine) : History → Bits → Bits → Prop
  | nil : Chain p [] [] []
  | cons {l r : History} {x y : Bool} {u v : Bits}
      (hc : Cell p l x r y) (ht : Chain p r u v) :
      Chain p l (x::u) (y::v)

theorem chain_sound {p : PartialMachine} {h : History} {u v : Bits}
    (hc : Chain p h u v) : HistRun p h u v := by
  induction hc with
  | nil => exact HistRun.nil _
  | cons hc ht ih => exact cell_sound hc ih

/-- In particular, a chain with one outer left entry/exit witnesses an
actual positive exact run, for every choice of untouched exterior tails. -/
theorem single_excursion {p : PartialMachine} {a b : Fin 6} {u v : Bits}
    (hc : Chain p [(a,b)] u v) : Excursion p a b u v := by
  have hh := chain_sound hc
  cases hh with
  | cons he hr =>
    cases hr
    exact he

#print axioms visit_sound
#print axioms cell_sound
#print axioms chain_sound
#print axioms single_excursion
end BB6Coverage.Agent35.CrossingHistory
