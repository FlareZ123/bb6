import Agent46AutoPump
namespace BB6Coverage.Agent31Pump.Auto.Multi
open BB6Coverage Agent31Pump Auto

inductive W where
  | lit (xs : List Bool)
  | periodic (pre block : List Bool) (v : Nat) (post : W)
  deriving DecidableEq, Repr

def W.eval (w : W) (env : Nat → Nat) : List Bool :=
  match w with
  | .lit xs => xs
  | .periodic pre block v post => pre ++ rep block (env v) ++ post.eval env

def W.normWith (pre0 : List Bool) : W → W
  | .lit xs => .lit (pre0++xs)
  | .periodic p b v s =>
    let f := normAux (pre0++p).reverse b.reverse []
    .periodic f.pre f.block v (W.normWith f.moved s)

theorem W.normWith_sound (w : W) (pre0 : List Bool) (env : Nat → Nat) :
    (W.normWith pre0 w).eval env = pre0 ++ w.eval env := by
  induction w generalizing pre0 with
  | lit => rfl
  | periodic p b v s ih =>
    simp only [W.normWith,W.eval,ih]
    change (normAux (pre0++p).reverse b.reverse []).eval (env v) (s.eval env) = _
    rw [normAux_sound,List.reverse_reverse,List.reverse_reverse]
    simp only [List.nil_append,List.append_assoc]

def W.norm (w : W) : W := W.normWith [] w

theorem W.norm_sound (w : W) (env : Nat → Nat) : w.norm.eval env = w.eval env := by
  simp [W.norm,W.normWith_sound]

theorem same (a b : W) (h : a.norm = b.norm) (env : Nat → Nat) : a.eval env = b.eval env := by
  have h' := congrArg (fun w => W.eval w env) h
  simpa only [W.norm_sound] using h'

-- Expose right-associated tape expressions to literal kernel reduction.
theorem eval_periodic (p b : List Bool) (v : Nat) (s : W) (env : Nat → Nat) :
    (W.periodic p b v s).eval env = p ++ (rep b (env v) ++ s.eval env) := by simp [W.eval,List.append_assoc]

#print axioms same
end BB6Coverage.Agent31Pump.Auto.Multi
