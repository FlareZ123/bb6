import H215DoubleTotal
namespace H215

def corridorD (l r : Tape) : Config := ⟨Q.D,pre [true,true] l,cons true r⟩

theorem corridor_enter (l r : Tape) : run 2 (A0 (pre [true,true] l) (cons true r))=some (corridorD l (cons false r)) := rfl

theorem corridor_d_step (l r : Tape) : run 4 (corridorD l (P 1 r))=some (corridorD (P 1 l) r) := rfl
theorem corridor_d_exit (l r : Tape) : run 4 (corridorD l (ZZ r))=some (⟨Q.D,pre [true,true] (P 1 l),cons false r⟩ : Config) := rfl

attribute [local irreducible] run

theorem corridor_d_iter (v : Nat) (l r : Tape) : run (4*v) (corridorD l (P v r))=some (corridorD (P v l) r) := by
  induction v generalizing l with
  | zero => simp [run]; rfl
  | succ v ih =>
    have h := chain (corridor_d_step l (P v r)) (ih (P 1 l))
    rw [Padd,Padd,show 1+v=v+1 by omega,show 4+4*v=4*(v+1) by omega] at h
    exact h
theorem corridor_align (v : Nat) (r : Tape) : cons false (V v (cons false r))=P v (ZZ r) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change cons false (cons true (cons false (V v (cons false r))))=cons false (cons true (P v (ZZ r)))
    rw [ih]

theorem corridor_scan (v : Nat) (l r : Tape) :
  run (2+4*v+4) (A0 (pre [true,true] l) (cons true (V v (cons false r)))) =
    some (⟨Q.D,pre [true,true] (P (v+1) l),cons false r⟩ : Config) := by
  have h₁ := corridor_enter l (V v (cons false r))
  rw [corridor_align] at h₁
  have h₂ := corridor_d_iter v l (ZZ r)
  have h₃ := corridor_d_exit (P v l) r
  rw [Padd,show 1+v=v+1 by omega] at h₃
  exact chain (chain h₁ h₂) h₃

#print axioms corridor_scan
end H215
