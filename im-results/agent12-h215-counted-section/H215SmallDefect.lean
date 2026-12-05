import H215ZeroScan
namespace H215
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem small_marked_halt_1 (w : Tape) :
  run 70 (⟨Q.B,pre [false,false,true,false,true,false,false,true] blank,cons true (pre [false,true,false,true] w)⟩ : Config) = some (⟨Q.B,pre [true,true] blank,cons false (pre [false,true,false,true,true,false,true,true,true,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

theorem small_marked_halt_2 (w : Tape) :
  run 70 (⟨Q.B,pre [true,true] blank,cons false (pre [false,true,false,true,true,false,true,true,true,false,true,false,true,true,false,true] w)⟩ : Config) = some (⟨Q.B,pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank,cons true (pre [true,false,false,true,false,true,true,true,false,true] w)⟩ : Config) := rfl

theorem small_marked_halt_3 (w : Tape) :
  run 70 (⟨Q.B,pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank,cons true (pre [true,false,false,true,false,true,true,true,false,true] w)⟩ : Config) = some (⟨Q.E,pre [false,true,false,true,false,true,false,false,true,true,true] blank,cons true (pre [false,false,true,false,true,true,false,true,true,true,false,true] w)⟩ : Config) := rfl

theorem small_marked_halt_4 (w : Tape) :
  run 76 (⟨Q.E,pre [false,true,false,true,false,true,false,false,true,true,true] blank,cons true (pre [false,false,true,false,true,true,false,true,true,true,false,true] w)⟩ : Config) = some (⟨Q.A,pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true] blank,cons true (pre [false,true] w)⟩ : Config) := rfl

attribute [local irreducible] run

/-- A whole arbitrary-suffix family of prepared halting configurations.
Large nominal mass on the right cannot repair a small marked even defect. -/
theorem small_marked_defect_halt (w : Tape) :
    run 286 (B1 (ZZ (Ones 1 (pairSuffix 1))) (K w)) =
      some (⟨Q.A,pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true] blank,
        cons true (pre [false,true] w)⟩ : Config) := by
  exact chain (chain (chain (small_marked_halt_1 w) (small_marked_halt_2 w))
    (small_marked_halt_3 w)) (small_marked_halt_4 w)

theorem small_marked_defect_undefined (w : Tape) :
    run 287 (B1 (ZZ (Ones 1 (pairSuffix 1))) (K w))=none := by
  change run (286+1) _ = none
  rw [run_add 286 1,small_marked_defect_halt]
  change run 1 _ = none
  rw [run]
  rfl

theorem run_chain_none {a b : Nat} {c e : Config}
    (h : run a c=some e) (he : run b e=none) : run (a+b) c=none := by
  rw [run_add,h]
  exact he

/-- The first prepared obstruction is not an isolated finite tape:
an arbitrary stack of triples can be carried across the halting computation. -/
theorem small_marked_defect_unbounded (v : Nat) :
    run (21+287) (B1 (P 2 (ZZ (pairSuffix 1))) (K (Z v blank)))=none :=
  run_chain_none (defect_drain_iter 0 1 (pairSuffix 1) (Z v blank))
    (small_marked_defect_undefined (Z 1 (Z v blank)))

/-- Even defect finish requires three unary cells in total, rather
than three defect shuttles. This removes the old d>=3 restriction. -/
theorem even_defect_combined (d p q a r : Nat) (h : d+q=2*a+r)
    (hp : 3≤d+p) (l w : Tape) :
  run (d*(6*d+15)+21+14*a)
    (B1 (P (2*d) (ZZ (Ones p l))) (K (Z q w))) =
  some (A0 (pre [true,true] (P (3*a+3) (Ones (d+p-3) l))) (cons true (Z r w))) := by
  have h₁ := defect_drain_iter 0 d (Ones p l) (Z q w)
  change run (d*(6*0+6*d+15)) (B1 (P (0+2*d) (ZZ (Ones p l))) (K (Z q w))) =
    some (B1 (P 0 (ZZ (Ones d (Ones p l)))) (K (Z d (Z q w)))) at h₁
  simp only [Nat.mul_zero,Nat.zero_add] at h₁
  have hL : Ones d (Ones p l)=J 1 (Ones (d+p-3) l) := by
    rw [j_ones,show Ones d (Ones p l)=Ones (d+p) l from rep_add [true] d p l,
      show Ones (3*1) (Ones (d+p-3) l)=Ones (3*1+(d+p-3)) l from rep_add [true] (3*1) (d+p-3) l]
    congr 1
    omega
  have hz : Z d (Z q w)=Z (2*a) (Z r w) := by
    rw [show Z d (Z q w)=Z (d+q) w from rep_add [true,false,true] d q w,
      show Z (2*a) (Z r w)=Z (2*a+r) w from rep_add [true,false,true] (2*a) r w,h]
  rw [hL,hz] at h₁
  have h₂ := even_finish (Ones (d+p-3) l) (Z (2*a) (Z r w))
  rw [z_align] at h₂
  have h₃ := a_sweep 3 a (Ones (d+p-3) l) (cons true (Z r w))
  rw [show 3+3*a=3*a+3 by omega] at h₃
  exact chain (chain h₁ h₂) h₃

#print axioms small_marked_defect_halt
#print axioms small_marked_defect_undefined
#print axioms small_marked_defect_unbounded
#print axioms even_defect_combined
end H215
