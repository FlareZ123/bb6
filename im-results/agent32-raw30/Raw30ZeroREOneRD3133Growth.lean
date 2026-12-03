import Raw30ZeroREOneRD3133Sweep
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneRD3133Growth
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent32Raw30ZeroREOneRD3133Sweep

-- Left list includes the scanned cell, right list excludes it.
-- false: exact row 31; true: exact row 33.
def P : List Bool := [false,true,true,true,true]
def Q : List Bool := [false,false,true,false,true]
def pack : List Nat → List Bool
  | [] => []
  | n::ns => [false] ++ List.replicate n true ++ pack ns
def V0 : List Bool := pack [2,2,2,2,6,7,2,2,2,2,2]
def V1 : List Bool := pack [9,2,2,6,7,2,2,2,2,2]
def V2 : List Bool := pack [2,2,3,7,4,2,9,2,2,2]
def V3 : List Bool := pack [9,3,7,4,2,9,2,2,2]
def V4 : List Bool := pack [8,12,4,16,2,2,2]
def V5 : List Bool := pack [2,17,4,16,2,2,2]
def V6 : List Bool := pack [24,4,16,2,2,2]
def W : List Bool := pack [9,2]
def tail0 : List Bool := pack [14,14,2,4,2,6]
def C (n : Nat) (V T : List Bool) : Z0 :=
  ⟨0,[false,true]++rep P n++V++T,[false]⟩
def rCost (v : Bool) : Nat := if v then 9 else 11
def c0 (v : Bool) : Nat := if v then 22 else 24
def c1 (v : Bool) : Nat := if v then 141 else 157
def c2 (v : Bool) : Nat := if v then 22 else 24
def c3 (v : Bool) : Nat := if v then 164 else 178
def c4 (v : Bool) : Nat := if v then 29 else 33
def c5 (v : Bool) : Nat := if v then 22 else 24
def c6 (v : Bool) : Nat := if v then 207 else 235

theorem init (v : Bool) (L : List Bool) :
    run0 (table v) 12 ⟨0,[false,true]++L,[false]⟩ =
      some ⟨0,[true,true]++L,Q⟩ := by cases v <;> rfl
theorem leftOne (v : Bool) (L R : List Bool) :
    run0 (table v) 5 ⟨0,[true,true]++P++L,Q++R⟩ =
      some ⟨0,[true,true]++L,Q++Q++R⟩ := by cases v <;> rfl
theorem rightOne (v : Bool) (L R : List Bool) :
    run0 (table v) (rCost v) ⟨0,[false,true]++L,[false]++Q++R⟩ =
      some ⟨0,[false,true]++P++L,[false]++R⟩ := by cases v <;> rfl

theorem leftSweep (v : Bool) (n : Nat) (L : List Bool) :
    run0 (table v) (5*n) ⟨0,[true,true]++rep P n++L,Q⟩ =
      some ⟨0,[true,true]++L,Q++rep Q n⟩ := by
  simpa only [List.append_nil,List.append_assoc] using
    sweepL (table v) 0 [true,true] Q P Q 5 (leftOne v) n L []

theorem rightSweep (v : Bool) (n : Nat) (L : List Bool) :
    run0 (table v) (rCost v*n) ⟨0,[false,true]++L,[false]++rep Q n⟩ =
      some ⟨0,[false,true]++rep P n++L,[false]⟩ := by
  simpa only [List.append_nil,List.append_assoc] using
    sweepR (table v) 0 [false,true] [false] Q P (rCost v) (rightOne v) n L []

theorem rep_add (p : List Bool) (m n : Nat) :
    rep p (m+n) = rep p m++rep p n := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem core0 (v : Bool) (L R : List Bool) :
    run0 (table v) (c0 v) ⟨0,[true,true]++V0++L,Q++R⟩ =
      some ⟨0,[false,true]++V1++L,[false]++rep Q 0++R⟩ := by cases v <;> rfl

theorem core1 (v : Bool) (L R : List Bool) :
    run0 (table v) (c1 v) ⟨0,[true,true]++V1++L,Q++R⟩ =
      some ⟨0,[false,true]++V2++L,[false]++rep Q 1++R⟩ := by cases v <;> rfl

theorem core2 (v : Bool) (L R : List Bool) :
    run0 (table v) (c2 v) ⟨0,[true,true]++V2++L,Q++R⟩ =
      some ⟨0,[false,true]++V3++L,[false]++rep Q 0++R⟩ := by cases v <;> rfl

theorem core3 (v : Bool) (L R : List Bool) :
    run0 (table v) (c3 v) ⟨0,[true,true]++V3++L,Q++R⟩ =
      some ⟨0,[false,true]++V4++L,[false]++rep Q 0++R⟩ := by cases v <;> rfl

theorem core4 (v : Bool) (L R : List Bool) :
    run0 (table v) (c4 v) ⟨0,[true,true]++V4++L,Q++R⟩ =
      some ⟨0,[false,true]++V5++L,[false]++rep Q 1++R⟩ := by cases v <;> rfl

theorem core5 (v : Bool) (L R : List Bool) :
    run0 (table v) (c5 v) ⟨0,[true,true]++V5++L,Q++R⟩ =
      some ⟨0,[false,true]++V6++L,[false]++rep Q 0++R⟩ := by cases v <;> rfl

theorem core6 (v : Bool) (L R : List Bool) :
    run0 (table v) (c6 v) ⟨0,[true,true]++V6++L,Q++R⟩ =
      some ⟨0,[false,true]++(V0++W)++L,[false]++rep Q 1++R⟩ := by cases v <;> rfl

def pc (v : Bool) (n c d : Nat) : Nat := 12+5*n+c+rCost v*(n+d)
theorem phase (v : Bool) (n : Nat) (T U V : List Bool) (c d : Nat)
    (core : ∀ L R, run0 (table v) c ⟨0,[true,true]++U++L,Q++R⟩ =
      some ⟨0,[false,true]++V++L,[false]++rep Q d++R⟩) :
    run0 (table v) (pc v n c d) (C n U T) =
      some (C (n+d) V T) := by
  have h0 := init v (rep P n++U++T)
  have h1 := leftSweep v n (U++T)
  have h2 := core T (rep Q n)
  have h3 := rightSweep v (n+d) (V++T)
  have e : rep Q (n+d) = rep Q d++rep Q n := by
    rw [Nat.add_comm n d,rep_add]
  rw [e] at h3
  simp only [C,pc,List.append_assoc] at h0 h1 h2 h3 ⊢
  exact join0 (join0 (join0 h0 h1) h2) h3

theorem phase0 (v : Bool) (n : Nat) (T : List Bool) :
    run0 (table v) (pc v n (c0 v) 0) (C n V0 T) =
      some (C n V1 T) :=
  phase v n T V0 V1 (c0 v) 0 (core0 v)

theorem phase1 (v : Bool) (n : Nat) (T : List Bool) :
    run0 (table v) (pc v n (c1 v) 1) (C n V1 T) =
      some (C (n+1) V2 T) :=
  phase v n T V1 V2 (c1 v) 1 (core1 v)

theorem phase2 (v : Bool) (n : Nat) (T : List Bool) :
    run0 (table v) (pc v n (c2 v) 0) (C n V2 T) =
      some (C n V3 T) :=
  phase v n T V2 V3 (c2 v) 0 (core2 v)

theorem phase3 (v : Bool) (n : Nat) (T : List Bool) :
    run0 (table v) (pc v n (c3 v) 0) (C n V3 T) =
      some (C n V4 T) :=
  phase v n T V3 V4 (c3 v) 0 (core3 v)

theorem phase4 (v : Bool) (n : Nat) (T : List Bool) :
    run0 (table v) (pc v n (c4 v) 1) (C n V4 T) =
      some (C (n+1) V5 T) :=
  phase v n T V4 V5 (c4 v) 1 (core4 v)

theorem phase5 (v : Bool) (n : Nat) (T : List Bool) :
    run0 (table v) (pc v n (c5 v) 0) (C n V5 T) =
      some (C n V6 T) :=
  phase v n T V5 V6 (c5 v) 0 (core5 v)

theorem phase6 (v : Bool) (n : Nat) (T : List Bool) :
    run0 (table v) (pc v n (c6 v) 1) (C n V6 T) =
      some (C (n+1) (V0++W) T) :=
  phase v n T V6 (V0++W) (c6 v) 1 (core6 v)

def cycleCost (v : Bool) (n : Nat) : Nat :=
  pc v n (c0 v) 0 + pc v n (c1 v) 1 +
  pc v (n+1) (c2 v) 0 + pc v (n+1) (c3 v) 0 +
  pc v (n+1) (c4 v) 1 + pc v (n+2) (c5 v) 0 +
  pc v (n+2) (c6 v) 1
theorem cycle (v : Bool) (n : Nat) (T : List Bool) :
    run0 (table v) (cycleCost v n) (C n V0 T) =
      some (C (n+3) V0 (W++T)) := by
  have h0 := join0 (phase0 v n T) (phase1 v n T)
  have h1 := join0 h0 (phase2 v (n+1) T)
  have h2 := join0 h1 (phase3 v (n+1) T)
  have h3 := join0 h2 (phase4 v (n+1) T)
  have h4 := join0 h3 (phase5 v (n+2) T)
  have h5 := join0 h4 (phase6 v (n+2) T)
  simpa only [cycleCost,C,List.append_assoc] using h5

theorem clock31 (n : Nat) : cycleCost false n = 112*n+904 := by
  simp [cycleCost,pc,rCost,c0,c1,c2,c3,c4,c5,c6] <;> omega
theorem clock33 (n : Nat) : cycleCost true n = 98*n+816 := by
  simp [cycleCost,pc,rCost,c0,c1,c2,c3,c4,c5,c6] <;> omega

def family (k : Nat) : Z0 := C (3*k+14) V0 (rep W k++tail0)
def cost (v : Bool) (k : Nat) : Nat := cycleCost v (3*k+14)
def entry (v : Bool) : Nat := if v then 6390 else 7140

-- Exact blank-start checkpoint chain for row 31.
def a0 : Z0 := ⟨0,[],[]⟩
def a1 : Z0 := ⟨3,[true,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true],[false,true,false,true,false,false,true,false,true]⟩
def a2 : Z0 := ⟨1,[false,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true],[false,false,true,false,true]⟩
def a3 : Z0 := ⟨1,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true]⟩
def a4 : Z0 := ⟨2,[true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true]⟩
def a5 : Z0 := ⟨1,[true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a6 : Z0 := ⟨3,[true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true],[false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a7 : Z0 := ⟨3,[true],[false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a8 : Z0 := ⟨3,[false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true],[true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a9 : Z0 := ⟨3,[true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true],[false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a10 : Z0 := ⟨3,[true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,true,false,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a11 : Z0 := ⟨3,[false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a12 : Z0 := ⟨1,[false,false,true,true,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a13 : Z0 := ⟨1,[true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,false,true,false,true,false,false,true,false,true]⟩
def a14 : Z0 := ⟨4,[true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,true,false,false,true,false,true]⟩
def a15 : Z0 := ⟨2,[false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a16 : Z0 := ⟨1,[false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a17 : Z0 := ⟨2,[true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a18 : Z0 := ⟨0,[true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a19 : Z0 := ⟨3,[true,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a20 : Z0 := ⟨1,[false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a21 : Z0 := ⟨2,[false,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a22 : Z0 := ⟨3,[false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a23 : Z0 := ⟨2,[true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def a24 : Z0 := family 0
theorem astep0 : run0 (table false) 300 a0 = some a1 := by rfl
theorem astep1 : run0 (table false) 300 a1 = some a2 := by rfl
theorem astep2 : run0 (table false) 300 a2 = some a3 := by rfl
theorem astep3 : run0 (table false) 300 a3 = some a4 := by rfl
theorem astep4 : run0 (table false) 300 a4 = some a5 := by rfl
theorem astep5 : run0 (table false) 300 a5 = some a6 := by rfl
theorem astep6 : run0 (table false) 300 a6 = some a7 := by rfl
theorem astep7 : run0 (table false) 300 a7 = some a8 := by rfl
theorem astep8 : run0 (table false) 300 a8 = some a9 := by rfl
theorem astep9 : run0 (table false) 300 a9 = some a10 := by rfl
theorem astep10 : run0 (table false) 300 a10 = some a11 := by rfl
theorem astep11 : run0 (table false) 300 a11 = some a12 := by rfl
theorem astep12 : run0 (table false) 300 a12 = some a13 := by rfl
theorem astep13 : run0 (table false) 300 a13 = some a14 := by rfl
theorem astep14 : run0 (table false) 300 a14 = some a15 := by rfl
theorem astep15 : run0 (table false) 300 a15 = some a16 := by rfl
theorem astep16 : run0 (table false) 300 a16 = some a17 := by rfl
theorem astep17 : run0 (table false) 300 a17 = some a18 := by rfl
theorem astep18 : run0 (table false) 300 a18 = some a19 := by rfl
theorem astep19 : run0 (table false) 300 a19 = some a20 := by rfl
theorem astep20 : run0 (table false) 300 a20 = some a21 := by rfl
theorem astep21 : run0 (table false) 300 a21 = some a22 := by rfl
theorem astep22 : run0 (table false) 300 a22 = some a23 := by rfl
theorem astep23 : run0 (table false) 240 a23 = some a24 := by rfl
theorem seed31 : run0 (table false) 7140 ⟨0,[],[]⟩ = some (family 0) := by
  have h0 := astep0
  have h1 := join0 h0 astep1
  have h2 := join0 h1 astep2
  have h3 := join0 h2 astep3
  have h4 := join0 h3 astep4
  have h5 := join0 h4 astep5
  have h6 := join0 h5 astep6
  have h7 := join0 h6 astep7
  have h8 := join0 h7 astep8
  have h9 := join0 h8 astep9
  have h10 := join0 h9 astep10
  have h11 := join0 h10 astep11
  have h12 := join0 h11 astep12
  have h13 := join0 h12 astep13
  have h14 := join0 h13 astep14
  have h15 := join0 h14 astep15
  have h16 := join0 h15 astep16
  have h17 := join0 h16 astep17
  have h18 := join0 h17 astep18
  have h19 := join0 h18 astep19
  have h20 := join0 h19 astep20
  have h21 := join0 h20 astep21
  have h22 := join0 h21 astep22
  have h23 := join0 h22 astep23
  exact h23

-- Exact blank-start checkpoint chain for row 33.
def b0 : Z0 := ⟨0,[],[]⟩
def b1 : Z0 := ⟨3,[false,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true],[true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b2 : Z0 := ⟨2,[false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true],[true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b3 : Z0 := ⟨0,[false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true],[false]⟩
def b4 : Z0 := ⟨2,[true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true]⟩
def b5 : Z0 := ⟨4,[true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true],[false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b6 : Z0 := ⟨1,[false,true,true,true,true,true,true,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true],[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b7 : Z0 := ⟨0,[false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true],[false,false,false,true,false,true,false,false,true,false,true]⟩
def b8 : Z0 := ⟨3,[true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true],[false,true,false,true,false,false,true,false,true]⟩
def b9 : Z0 := ⟨1,[false,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,true,false,true,true,false,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b10 : Z0 := ⟨4,[true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b11 : Z0 := ⟨5,[false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b12 : Z0 := ⟨3,[true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b13 : Z0 := ⟨2,[true,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b14 : Z0 := ⟨1,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b15 : Z0 := ⟨1,[false,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true]⟩
def b16 : Z0 := ⟨0,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b17 : Z0 := ⟨4,[true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b18 : Z0 := ⟨3,[false,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b19 : Z0 := ⟨3,[true,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b20 : Z0 := ⟨1,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b21 : Z0 := ⟨0,[false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],[false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true]⟩
def b22 : Z0 := family 0
theorem bstep0 : run0 (table true) 300 b0 = some b1 := by rfl
theorem bstep1 : run0 (table true) 300 b1 = some b2 := by rfl
theorem bstep2 : run0 (table true) 300 b2 = some b3 := by rfl
theorem bstep3 : run0 (table true) 300 b3 = some b4 := by rfl
theorem bstep4 : run0 (table true) 300 b4 = some b5 := by rfl
theorem bstep5 : run0 (table true) 300 b5 = some b6 := by rfl
theorem bstep6 : run0 (table true) 300 b6 = some b7 := by rfl
theorem bstep7 : run0 (table true) 300 b7 = some b8 := by rfl
theorem bstep8 : run0 (table true) 300 b8 = some b9 := by rfl
theorem bstep9 : run0 (table true) 300 b9 = some b10 := by rfl
theorem bstep10 : run0 (table true) 300 b10 = some b11 := by rfl
theorem bstep11 : run0 (table true) 300 b11 = some b12 := by rfl
theorem bstep12 : run0 (table true) 300 b12 = some b13 := by rfl
theorem bstep13 : run0 (table true) 300 b13 = some b14 := by rfl
theorem bstep14 : run0 (table true) 300 b14 = some b15 := by rfl
theorem bstep15 : run0 (table true) 300 b15 = some b16 := by rfl
theorem bstep16 : run0 (table true) 300 b16 = some b17 := by rfl
theorem bstep17 : run0 (table true) 300 b17 = some b18 := by rfl
theorem bstep18 : run0 (table true) 300 b18 = some b19 := by rfl
theorem bstep19 : run0 (table true) 300 b19 = some b20 := by rfl
theorem bstep20 : run0 (table true) 300 b20 = some b21 := by rfl
theorem bstep21 : run0 (table true) 90 b21 = some b22 := by rfl
theorem seed33 : run0 (table true) 6390 ⟨0,[],[]⟩ = some (family 0) := by
  have h0 := bstep0
  have h1 := join0 h0 bstep1
  have h2 := join0 h1 bstep2
  have h3 := join0 h2 bstep3
  have h4 := join0 h3 bstep4
  have h5 := join0 h4 bstep5
  have h6 := join0 h5 bstep6
  have h7 := join0 h6 bstep7
  have h8 := join0 h7 bstep8
  have h9 := join0 h8 bstep9
  have h10 := join0 h9 bstep10
  have h11 := join0 h10 bstep11
  have h12 := join0 h11 bstep12
  have h13 := join0 h12 bstep13
  have h14 := join0 h13 bstep14
  have h15 := join0 h14 bstep15
  have h16 := join0 h15 bstep16
  have h17 := join0 h16 bstep17
  have h18 := join0 h17 bstep18
  have h19 := join0 h18 bstep19
  have h20 := join0 h19 bstep20
  have h21 := join0 h20 bstep21
  exact h21

theorem seed (v : Bool) : run0 (table v) (entry v) ⟨0,[],[]⟩ = some (family 0) := by
  cases v
  · exact seed31
  · exact seed33

theorem growth (v : Bool) (k : Nat) :
    run0 (table v) (cost v k) (family k) = some (family (k+1)) := by
  have h := cycle v (3*k+14) (rep W k++tail0)
  rw [show 3*k+14+3=3*(k+1)+14 by omega] at h
  simpa only [cost,family,rep,List.append_assoc] using h

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family (entry v) (cost v) (seed v)
    (by intro k; cases v <;> simp only [cost,clock31,clock33] <;> omega)
    (growth v) m hm

namespace Row31
def table : PartialMachine := BB6.Agent32Raw30ZeroREOneRD3133Sweep.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREOneRD3133Growth.never false m hm
end Row31
namespace Row33
def table : PartialMachine := BB6.Agent32Raw30ZeroREOneRD3133Sweep.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREOneRD3133Growth.never true m hm
end Row33

#print axioms cycle
#print axioms clock31
#print axioms clock33
#print axioms Row31.never
#print axioms Row33.never
end BB6.Agent32Raw30ZeroREOneRD3133Growth
