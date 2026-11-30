import CarryStream

namespace Agent27.G16.MultiBirth

/-! Affine natural-number cylinder semantics over the actual CarryStream model.
    This does not assume a bound on the number of intervening safe births. -/

structure Aff where
  base : Nat
  slope : Nat
  deriving DecidableEq, Repr

namespace Aff

def eval (x : Aff) (z : Nat) : Nat := x.base+x.slope*z
def plus (x y : Aff) : Aff := ⟨x.base+y.base,x.slope+y.slope⟩
def addC (x : Aff) (k : Nat) : Aff := ⟨x.base+k,x.slope⟩
def subC (x : Aff) (k : Nat) : Aff := ⟨x.base-k,x.slope⟩
def half (x : Aff) : Aff := ⟨x.base/2,x.slope/2⟩
def scale (k : Nat) (x : Aff) : Aff := ⟨k*x.base,k*x.slope⟩

@[simp] theorem eval_plus (x y : Aff) (z : Nat) :
    (plus x y).eval z = x.eval z+y.eval z := by
  simp [plus,eval,Nat.add_mul]
  omega

@[simp] theorem eval_addC (x : Aff) (k z : Nat) :
    (addC x k).eval z = x.eval z+k := by
  simp [addC,eval]
  omega

theorem eval_subC (x : Aff) (k z : Nat) (hk : k≤x.base) :
    (subC x k).eval z = x.eval z-k := by
  simp [subC,eval]
  omega

@[simp] theorem eval_scale (k : Nat) (x : Aff) (z : Nat) :
    (scale k x).eval z = k*x.eval z := by
  simp [scale,eval,Nat.mul_add,Nat.mul_assoc]

theorem even_product (x z : Nat) (h : x%2=0) :
    2*(x/2*z)=x*z := by
  have hx : 2*(x/2)=x := by omega
  rw [← Nat.mul_assoc,hx]

theorem eval_half (x : Aff) (z : Nat) (h : x.slope%2=0) :
    x.half.eval z = x.eval z/2 := by
  have hm := even_product x.slope z h
  change x.base/2+x.slope/2*z = (x.base+x.slope*z)/2
  omega

theorem eval_parity (x : Aff) (z : Nat) (h : x.slope%2=0) :
    x.eval z%2=x.base%2 := by
  have hm := even_product x.slope z h
  unfold eval
  omega

theorem le_eval (x : Aff) (z : Nat) : x.base≤x.eval z := by
  unfold eval
  omega

end Aff

def natExpand : Nat → Nat → List Nat
  | 0, w => [(w+5)/2,(w-1)/2]
  | v+1, w => 2^v*w :: natExpand v w

/-- The literal source top recursion, evaluated at a specified nonhit odd part.
    The fuel bound is explicit; there is no unproved acceleration. -/
theorem top_expand (v w fuel : Nat) (hw : w%2=1) (hp : 3≤w)
    (hf : 2^v*w-2≤fuel) :
    top fuel (2^v*w-2) = natExpand v w := by
  induction v generalizing fuel with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at hf ⊢
    cases fuel with
    | zero => omega
    | succ f =>
      have ho : (w-2)%2≠0 := by omega
      have h1 : (w-2+1)/2+3=(w+5)/2 := by omega
      have h2 : (w-2+1)/2=(w-1)/2 := by omega
      simp [top,ho,natExpand,h2] <;> omega
  | succ v ih =>
    have hpow : 0<(2:Nat)^v := Nat.pow_pos (by decide)
    have hmul := Nat.mul_le_mul_right w (show 1≤(2:Nat)^v by omega)
    simp only [Nat.one_mul] at hmul
    have heq : 2^(v+1)*w=2*(2^v*w) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [heq] at hf ⊢
    cases fuel with
    | zero => omega
    | succ f =>
      have he : (2*(2^v*w)-2)%2=0 := by omega
      have h1 : (2*(2^v*w)-2)/2+1=2^v*w := by omega
      have h2 : (2*(2^v*w)-2)/2-1=2^v*w-2 := by omega
      have h3 : 2^v*w-2≤f := by omega
      simp only [top,if_pos he,h1,h2,natExpand]
      rw [ih f h3]

def affExpand : Nat → Aff → List Aff
  | 0,w => [(w.addC 5).half,(w.subC 1).half]
  | v+1,w => w.scale (2^v) :: affExpand v w

theorem map_expand (v : Nat) (w : Aff) (z : Nat)
    (hs : w.slope%2=0) (hp : 3≤w.base) :
    (affExpand v w).map (fun a => a.eval z) = natExpand v (w.eval z) := by
  induction v with
  | zero =>
    have h1 := Aff.eval_half (w.addC 5) z (by exact hs)
    have h2 := Aff.eval_half (w.subC 1) z (by exact hs)
    simp only [affExpand,natExpand,List.map_cons,List.map_nil,h1,h2,
      Aff.eval_addC,Aff.eval_subC w 1 z (by omega)]
  | succ v ih => simp [affExpand,natExpand,ih,Aff.eval_scale]

inductive ASig where
  | quiet
  | add (n : Aff)
  | carry (n : Aff)
  deriving DecidableEq, Repr

def ASig.eval (s : ASig) (z : Nat) : Signal :=
  match s with
  | .quiet => .quiet
  | .add n => .add (n.eval z)
  | .carry c => .carry (c.eval z)

def remA (x c : Aff) : Aff := (x.plus c).subC 2

theorem rem_eval (x c : Aff) (z : Nat) (hb : 2≤x.base+c.base) :
    (remA x c).eval z=x.eval z+c.eval z-2 := by
  unfold remA
  rw [Aff.eval_subC _ _ _ (by exact hb),Aff.eval_plus]

inductive SymOrd : Aff → ASig → Aff → ASig → Prop
  | quiet (x : Aff) : SymOrd x .quiet x .quiet
  | add (x n : Aff) : SymOrd x (.add n) (x.plus n) .quiet
  | even (x c : Aff) (hb : 2≤x.base+c.base)
      (hs : (remA x c).slope%2=0) (he : (remA x c).base%2=0) :
      SymOrd x (.carry c) ((remA x c).half.addC 2) (.carry (remA x c).half)
  | odd (x c : Aff) (hb : 2≤x.base+c.base)
      (hs : (remA x c).slope%2=0) (ho : (remA x c).base%2≠0) :
      SymOrd x (.carry c) (((remA x c).addC 9).half)
        (.add (((remA x c).addC 3).half))

theorem SymOrd.sound {x y : Aff} {e f : ASig} (h : SymOrd x e y f) (z : Nat) :
    ordinary (x.eval z) (e.eval z) = (y.eval z,f.eval z) := by
  cases h with
  | quiet => rfl
  | add n => simp [ordinary,ASig.eval]
  | even c hb hs he =>
    have hr := rem_eval x c z hb
    have hp := Aff.eval_parity (remA x c) z hs
    have hh := Aff.eval_half (remA x c) z hs
    simp only [ASig.eval,ordinary]
    rw [← hr,hp,if_pos he]
    simp [Aff.eval_addC,hh]
  | odd c hb hs ho =>
    have hr := rem_eval x c z hb
    have hp := Aff.eval_parity (remA x c) z hs
    have h9 := Aff.eval_half ((remA x c).addC 9) z (by exact hs)
    have h3 := Aff.eval_half ((remA x c).addC 3) z (by exact hs)
    simp only [ASig.eval,ordinary]
    rw [← hr,hp,if_neg ho]
    simp [h9,h3,Aff.eval_addC]

/-- A checked step may contain an arbitrary safe top expansion, not merely
    an ordinary fixed-length suffix. Every guard is uniform in z. -/
inductive SymDrive : ASig → List Aff → List Aff → Option Aff → Prop
  | quiet (a : Aff) : SymDrive .quiet [a] [a] none
  | add (a n : Aff) : SymDrive (.add n) [a] [a.plus n] none
  | top (a c w : Aff) (v : Nat)
      (hq : (a.plus c).addC 2 = w.scale (2^v))
      (hw : w.base%2=1) (hp : 3≤w.base) (hs : w.slope%2=0) :
      SymDrive (.carry c) [a] (affExpand v w) (some (a.plus c))
  | cons {a a' b : Aff} {bs ys : List Aff} {e e' : ASig} {p : Option Aff}
      (h1 : SymOrd a e a' e') (h2 : SymDrive e' (b::bs) ys p) :
      SymDrive e (a::b::bs) (a'::ys) p

theorem SymDrive.sound {e : ASig} {xs ys : List Aff} {p : Option Aff}
    (h : SymDrive e xs ys p) (z : Nat) :
    drive (e.eval z) (xs.map (fun a => a.eval z)) =
      (ys.map (fun a => a.eval z),p.map (fun a => a.eval z)) := by
  induction h with
  | quiet a => rfl
  | add a n => simp [drive,ASig.eval]
  | top a c w v hq hw hp hs =>
    have he := congrArg (fun x : Aff => x.eval z) hq
    simp only [Aff.eval_addC,Aff.eval_plus,Aff.eval_scale] at he
    have hodd : w.eval z%2=1 := (Aff.eval_parity w z hs).trans hw
    have hpos : 3≤w.eval z := Nat.le_trans hp (Aff.le_eval w z)
    have hP : a.eval z+c.eval z=2^v*w.eval z-2 := by omega
    have ht : G16.top (a.eval z+c.eval z) (a.eval z+c.eval z) =
        natExpand v (w.eval z) := by
      rw [hP]
      exact top_expand v _ _ hodd hpos (Nat.le_refl _)
    simp only [ASig.eval,List.map_cons,List.map_nil,drive,Option.map_some,
      Aff.eval_plus,ht,map_expand v w z hs hp]
  | cons h1 h2 ih =>
    simp only [List.map_cons] at ih
    simp only [List.map_cons,drive_cons,h1.sound z,ih]

def driveWord : List Nat → List Signal → List Nat × List (Option Nat)
  | xs, [] => (xs,[])
  | xs,e::es =>
    let d := drive e xs
    let r := driveWord d.1 es
    (r.1,d.2::r.2)

inductive SymRun : List Aff → List ASig → List Aff → List (Option Aff) → Prop
  | nil (xs : List Aff) : SymRun xs [] xs []
  | cons {xs ys zs : List Aff} {e : ASig} {es : List ASig}
      {p : Option Aff} {ps : List (Option Aff)}
      (h1 : SymDrive e xs ys p) (h2 : SymRun ys es zs ps) :
      SymRun xs (e::es) zs (p::ps)

theorem SymRun.sound {xs ys : List Aff} {es : List ASig}
    {ps : List (Option Aff)} (h : SymRun xs es ys ps) (z : Nat) :
    driveWord (xs.map (fun a => a.eval z)) (es.map (fun e => e.eval z)) =
      (ys.map (fun a => a.eval z),ps.map (fun p => p.map (fun a => a.eval z))) := by
  induction h with
  | nil xs => rfl
  | cons h1 h2 ih => simp only [List.map_cons,driveWord,h1.sound z,ih]

/-- A final gate observation requires no assumption on the gate's valuation
    or on its continuation. This is the noncircular terminal certificate. -/
inductive SymGate : ASig → List Aff → Aff → Prop
  | top (a c : Aff) : SymGate (.carry c) [a] (a.plus c)
  | cons {a a' b : Aff} {bs : List Aff} {e e' : ASig} {p : Aff}
      (h1 : SymOrd a e a' e') (h2 : SymGate e' (b::bs) p) :
      SymGate e (a::b::bs) p

theorem SymGate.gate_sound {e : ASig} {xs : List Aff} {p : Aff}
    (h : SymGate e xs p) (z : Nat) :
    (drive (e.eval z) (xs.map (fun a => a.eval z))).2 = some (p.eval z) := by
  induction h with
  | top a c => simp [ASig.eval,drive]
  | cons h1 h2 ih =>
    simp only [List.map_cons] at ih
    simp only [List.map_cons,drive_cons,h1.sound z,ih]

/-- A single residue obstruction applies to every evaluation of a gate. -/
theorem affine_no_power (a : Aff) (d : Nat) (hs : a.slope%d=0)
    (h : ∀ k : Nat, 2^k%d≠(a.base+2)%d) :
    ∀ z k : Nat, a.eval z+2≠2^k := by
  intro z k he
  apply h k
  rw [← he]
  have hm : (a.slope*z)%d=0 := by
    rw [Nat.mul_mod,hs,Nat.zero_mul,Nat.zero_mod]
  unfold Aff.eval
  rw [show a.base+a.slope*z+2=a.base+2+a.slope*z by omega,
    Nat.add_mod,hm,Nat.add_zero,Nat.mod_mod]

end Agent27.G16.MultiBirth

#print axioms Agent27.G16.MultiBirth.top_expand
#print axioms Agent27.G16.MultiBirth.SymOrd.sound
#print axioms Agent27.G16.MultiBirth.SymDrive.sound
#print axioms Agent27.G16.MultiBirth.SymRun.sound
#print axioms Agent27.G16.MultiBirth.affine_no_power

#print axioms Agent27.G16.MultiBirth.SymGate.gate_sound
