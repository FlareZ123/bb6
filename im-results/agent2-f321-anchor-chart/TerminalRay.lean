import PeriodicGrowth
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321TerminalRay
open BB6.Agent31F321Density
open BB6.Agent2F321Presburger
open BB6.Agent2F321Periodic

/-- Algebraic action of a word without source guards. -/
def stepXY : HF → Int → Int → Int × Int
  | .high,x,v => (x+1,2*v)
  | .far,x,v => (x+6,4*v-3*x+6)

def runXY : List HF → Int → Int → Int × Int
  | [],x,v => (x,v)
  | z::w,x,v => runXY w (stepXY z x v).1 (stepXY z x v).2

theorem runXY_profile (w : List HF) (x v : Int) :
    runXY w x v=(x+(compile w).S,(compile w).P*v-(compile w).Q*x+(compile w).K) := by
  induction w generalizing x v with
  | nil => simp [runXY,compile,Profile.empty]
  | cons z w ih =>
    cases z <;> simp only [runXY,stepXY,ih,compile,Profile.prepend,Prod.mk.injEq]
    · constructor
      · omega
      · simp only [Int.mul_add,Int.mul_assoc]
        rw [show (compile w).P*(2*v)=2*((compile w).P*v) by ac_rfl]
        omega
    · constructor
      · omega
      · simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.mul_assoc]
        rw [show (compile w).P*(4*v)=4*((compile w).P*v) by ac_rfl,
            show (compile w).P*(3*x)=3*((compile w).P*x) by ac_rfl,
            Int.mul_comm (compile w).P 6,Int.mul_comm (compile w).Q 6]
        omega

theorem compile_bounds (w : List HF) : 0≤(compile w).Q ∧ (compile w).Q<(compile w).P := by
  induction w with
  | nil => decide
  | cons z w ih => cases z <;> simp only [compile,Profile.prepend] <;> omega

def terminalEq (w : List HF) (x v : Int) : Prop :=
  (2*(compile w).Q+1)*x - 2*(compile w).P*v = 2*(compile w).K-(compile w).S

theorem terminalEq_iff (w : List HF) (x v : Int) : terminalEq w x v ↔
    (runXY w x v).1=2*(runXY w x v).2 := by
  unfold terminalEq
  rw [runXY_profile]
  simp only [Int.add_mul,Int.mul_sub,Int.mul_add,Int.one_mul,Int.mul_assoc]
  omega

theorem terminalEq_step (z : HF) (w : List HF) (x v : Int) :
    terminalEq (z::w) x v ↔ terminalEq w (stepXY z x v).1 (stepXY z x v).2 := by
  rw [terminalEq_iff,terminalEq_iff]
  rfl

def ValidXY (x v : Int) : Prop := 3≤v ∧ v+2≤x

def GuardXY : HF → Int → Int → Prop
  | .high,x,v => 2*v+1≤x
  | .far,x,v => 3*x-2≤4*v

def aOf (x v : Int) : Nat := (x-v-2).toNat
def dOf (v : Int) : Nat := (v-3).toNat

theorem valid_coordinates {x v : Int} (h : ValidXY x v) :
    X (aOf x v) (dOf v)=x ∧ V (aOf x v) (dOf v)=v := by
  unfold ValidXY at h
  unfold X V aOf dOf
  rw [Int.toNat_of_nonneg (show 0≤x-v-2 by omega),Int.toNat_of_nonneg (show 0≤v-3 by omega)]
  omega

theorem step_valid {z : HF} {x v : Int} (h : ValidXY x v) (hg : GuardXY z x v) :
    ValidXY (stepXY z x v).1 (stepXY z x v).2 := by
  cases z <;> simp only [GuardXY,ValidXY,stepXY] at * <;> omega

theorem step_realizes {z : HF} {x v : Int} (h : ValidXY x v) (hg : GuardXY z x v) :
    z.source.realizes (aOf x v) (dOf v)
      (aOf (stepXY z x v).1 (stepXY z x v).2) (dOf (stepXY z x v).2) := by
  have h' := step_valid h hg
  have hc := valid_coordinates h
  have hc' := valid_coordinates h'
  unfold X V at hc hc'
  cases z <;> simp only [HF.source,Branch.realizes,Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval,GuardXY,stepXY] at * <;> omega

/-- Eventual validity of a linear integer inequality with positive slope. -/
private theorem linear_eventually (b s : Int) (hs : 1≤s) (n : Nat) (hn : b.natAbs+1≤n) :
    1≤b+s*(n:Int) := by
  have hm := Int.mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg n)
  rw [Int.one_mul] at hm
  omega

/-- Every integer point on the terminal line of a word extends to a legal
    unbounded ray. The result has no guard approximation: the source WordRun
    is built at every sufficiently large integer parameter. -/
theorem terminal_ray_legal (w : List HF) (x v : Int) (he : terminalEq w x v) :
    ∃ N : Nat, ∀ n : Nat, N≤n →
      let xx := x+2*(compile w).P*(n:Int)
      let vv := v+(2*(compile w).Q+1)*(n:Int)
      ValidXY xx vv ∧ ∃ A D : Nat, WordRun w (aOf xx vv) (dOf vv) A D ∧ A=D+1 := by
  induction w generalizing x v with
  | nil =>
    simp only [terminalEq,compile,Profile.empty,Int.zero_add,Int.one_mul,Int.mul_one,Int.mul_zero,Int.zero_sub,Int.neg_zero] at he ⊢
    refine ⟨max (v-3).natAbs (x-v-2).natAbs+1,?_⟩
    intro n hn
    have h1 := linear_eventually (v-3) 1 (by decide) n (by omega)
    have h2 := linear_eventually (x-v-2) 1 (by decide) n (by omega)
    simp only [Int.one_mul] at h1 h2
    have hv : ValidXY (x+2*(n:Int)) (v+(n:Int)) := by unfold ValidXY; omega
    refine ⟨hv,_,_,WordRun.nil _ _,?_⟩
    have hc := valid_coordinates hv
    unfold X V at hc
    omega
  | cons z w ih =>
    obtain ⟨N,hN⟩ := ih (stepXY z x v).1 (stepXY z x v).2 ((terminalEq_step z w x v).mp he)
    have hb := compile_bounds w
    cases z with
    | high =>
      refine ⟨max N (max (v-3).natAbs (x-2*v-1).natAbs+1),?_⟩
      intro n hn
      simp only [compile,Profile.prepend]
      let xx := x+2*(2*(compile w).P)*(n:Int)
      let vv := v+(2*(compile w).Q+1)*(n:Int)
      change ValidXY xx vv ∧ ∃ A D, WordRun (.high::w) (aOf xx vv) (dOf vv) A D ∧ A=D+1
      have h1 := linear_eventually (v-3) (2*(compile w).Q+1) (by omega) n (by omega)
      have h2 := linear_eventually (x-2*v-1) (4*(compile w).P-2*(2*(compile w).Q+1)) (by omega) n (by omega)
      have hg : GuardXY .high xx vv := by
        dsimp [GuardXY,xx,vv]
        simp only [Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.one_mul] at h2 ⊢
        omega
      have hv : ValidXY xx vv := by
        unfold ValidXY; unfold GuardXY at hg
        dsimp [vv] at *
        omega
      obtain ⟨hv',A,D,hr,ht⟩ := hN (2*n) (by omega)
      simp only [stepXY,Int.natCast_mul] at hr
      change WordRun w (aOf (x+1+2*(compile w).P*(2*(n:Int))) (2*v+(2*(compile w).Q+1)*(2*(n:Int)))) (dOf (2*v+(2*(compile w).Q+1)*(2*(n:Int)))) A D at hr
      have hx' : (stepXY .high xx vv).1=x+1+2*(compile w).P*(2*(n:Int)) := by
        dsimp [stepXY,xx]; rw [show 2*(2*(compile w).P)*(n:Int)=2*(compile w).P*(2*(n:Int)) by ac_rfl]; omega
      have hv' : (stepXY .high xx vv).2=2*v+(2*(compile w).Q+1)*(2*(n:Int)) := by
        dsimp [stepXY,vv]; simp only [Int.mul_add]; congr 1; ac_rfl
      rw [←hx',←hv'] at hr
      exact ⟨hv,A,D,WordRun.cons (step_realizes hv hg) hr,ht⟩
    | far =>
      refine ⟨max N (max (v-3).natAbs (max (x-v-2).natAbs (4*v-3*x+2).natAbs)+1),?_⟩
      intro n hn
      simp only [compile,Profile.prepend]
      let xx := x+2*(4*(compile w).P)*(n:Int)
      let vv := v+(2*((compile w).Q+3*(compile w).P)+1)*(n:Int)
      change ValidXY xx vv ∧ ∃ A D, WordRun (.far::w) (aOf xx vv) (dOf vv) A D ∧ A=D+1
      have h1 := linear_eventually (v-3) (2*((compile w).Q+3*(compile w).P)+1) (by omega) n (by omega)
      have h2 := linear_eventually (x-v-2) (2*(4*(compile w).P)-(2*((compile w).Q+3*(compile w).P)+1)) (by omega) n (by omega)
      have h3 := linear_eventually (4*v-3*x+2) (4*(2*((compile w).Q+3*(compile w).P)+1)-3*(2*(4*(compile w).P))) (by omega) n (by omega)
      have hv : ValidXY xx vv := by
        unfold ValidXY; dsimp [xx,vv]
        simp only [Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.one_mul] at h1 h2 ⊢
        omega
      have hg : GuardXY .far xx vv := by
        dsimp [GuardXY,xx,vv]
        simp only [Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.one_mul] at h3 ⊢
        omega
      obtain ⟨hv',A,D,hr,ht⟩ := hN (4*n) (by omega)
      simp only [stepXY,Int.natCast_mul] at hr
      change WordRun w (aOf (x+6+2*(compile w).P*(4*(n:Int))) (4*v-3*x+6+(2*(compile w).Q+1)*(4*(n:Int)))) (dOf (4*v-3*x+6+(2*(compile w).Q+1)*(4*(n:Int)))) A D at hr
      have hx' : (stepXY .far xx vv).1=x+6+2*(compile w).P*(4*(n:Int)) := by
        dsimp [stepXY,xx]; rw [show 2*(4*(compile w).P)*(n:Int)=2*(compile w).P*(4*(n:Int)) by ac_rfl]; omega
      have hv' : (stepXY .far xx vv).2=4*v-3*x+6+(2*(compile w).Q+1)*(4*(n:Int)) := by
        dsimp [stepXY,vv,xx]
        simp only [Int.mul_add,Int.add_mul,Int.mul_assoc]
        rw [show (compile w).Q*(4*(n:Int))=4*((compile w).Q*(n:Int)) by ac_rfl]
        omega
      rw [←hx',←hv'] at hr
      exact ⟨hv,A,D,WordRun.cons (step_realizes hv hg) hr,ht⟩

/-- Multiplication by an odd integer is onto modulo every dyadic modulus. -/
theorem odd_mul_solve (a b : Int) (ha : a%2=1) (n : Nat) :
    ∃ u z : Int, a*u-b=(2:Int)^n*z := by
  induction n with
  | zero => exact ⟨0,-b,by simp⟩
  | succ n ih =>
    obtain ⟨u,z,hz⟩ := ih
    have hpar : (z+a*(z%2))%2=0 := by
      rw [Int.add_emod,Int.mul_emod,ha]
      omega
    have hdiv : z+a*(z%2)=2*((z+a*(z%2))/2) := by omega
    refine ⟨u+(2:Int)^n*(z%2),(z+a*(z%2))/2,?_⟩
    rw [Int.pow_succ,Int.mul_assoc,←hdiv,Int.mul_add,Int.mul_add]
    rw [show a*((2:Int)^n*(z%2))=(2:Int)^n*(a*(z%2)) by ac_rfl]
    omega

/-- Every algebraic terminal congruence has an integer base lift in the same
    residue class; the dyadic denominator and odd coefficient are coprime. -/
theorem terminal_base_lift (w : List HF) (x v M : Int)
    (hc : M ∣ (2*(compile w).K-(compile w).S)-((2*(compile w).Q+1)*x-2*(compile w).P*v)) :
    ∃ x0 v0 : Int, terminalEq w x0 v0 ∧ M ∣ x0-x ∧ M ∣ v0-v := by
  obtain ⟨b,hb⟩ := hc
  obtain ⟨u,z,hz⟩ := odd_mul_solve (2*(compile w).Q+1) b (by omega) (bitLength w+1)
  rw [Int.pow_succ,←compile_P,Int.mul_comm (compile w).P 2] at hz
  refine ⟨x+M*u,v+M*z,?_,⟨u,by omega⟩,⟨z,by omega⟩⟩
  unfold terminalEq
  let A := 2*(compile w).Q+1
  let B := 2*(compile w).P
  have he : A*u-B*z=b := by dsimp [A,B] at *; omega
  change A*(x+M*u)-B*(v+M*z)=2*(compile w).K-(compile w).S
  calc
    _ = A*x-B*v+M*(A*u-B*z) := by
      rw [Int.mul_add,Int.mul_add,Int.mul_sub]
      rw [show A*(M*u)=M*(A*u) by ac_rfl,show B*(M*z)=M*(B*z) by ac_rfl]
      omega
    _ = _ := by rw [he]; dsimp [A,B]; omega

/-- The ray can be restricted to an arbitrary positive modulus without
    losing its unbounded genuine terminal-reaching tail. -/
theorem terminal_residue_ray (w : List HF) (x v : Int) (M : Nat) (hM : 0<M)
    (hc : (M:Int) ∣ (2*(compile w).K-(compile w).S)-((2*(compile w).Q+1)*x-2*(compile w).P*v)) :
    ∃ x0 v0 : Int, ∃ N : Nat, ∀ n : Nat, N≤n →
      let xx := x0+2*(compile w).P*(M:Int)*(n:Int)
      let vv := v0+(2*(compile w).Q+1)*(M:Int)*(n:Int)
      ValidXY xx vv ∧ (M:Int) ∣ xx-x ∧ (M:Int) ∣ vv-v ∧
      ∃ A D : Nat, WordRun w (aOf xx vv) (dOf vv) A D ∧ A=D+1 := by
  obtain ⟨x0,v0,he,hx,hv⟩ := terminal_base_lift w x v M hc
  obtain ⟨N,hN⟩ := terminal_ray_legal w x0 v0 he
  refine ⟨x0,v0,N,?_⟩
  intro n hn
  have hmul := Nat.mul_le_mul_right n (show 1≤M by omega)
  rw [Nat.one_mul] at hmul
  obtain ⟨hvalid,A,D,hr,ht⟩ := hN (M*n) (Nat.le_trans hn hmul)
  dsimp at hvalid hr ⊢
  simp only [←Int.mul_assoc] at hvalid hr
  refine ⟨hvalid,?_,?_,A,D,hr,ht⟩
  · obtain ⟨b,hb⟩ := hx
    refine ⟨b+2*(compile w).P*(n:Int),?_⟩
    rw [Int.mul_add,show (M:Int)*(2*(compile w).P*(n:Int))=2*(compile w).P*(M:Int)*(n:Int) by ac_rfl]
    omega
  · obtain ⟨b,hb⟩ := hv
    refine ⟨b+(2*(compile w).Q+1)*(n:Int),?_⟩
    rw [Int.mul_add,show (M:Int)*((2*(compile w).Q+1)*(n:Int))=(2*(compile w).Q+1)*(M:Int)*(n:Int) by ac_rfl]
    omega

/-- Algebraic binary profile under concatenation. -/
theorem compile_append (u w : List HF) :
    (compile (u++w)).P=(compile u).P*(compile w).P ∧
    (compile (u++w)).Q=(compile u).Q*(compile w).P+(compile w).Q := by
  induction u with
  | nil => simp [compile,Profile.empty]
  | cons z u ih =>
    cases z <;> simp only [List.cons_append,compile,Profile.prepend,ih.1,ih.2,Int.add_mul,Int.mul_assoc] <;> constructor <;> first | exact True.intro | ac_rfl

/-- The exact terminal-ray direction after any extension of a prefix lies
    strictly inside that prefix's binary interval. This is stated without
    rationals or reals, by clearing the positive denominators. -/
theorem prefix_direction_bounds (u w : List HF) :
    2*(compile u).Q*(compile (u++w)).P < (2*(compile (u++w)).Q+1)*(compile u).P ∧
    (2*(compile (u++w)).Q+1)*(compile u).P < 2*((compile u).Q+1)*(compile (u++w)).P := by
  have hu := compile_bounds u
  have hw := compile_bounds w
  have hc := compile_append u w
  have h1 := Int.mul_pos (show 0<2*(compile w).Q+1 by omega) (show 0<(compile u).P by omega)
  have h2 := Int.mul_pos (show 0<2*(compile w).P-2*(compile w).Q-1 by omega) (show 0<(compile u).P by omega)
  rw [hc.1,hc.2]
  simp only [Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.one_mul] at h1 h2 ⊢
  rw [show (compile u).Q*((compile w).P*(compile u).P)=(compile u).Q*((compile u).P*(compile w).P) by ac_rfl,
      Int.mul_comm (compile w).Q (compile u).P,Int.mul_comm (compile w).P (compile u).P] at *
  omega

#print axioms runXY_profile
#print axioms terminal_ray_legal
#print axioms terminal_base_lift
#print axioms terminal_residue_ray
#print axioms prefix_direction_bounds
end BB6.Agent2F321TerminalRay
