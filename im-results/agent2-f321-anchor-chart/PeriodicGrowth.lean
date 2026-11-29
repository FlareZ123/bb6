import PresburgerPullback
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321Periodic
open BB6.Agent31F321Density
open BB6.Agent2F321Presburger

/-- A two-counter rank and shifted second counter. -/
def X (a d : Nat) : Int := (a:Int)+d+5
def V (_a d : Nat) : Int := (d:Int)+3

theorem coordinate_bounds (a d : Nat) : 3≤V a d ∧ V a d+2≤X a d := by
  simp [X,V]; omega

inductive HF where | high | far deriving Repr, DecidableEq

def HF.source : HF → Branch
  | .high => .high
  | .far => .far

inductive WordRun : List HF → Nat → Nat → Nat → Nat → Prop where
  | nil (a d : Nat) : WordRun [] a d a d
  | cons {z w a d A D B C} : z.source.realizes a d A D →
      WordRun w A D B C → WordRun (z::w) a d B C

/-- The affine matrix of the chronological binary code, using one zero bit for
High and two one bits for Far. P is the power of two; Q is the code value. -/
structure Profile where
  P : Int
  Q : Int
  K : Int
  S : Int
  deriving Repr

def Profile.empty : Profile := ⟨1,0,0,0⟩

def Profile.prepend (z : HF) (p : Profile) : Profile :=
  match z with
  | .high => ⟨2*p.P,p.Q,p.K-p.Q,p.S+1⟩
  | .far => ⟨4*p.P,p.Q+3*p.P,p.K+6*p.P-6*p.Q,p.S+6⟩

def compile : List HF → Profile
  | [] => .empty
  | z::w => (compile w).prepend z

def bitLength : List HF → Nat
  | [] => 0
  | .high::w => 1+bitLength w
  | .far::w => 2+bitLength w

def farCount : List HF → Nat
  | [] => 0
  | .high::w => farCount w
  | .far::w => 1+farCount w

theorem compile_P (w : List HF) : (compile w).P=2^(bitLength w) := by
  induction w with
  | nil => rfl
  | cons z w ih => cases z <;> simp [compile,Profile.prepend,bitLength,ih,Int.pow_add] <;> omega

theorem compile_S (w : List HF) : (compile w).S=(bitLength w:Int)+4*(farCount w:Int) := by
  induction w with
  | nil => rfl
  | cons z w ih => cases z <;> simp [compile,Profile.prepend,bitLength,farCount,ih] <;> omega

theorem compile_mod3 (w : List HF) : (compile w).Q%3=0 ∧ (compile w).K%3=0 := by
  induction w with
  | nil => decide
  | cons z w ih => cases z <;> simp [compile,Profile.prepend] <;> omega

theorem profile_of_word {w a d A D} (h : WordRun w a d A D) :
    X A D=X a d+(compile w).S ∧
    V A D=(compile w).P*V a d-(compile w).Q*X a d+(compile w).K := by
  induction h with
  | nil => simp [compile,Profile.empty,X,V]
  | @cons z w a d A D B C hstep ht ih =>
      cases z with
      | high =>
        simp [HF.source,Branch.realizes,Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval] at hstep
        have hX : X A D=X a d+1 := by unfold X; omega
        have hV : V A D=2*V a d := by unfold V; omega
        rw [hX,hV] at ih
        simp only [compile,Profile.prepend]
        constructor
        · omega
        · rw [ih.2]
          simp only [Int.mul_add,Int.mul_assoc]
          rw [show (compile w).P*(2*V a d)=2*((compile w).P*V a d) by ac_rfl]
          omega
      | far =>
        simp [HF.source,Branch.realizes,Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval] at hstep
        have hX : X A D=X a d+6 := by unfold X; omega
        have hV : V A D=4*V a d-3*X a d+6 := by unfold X V; omega
        rw [hX,hV] at ih
        simp only [compile,Profile.prepend]
        constructor
        · omega
        · rw [ih.2]
          simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.mul_assoc]
          rw [show (compile w).P*(4*V a d)=4*((compile w).P*V a d) by ac_rfl,
              show (compile w).P*(3*X a d)=3*((compile w).P*X a d) by ac_rfl,
              Int.mul_comm (compile w).P 6,Int.mul_comm (compile w).Q 6]
          omega

/-- The authentic nonzero-mod-three condition is preserved by every source move. -/
theorem mod3_preserved {a d A D : Nat} (hn : V a d%3≠0) (hm : CounterMove a d A D) : V A D%3≠0 := by
  unfold V at *
  cases hm <;> omega

theorem path_mod3 {n a d A D : Nat} (hn : V a d%3≠0) (hm : Path n a d A D) : V A D%3≠0 := by
  induction hm with
  | nil => exact hn
  | cons hs ht ih => exact ih (mod3_preserved hn hs)

/-- Constant difference for a bounded-growth affine orbit. The hypothesis
on e is deliberately abstract: this lemma is reusable for other counters. -/
private theorem pow_two_linear (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem no_exponential_linear (P C : Nat) (hP : 2≤P) :
    ∃ n, C*(n+1)<P^n := by
  let k := 2*C+1
  refine ⟨2*k,?_⟩
  have h1 := pow_two_linear k
  have h2 : (k+1)*(k+1)≤2^k*2^k := Nat.mul_le_mul h1 h1
  have h3 : C*(2*k+1)<(k+1)*(k+1) := by
    have h4 : 2*C≤k := by dsimp [k]; omega
    have h5 : 2*C*k≤k*k := Nat.mul_le_mul_right k h4
    have h6 : C≤k := by omega
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
    rw [show C*(2*k)=2*C*k by ac_rfl]
    omega
  have hp := Nat.pow_le_pow_left hP (2*k)
  rw [show (2:Nat)^(2*k)=2^k*2^k by rw [Nat.two_mul,Nat.pow_add]] at hp
  exact Nat.lt_of_lt_of_le h3 (Nat.le_trans h2 hp)

/-- An integral exponentially recurrent sequence with a uniform linear
absolute-value bound must be identically zero. -/
theorem exponential_zero (P : Int) (C : Nat) (e : Nat → Int)
    (hP : 2≤P) (hrec : ∀ n, e (n+1)=P*e n)
    (hbound : ∀ n, (e n).natAbs≤C*(n+1)) : ∀ n, e n=0 := by
  have hpow : ∀ n, (e n).natAbs=P.natAbs^n*(e 0).natAbs := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [hrec,Int.natAbs_mul,ih,Nat.pow_succ]; ac_rfl
  have hzero : e 0=0 := by
    apply Classical.byContradiction
    intro hn
    have hab : 0<(e 0).natAbs := Int.natAbs_pos.mpr hn
    have hp : 2≤P.natAbs := by
      have h := Int.natAbs_of_nonneg (show 0≤P by omega)
      omega
    obtain ⟨n,hgt⟩ := no_exponential_linear P.natAbs C hp
    have hmul := Nat.mul_le_mul_left (P.natAbs^n) (show 1≤(e 0).natAbs by omega)
    rw [Nat.mul_one,←hpow] at hmul
    have hb := hbound n
    omega
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih => rw [hrec,ih,Int.mul_zero]

/-- Affine orbit lemma: if rank grows by S and V stays below rank, then the
first difference is forced to be the fixed point QS/(P-1). -/
theorem affine_delta (P Q K S : Int) (x v : Nat → Int)
    (hP : 2≤P) (hS : 0≤S) (_hQ : 0≤Q)
    (hx : ∀ n, x (n+1)=x n+S)
    (hv : ∀ n, v (n+1)=P*v n-Q*x n+K)
    (hpos : ∀ n, 0≤v n ∧ v n≤x n) :
    ∀ n, (P-1)*(v (n+1)-v n)=Q*S := by
  let e : Nat → Int := fun n => (P-1)*(v (n+1)-v n)-Q*S
  have hrec : ∀ n, e (n+1)=P*e n := by
    intro n
    dsimp [e]
    rw [hv (n+1),hv n,hx n]
    -- use the recurrence at n twice only where needed; expand products
    simp only [Int.mul_sub,Int.mul_add,Int.sub_mul,Int.one_mul]
    omega
  have hxform : ∀ n, x n=x 0+S*(n:Int) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [hx,ih,Int.natCast_succ,Int.mul_add,Int.mul_one]; omega
  have hvbound : ∀ n, (v n).natAbs≤(x 0).natAbs+S.natAbs*n := by
    intro n
    have ha := Int.natAbs_of_nonneg (hpos n).1
    have hb := Int.natAbs_of_nonneg (show 0≤x 0 by have h:=hpos 0; omega)
    have hs := Int.natAbs_of_nonneg hS
    have hc := (hpos n).2
    rw [hxform] at hc
    have hmul : ((S.natAbs*n:Nat):Int)=S*(n:Int) := by simp [Int.natCast_mul,hs]
    omega
  let C := (P-1).natAbs*(2*(x 0).natAbs+3*S.natAbs)+(Q*S).natAbs
  have hbound : ∀ n, (e n).natAbs≤C*(n+1) := by
    intro n
    have h1 := hvbound (n+1)
    have h2 := hvbound n
    have h3 := Int.natAbs_sub_le (v (n+1)) (v n)
    have hd : (v (n+1)-v n).natAbs≤(2*(x 0).natAbs+3*S.natAbs)*(n+1) := by
      have hsn : S.natAbs*n ≤ S.natAbs*(n+1) := Nat.mul_le_mul_left _ (by omega)
      have hx1 : 2*(x 0).natAbs ≤ (2*(x 0).natAbs)*(n+1) := by
        simpa using Nat.mul_le_mul_left (2*(x 0).natAbs) (show 1≤n+1 by omega)
      have hs2 : 2*(S.natAbs*(n+1)) ≤ (3*S.natAbs)*(n+1) := by
        rw [Nat.mul_assoc]; omega
      rw [Nat.add_mul]
      omega
    have hp := Nat.mul_le_mul_left (P-1).natAbs hd
    have he := Int.natAbs_sub_le ((P-1)*(v (n+1)-v n)) (Q*S)
    rw [Int.natAbs_mul] at he
    have hq := Nat.mul_le_mul_left (Q*S).natAbs (show 1≤n+1 by omega)
    rw [Nat.mul_one] at hq
    dsimp [e,C]
    calc
      _ ≤ (P-1).natAbs*(v (n+1)-v n).natAbs+(Q*S).natAbs := he
      _ ≤ (P-1).natAbs*((2*(x 0).natAbs+3*S.natAbs)*(n+1))+(Q*S).natAbs*(n+1) := Nat.add_le_add hp hq
      _ = _ := by rw [Nat.add_mul ((P-1).natAbs * (2*(x 0).natAbs+3*S.natAbs)), Nat.mul_assoc]
  have hz := exponential_zero P C e hP hrec hbound
  intro n
  have h := hz n
  dsimp [e] at h
  omega

/-- A repeated word with odd binary-code length cannot be followed forever
from a source state with nonzero shifted second counter modulo three. -/
theorem odd_period_impossible (P Q K S : Int) (x v : Nat → Int)
    (hP : 2≤P) (hS : 0≤S) (hQ : 0≤Q)
    (hx : ∀ n, x (n+1)=x n+S)
    (hv : ∀ n, v (n+1)=P*v n-Q*x n+K)
    (hpos : ∀ n, 0≤v n ∧ v n≤x n)
    (hmod : P%3=2 ∧ Q%3=0 ∧ K%3=0)
    (hn : v 0%3≠0) : False := by
  have h := affine_delta P Q K S x v hP hS hQ hx hv hpos
  have he : (P-1)*(v 1-v 0)=(P-1)*(v 2-v 1) := by
    rw [h 0,h 1]
  have hdiff := Int.eq_of_mul_eq_mul_left (show P-1≠0 by omega) he
  have h1 := hv 0
  have h2 := hv 1
  have hp0 := Int.mul_emod P (v 0) 3
  have hp1 := Int.mul_emod P (v 1) 3
  have hq0 := Int.mul_emod Q (x 0) 3
  have hq1 := Int.mul_emod Q (x 1) 3
  rw [hmod.1] at hp0 hp1
  rw [hmod.2.1] at hq0 hq1
  simp only [Int.zero_mul,Int.zero_emod] at hq0 hq1
  change v 1=P*v 0-Q*x 0+K at h1
  change v 2=P*v 1-Q*x 1+K at h2
  change v 1-v 0=v 2-v 1 at hdiff
  have hv1 : v 1%3=(2*(v 0%3))%3 := by
    rw [h1,Int.add_emod,Int.sub_emod,hp0,hq0,hmod.2.2]
    simp
  have hv2 : v 2%3=(2*(v 1%3))%3 := by
    rw [h2,Int.add_emod,Int.sub_emod,hp1,hq1,hmod.2.2]
    simp
  have hc := congrArg (fun z:Int=>z%3) hdiff
  rw [Int.sub_emod (v 1) (v 0),Int.sub_emod (v 2) (v 1)] at hc
  omega

#print axioms profile_of_word
#print axioms path_mod3
#print axioms affine_delta
#print axioms odd_period_impossible
end BB6.Agent2F321Periodic
