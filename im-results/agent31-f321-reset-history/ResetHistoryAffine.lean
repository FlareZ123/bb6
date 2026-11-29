import ResetHistorySeparation
import Lean.Elab.Tactic.Omega

/-! Exact affine reset-history compilation and an unbounded history-indexed
terminal congruence. All endpoints are certified against source guards. -/
namespace BB6.Agent31F321ResetHistory
open BB6.Agent31F321Density
open BB6.Agent2F321AnchorChart

structure Affine where
  slope : Nat
  offset : Int
  deriving DecidableEq, Repr

def Affine.eval (f : Affine) (r : Int) : Int := (f.slope:Int)*r+f.offset

def Affine.comp (f g : Affine) : Affine :=
  ⟨f.slope*g.slope,(f.slope:Int)*g.offset+f.offset⟩

theorem eval_comp (f g : Affine) (r : Int) :
    (f.comp g).eval r=f.eval (g.eval r) := by
  simp [Affine.comp,Affine.eval,Int.natCast_mul,Int.mul_add,Int.mul_assoc,Int.add_assoc]

def resetFactor : ResetKind → Nat
  | .equal => 2
  | _ => 4

def resetConstant : ResetKind → Int
  | .equal => 4
  | _ => 6

def epochAffine (z : EpochCode) (c : Nat) : Affine :=
  let q := endChart (Chart.anchor c) z.1
  ⟨resetFactor z.2*(q.m+1), (resetFactor z.2:Int)*(q.e-q.b-2)+resetConstant z.2⟩

def historyAffine : List EpochCode → Nat → Affine
  | [], _ => ⟨1,0⟩
  | z::zs,c => (historyAffine zs z.2.second).comp (epochAffine z c)

theorem reset_eq {k a d R} (h : Reset k a d R) :
    (R:Int)=(resetFactor k:Int)*(a:Int)+resetConstant k := by
  cases k <;> simp [Reset,resetFactor,resetConstant] at h ⊢ <;> omega

theorem epoch_affine {z r c R} (h : Epoch z r c R) :
    (epochAffine z c).eval r=R := by
  rcases h with ⟨a,d,hw,hr⟩
  have hp := (run_chart (anchor_rep r c) hw).2
  have he := reset_eq hr
  unfold Rep Chart.x Chart.v at hp
  simp only [epochAffine, Affine.eval]
  let q := endChart (Chart.anchor c) z.1
  change ((resetFactor z.2*(q.m+1):Nat):Int)*(r:Int)+
      ((resetFactor z.2:Int)*(q.e-q.b-2)+resetConstant z.2) = (R:Int)
  change (r:Int)+q.e=(a:Int)+(d:Int)+5 ∧ q.b-(q.m:Int)*(r:Int)=(d:Int)+3 at hp
  have ha : (a:Int) = ((q.m:Int)+1)*(r:Int)+q.e-q.b-2 := by
    rw [Int.add_mul,Int.one_mul]
    omega
  rw [he,ha,Int.natCast_mul,Int.natCast_add,Int.natCast_one,Int.mul_assoc]
  simp only [Int.mul_add,Int.mul_sub]
  omega

theorem history_affine {zs r c R C} (h : History zs r c R C) :
    (historyAffine zs c).eval r=R := by
  induction h with
  | nil => simp [historyAffine,Affine.eval]
  | cons he ht ih =>
    rw [historyAffine,eval_comp,epoch_affine he,ih]

theorem epoch_slope_pos (z : EpochCode) (c : Nat) :
    0<(epochAffine z c).slope := by
  unfold epochAffine
  cases z.2 <;> simp [resetFactor] <;> omega

theorem history_slope_pos (zs : List EpochCode) (c : Nat) :
    0<(historyAffine zs c).slope := by
  induction zs generalizing c with
  | nil => simp [historyAffine]
  | cons z zs ih => exact Nat.mul_pos (ih z.2.second) (epoch_slope_pos z c)

/-- Recursive divisibility exponent maintained by forward H/F chart updates. -/
def farTailFrom (t : Nat) : List Letter → Nat
  | [] => t
  | .high::w => farTailFrom 0 w
  | .far::w => farTailFrom (t+1) w

theorem slope_oddPart (q : Chart) (w : List Letter) (t u : Nat)
    (h : q.m+1=4^t*(2*u+1)) :
    ∃ v, (endChart q w).m+1=4^(farTailFrom t w)*(2*v+1) := by
  induction w generalizing q t u with
  | nil => exact ⟨u,h⟩
  | cons z w ih =>
    cases z with
    | high =>
      simp only [endChart,Chart.next,farTailFrom]
      apply ih q.high 0 q.m
      simp [Chart.high]
    | far =>
      simp only [endChart,Chart.next,farTailFrom]
      apply ih q.far (t+1) u
      simp only [Chart.far,Nat.pow_succ]
      have he : 4*q.m+3+1=4*(q.m+1) := by omega
      rw [he,h]
      ac_rfl

def resetBits : ResetKind → Nat
  | .equal => 1
  | _ => 2

def epochBits (z : EpochCode) : Nat :=
  resetBits z.2+2*farTailFrom 0 z.1

def historyBits : List EpochCode → Nat
  | [] => 0
  | z::zs => epochBits z+historyBits zs

theorem resetFactor_eq (k : ResetKind) : resetFactor k=2^resetBits k := by
  cases k <;> decide

theorem epoch_slope_exact (z : EpochCode) (c : Nat) :
    ∃ v, (epochAffine z c).slope=2^epochBits z*(2*v+1) := by
  obtain ⟨v,hv⟩ := slope_oddPart (Chart.anchor c) z.1 0 0 (by rfl)
  refine ⟨v,?_⟩
  simp only [epochAffine,epochBits]
  rw [hv,resetFactor_eq,Nat.pow_add,Nat.pow_mul]
  change 2^resetBits z.2*(4^farTailFrom 0 z.1*(2*v+1)) = 2^resetBits z.2*4^farTailFrom 0 z.1*(2*v+1)
  ac_rfl

theorem history_slope_exact (zs : List EpochCode) (c : Nat) :
    ∃ v, (historyAffine zs c).slope=2^historyBits zs*(2*v+1) := by
  induction zs generalizing c with
  | nil => exact ⟨0,rfl⟩
  | cons z zs ih =>
    obtain ⟨u,hu⟩ := epoch_slope_exact z c
    obtain ⟨v,hv⟩ := ih z.2.second
    refine ⟨u+v+2*(u*v),?_⟩
    simp only [historyAffine,Affine.comp,historyBits,hu,hv,Nat.pow_add]
    have he : (2*u+1)*(2*v+1)=2*(u+v+2*(u*v))+1 := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      have hm : 2*u*(2*v)=2*(2*(u*v)) := by ac_rfl
      rw [hm]
      omega
    rw [←he]
    ac_rfl

theorem history_bits_lower (zs : List EpochCode) : zs.length≤historyBits zs := by
  induction zs with
  | nil => decide
  | cons z zs ih =>
    have h : 1≤resetBits z.2 := by cases z.2 <;> decide
    simp only [List.length_cons,historyBits,epochBits]
    omega

/-- Every history determines its output first coordinate modulo an exact
    power of two, even when the original input is not known. -/
theorem history_output_congruence {zs r c R C} (h : History zs r c R C) :
    (2:Int)^historyBits zs ∣ (R:Int)-(historyAffine zs c).offset := by
  have he := history_affine h
  obtain ⟨v,hv⟩ := history_slope_exact zs c
  refine ⟨(2*(v:Int)+1)*(r:Int),?_⟩
  unfold Affine.eval at he
  rw [hv] at he
  have hc : ((2^historyBits zs*(2*v+1):Nat):Int) = (2:Int)^historyBits zs*(2*(v:Int)+1) := by norm_cast
  rw [hc] at he
  rw [Int.mul_assoc] at he
  omega

/-- A history of at least p binary slope bits gives the analogous modulus 2^p. -/
theorem history_output_congruence_of_le {zs r c R C p}
    (h : History zs r c R C) (hp : p≤historyBits zs) :
    (2:Int)^p ∣ (R:Int)-(historyAffine zs c).offset := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨v,hv⟩ := history_output_congruence h
  refine ⟨(2:Int)^j*v,?_⟩
  rw [hj,Int.pow_add,Int.mul_assoc] at hv
  exact hv

/-- Single-Far dangerous family balance, as proved in SingleFarRootClassification:
    7*R+168*k+190=2^(24*k+27).  A concrete history therefore determines a
    necessary congruence of k with a modulus growing with its own length. -/
theorem danger_history_congruence {zs : List EpochCode} {r c R C k p : Nat}
    (h : History zs r c R C) (hd : 7*R+168*k+190=2^(24*k+27))
    (hp : p≤historyBits zs) (hpow : p≤24*k+27) :
    (2:Int)^p ∣ 168*(k:Int)+7*(historyAffine zs c).offset+190 := by
  obtain ⟨v,hv⟩ := history_output_congruence_of_le h hp
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hpow
  have hd' : 7*(R:Int)+168*(k:Int)+190=(2:Int)^(24*k+27) := by
    have hh := congrArg (fun n : Nat => (n:Int)) hd
    change ((7*R+168*k+190:Nat):Int)=((2^(24*k+27):Nat):Int) at hh
    simpa [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] using hh
  rw [hj,Int.pow_add] at hd'
  refine ⟨(2:Int)^j-7*v,?_⟩
  rw [Int.mul_sub]
  have hv' : 7*((R:Int)-(historyAffine zs c).offset)=7*((2:Int)^p*v) := congrArg (7*·) hv
  rw [Int.mul_sub] at hv'
  have hmul : 7*((2:Int)^p*v)=(2:Int)^p*(7*v) := by ac_rfl
  rw [hmul] at hv'
  omega

#print axioms epoch_affine
#print axioms history_affine
#print axioms epoch_slope_exact
#print axioms history_slope_exact
#print axioms history_output_congruence
#print axioms danger_history_congruence
end BB6.Agent31F321ResetHistory
