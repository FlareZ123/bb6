import Lean
namespace BB6.Agent2F321WordAffine
inductive Letter where
  | high
  | far
  deriving DecidableEq, Repr

structure Coeff where
  p : Int
  q : Int
  cost : Int
  offset : Int
  deriving Repr

def initial : Coeff := ⟨1,0,0,0⟩

def advance (c : Coeff) : Letter → Coeff
  | .high => ⟨2*c.p-1,2*c.q+1,c.cost+1,2*c.offset-c.cost+1⟩
  | .far => ⟨4*c.p,4*c.q,c.cost+6,4*c.offset⟩

def step (l : Letter) (z : Int×Int) : Int×Int :=
  match l with
  | .high => (z.1-z.2+1,2*z.2)
  | .far => (4*z.1,z.2-3*z.1+6)

def run (w : List Letter) (z : Int×Int) : Int×Int :=
  match w with
  | [] => z
  | l::ws => run ws (step l z)

def eval (c : Coeff) (u v : Int) : Int×Int :=
  let x := c.p*u-c.q*v+c.offset
  (x,u+v+c.cost-x)

def coeffs (w : List Letter) : Coeff := w.foldl advance initial

theorem advance_eval (c : Coeff) (l : Letter) (u v : Int) :
    eval (advance c l) u v = step l (eval c u v) := by
  cases l <;> simp only [advance,eval,step,Int.add_mul,Int.sub_mul,Int.mul_assoc,Int.one_mul] <;> congr 1 <;> omega

theorem fold_eval (w : List Letter) (c : Coeff) (u v : Int) :
    eval (w.foldl advance c) u v = run w (eval c u v) := by
  induction w generalizing c with
  | nil => rfl
  | cons l ws ih =>
    rw [List.foldl_cons,ih,advance_eval,run]

theorem run_formula (w : List Letter) (u v : Int) :
    run w (u,v)=eval (coeffs w) u v := by
  unfold coeffs
  rw [fold_eval]
  simp [eval,initial,show u+v-u=v by omega]

theorem fold_pos (w : List Letter) (c : Coeff) (hp : 1≤c.p) (hq : 0≤c.q) :
    1≤(w.foldl advance c).p ∧ 0≤(w.foldl advance c).q := by
  induction w generalizing c with
  | nil => exact ⟨hp,hq⟩
  | cons l ws ih =>
    rw [List.foldl_cons]
    apply ih
    · cases l <;> simp [advance] <;> omega
    · cases l <;> simp [advance] <;> omega

theorem coeff_pos (w : List Letter) : 1≤(coeffs w).p ∧ 0≤(coeffs w).q :=
  fold_pos w initial (by decide) (by decide)

theorem coeffs_snoc (w : List Letter) (l : Letter) :
    coeffs (w++[l])=advance (coeffs w) l := by
  simp [coeffs,List.foldl_append]

theorem high_final_odd (w : List Letter) :
    (coeffs (w++[.high])).p%2=1 := by
  rw [coeffs_snoc]
  simp [advance]

theorem far_final_four (w : List Letter) :
    (coeffs (w++[.far])).p=4*(coeffs w).p := by
  rw [coeffs_snoc]
  rfl

/-- All words have an exact affine inverse-anchor equation. No
division, cancellation or unguarded candidate assertion is used. -/
theorem target_equation {w : List Letter} {A H W C P U V L : Int}
    (hW : W=C*P)
    (hRun : run w (A+H-W,W)=(U,V))
    (hTarget : 7*U+L=16*P) :
    7*(coeffs w).p*A + (L+7*(coeffs w).p*H+7*(coeffs w).offset) =
      (16+7*((coeffs w).p+(coeffs w).q)*C)*P := by
  have he := congrArg Prod.fst ((run_formula w (A+H-W) W).symm.trans hRun)
  change (coeffs w).p*(A+H-W)-(coeffs w).q*W+(coeffs w).offset=U at he
  rw [Int.mul_sub,Int.mul_add,hW,←Int.mul_assoc,←Int.mul_assoc] at he
  have h7 := congrArg (7*·) he
  simp only [Int.mul_add,Int.mul_sub,Int.mul_assoc] at h7
  simp only [Int.add_mul,Int.mul_add,Int.mul_assoc]
  omega

/-- For a fixed suffix word and leading label the candidate anchor is
unique even when the word contains arbitrarily many alternations. -/
theorem target_unique {w : List Letter} {A B H W C P U V U' V' L : Int}
    (hW : W=C*P)
    (ha : run w (A+H-W,W)=(U,V))
    (hb : run w (B+H-W,W)=(U',V'))
    (hta : 7*U+L=16*P) (htb : 7*U'+L=16*P) :
    A=B := by
  have h1 := target_equation hW ha hta
  have h2 := target_equation hW hb htb
  have hp := (coeff_pos w).1
  have hm : 7*(coeffs w).p*A=7*(coeffs w).p*B := by omega
  have hne : 7*(coeffs w).p ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_left hne hm

#print axioms advance_eval
#print axioms run_formula
#print axioms coeff_pos
#print axioms high_final_odd
#print axioms far_final_four
#print axioms target_equation
#print axioms target_unique
end BB6.Agent2F321WordAffine
