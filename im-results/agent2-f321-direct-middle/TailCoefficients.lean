import WordEncoding

namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine

private theorem tail_invariant (w : List Letter) (c : Coeff) (b : Nat)
    (hb : 1≤b) (hq : 2^b≤2*c.q) (hq0 : 0≤c.q)
    (hs : 1≤c.cost) (hsb : c.cost≤3*(b:Int))
    (hf : c.offset≤c.q) (hfl : 0≤c.offset+(c.cost-1)*c.q) :
    let d := w.foldl advance c
    let n := b+wordWeight w
    2^n≤2*d.q ∧ 1≤d.cost ∧ d.cost≤3*(n:Int) ∧
    d.offset≤d.q ∧ 0≤d.offset+(d.cost-1)*d.q := by
  induction w generalizing c b with
  | nil => simpa [wordWeight] using And.intro hq (And.intro hs (And.intro hsb (And.intro hf hfl)))
  | cons l w ih =>
    simp only [List.foldl_cons,wordWeight,List.map_cons,List.sum_cons]
    rw [←Nat.add_assoc]
    change let d := w.foldl advance (advance c l)
           let n := b+bitWeight l+wordWeight w
           2^n≤2*d.q ∧ 1≤d.cost ∧ d.cost≤3*(n:Int) ∧
             d.offset≤d.q ∧ 0≤d.offset+(d.cost-1)*d.q
    apply ih (advance c l) (b+bitWeight l)
    · omega
    · cases l <;> simp only [bitWeight,Int.pow_add,advance] <;> simp <;> omega
    · cases l <;> simp [advance] <;> omega
    · cases l <;> simp [advance] <;> omega
    · cases l <;> simp [advance,bitWeight,Int.natCast_add] <;> omega
    · cases l <;> simp [advance] <;> omega
    · cases l
      · simp only [advance]
        have he : 2*c.offset-c.cost+1+(c.cost+1-1)*(2*c.q+1) =
            2*(c.offset+(c.cost-1)*c.q)+2*c.q+1 := by
          simp only [Int.add_sub_cancel,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_one]
          rw [show c.cost*(2*c.q)=2*(c.cost*c.q) by ac_rfl]
          omega
        omega
      · simp only [advance]
        have he : 4*c.offset+(c.cost+6-1)*(4*c.q) =
            4*(c.offset+(c.cost-1)*c.q)+24*c.q := by
          simp only [Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.one_mul]
          rw [show c.cost*(4*c.q)=4*(c.cost*c.q) by ac_rfl]
          omega
        omega

/-- The complement coefficient has the full tail width. Its signed
offset is at most that coefficient, not merely O(weight*coefficient). -/
theorem high_head_bounds (w : List Letter) :
    let c := coeffs (.high::w)
    let b := wordWeight (.high::w)
    2^b≤2*c.q ∧ c.q<2^b ∧
    1≤c.cost ∧ c.cost≤3*(b:Int) ∧
    -(3*(b:Int))*c.q≤c.offset ∧ c.offset≤c.q := by
  let c := coeffs (.high::w)
  let b := wordWeight (.high::w)
  have h := tail_invariant w (advance initial .high) 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change 2^b≤2*c.q ∧ 1≤c.cost ∧ c.cost≤3*(b:Int) ∧
    c.offset≤c.q ∧ 0≤c.offset+(c.cost-1)*c.q at h
  have hp := coeff_pos (.high::w)
  have hsum := coefficient_sum (.high::w)
  change 1≤c.p ∧ 0≤c.q at hp
  change c.p+c.q=2^b at hsum
  obtain ⟨hq,hs,hsb,hf,hfl⟩ := h
  have hm := Int.mul_le_mul_of_nonneg_right (show c.cost-1≤3*(b:Int) by omega) hp.2
  change 2^b≤2*c.q ∧ c.q<2^b ∧ 1≤c.cost ∧ c.cost≤3*(b:Int) ∧ -(3*(b:Int))*c.q≤c.offset ∧ c.offset≤c.q
  rw [Int.neg_mul]
  rw [Int.sub_mul,Int.one_mul] at hm hfl
  exact ⟨hq,by omega,hs,hsb,by omega,hf⟩

private theorem mod_invariant (w : List Letter) (c : Coeff) (b : Nat)
    (hpar : c.cost%2=(b:Int)%2)
    (hq : c.q%3=c.cost%2) (hf : c.offset%3=c.cost%3) :
    let d := w.foldl advance c
    let n := b+wordWeight w
    d.cost%2=(n:Int)%2 ∧ d.q%3=d.cost%2 ∧ d.offset%3=d.cost%3 := by
  induction w generalizing c b with
  | nil => simpa [wordWeight] using And.intro hpar (And.intro hq hf)
  | cons l w ih =>
    simp only [List.foldl_cons,wordWeight,List.map_cons,List.sum_cons]
    rw [←Nat.add_assoc]
    apply ih (advance c l) (b+bitWeight l)
    · cases l <;> simp [advance,bitWeight,Int.natCast_add] <;> omega
    · by_cases he : c.cost%2=0 <;> cases l <;> simp [advance] <;> omega
    · cases l <;> simp [advance] <;> omega

theorem word_mod_invariant (w : List Letter) :
    let c := coeffs w
    c.cost%2=(wordWeight w:Int)%2 ∧
    c.q%3=c.cost%2 ∧ c.offset%3=c.cost%3 := by
  simpa [coeffs] using mod_invariant w initial 0 (by decide) (by decide) (by decide)

theorem far_prefix_run (r : Nat) (u W : Int) :
    run (List.replicate r .far) (u,W) =
    ((4:Int)^r*u,u+W+6*(r:Int)-4^r*u) := by
  induction r generalizing u W with
  | zero => simp [run]; omega
  | succ r ih =>
    rw [List.replicate_succ,run,step,ih]
    simp only [Int.natCast_succ,Int.pow_succ]
    congr 1 <;> simp only [Int.mul_assoc] <;> omega

private theorem run_append (u v : List Letter) (z : Int×Int) :
    run (u++v) z=run v (run u z) := by
  induction u generalizing z with
  | nil => rfl
  | cons l u ih => simp only [List.cons_append,run,ih]

/-- The denominator of a long initial Far run with an arbitrary
tail is a near-power modulus; the offset may have either sign. -/
theorem far_prefix_equation {r : Nat} {v : List Letter} {u W C P U V L : Int}
    (hw : W=C*P)
    (hrun : run (List.replicate r .far++v) (u,W)=(U,V))
    (ht : 7*U+L=16*P) :
    let a := (coeffs v).q
    let f := (coeffs v).offset
    let Y : Int := 2^(2*r+wordWeight v)
    7*(Y-a)*(u+W)=(16+7*Y*C)*P+42*(r:Int)*a-(L+7*f) := by
  let a := (coeffs v).q
  let f := (coeffs v).offset
  let Y : Int := 2^(2*r+wordWeight v)
  have hy : Y=(2:Int)^wordWeight v*4^r := by
    unfold Y
    rw [Int.pow_add,Int.pow_mul,show (2:Int)^2=4 by decide,Int.mul_comm]
  rw [run_append,far_prefix_run,run_formula] at hrun
  have he := congrArg Prod.fst hrun
  change (coeffs v).p*(4^r*u)-a*(u+W+6*(r:Int)-4^r*u)+f=U at he
  have hsum := coefficient_sum v
  change (coeffs v).p+a=(2:Int)^wordWeight v at hsum
  change 7*(Y-a)*(u+W)=(16+7*Y*C)*P+42*(r:Int)*a-(L+7*f)
  grind

#print axioms high_head_bounds
#print axioms word_mod_invariant
#print axioms far_prefix_run
#print axioms far_prefix_equation
end BB6.Agent2F321LongTail
