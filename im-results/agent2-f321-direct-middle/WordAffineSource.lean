import WordAffine
import ArbitraryFar

namespace BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent31F321Density

/-- A word indexed by the unchanged source guard relation. -/
inductive Guarded : List Letter → Nat → Nat → Nat → Nat → Prop where
  | nil (a d : Nat) : Guarded [] a d a d
  | high {w a d A D} (hg : d+2≤a)
      (hs : Guarded w (a-d-2) (2*d+3) A D) :
      Guarded (.high::w) a d A D
  | far {w a d A D} (hg : 3*a+3≤d)
      (hs : Guarded w (4*a+6) (d-3*a) A D) :
      Guarded (.far::w) a d A D

theorem source_guarded {a d A D : Nat} (hs : SourceInterior a d A D) :
    ∃ w, Guarded w a d A D := by
  induction hs with
  | nil a d => exact ⟨[],Guarded.nil a d⟩
  | cons hm hq ht ih =>
    obtain ⟨w,hw⟩ := ih
    cases hm with
    | high hg => exact ⟨.high::w,Guarded.high (by omega) hw⟩
    | far h1 h2 => exact ⟨.far::w,Guarded.far (by omega) hw⟩
    | equal => omega
    | middleEven => omega
    | middleOdd => omega

theorem guarded_eval {w a d A D} (hs : Guarded w a d A D) :
    run w ((a:Int)+2,(d:Int)+3)=((A:Int)+2,(D:Int)+3) := by
  induction hs with
  | nil => rfl
  | @high w a d A D hg hs ih =>
    rw [run]
    have he : step .high ((a:Int)+2,(d:Int)+3)=
        (((a-d-2:Nat):Int)+2,((2*d+3:Nat):Int)+3) := by
      simp only [step]
      congr 1 <;> omega
    rw [he]
    exact ih
  | @far w a d A D hg hs ih =>
    rw [run]
    have he : step .far ((a:Int)+2,(d:Int)+3)=
        (((4*a+6:Nat):Int)+2,((d-3*a:Nat):Int)+3) := by
      simp only [step]
      congr 1 <;> omega
    rw [he]
    exact ih

theorem guarded_source {w a d A D} (hs : Guarded w a d A D) :
    SourceInterior a d A D := by
  induction hs with
  | nil a d => exact SourceInterior.nil a d
  | @high w a d A D hg hs ih =>
    exact SourceInterior.cons (CounterMove.high a d hg) (by omega) ih
  | @far w a d A D hg hs ih =>
    exact SourceInterior.cons (CounterMove.far a d (by omega) (by omega)) (by omega) ih

/-- Exact anchor equation for an arbitrary guarded interior word
after a leading High block at scale C*P. -/
theorem source_word_equation {w : List Letter} {k r c h a d A D C : Nat}
    (h0 : HighBlock h r c a d) (hs : Guarded w a d A D)
    (hw : d+3=C*2^(24*k+21))
    (ht : 7*A+42*k+58=16*2^(24*k+21)) :
    let p := (coeffs w).p
    let q := (coeffs w).q
    let f := (coeffs w).offset
    let P : Int := (2^(24*k+21):Nat)
    7*p*((r:Int)+2)+(42*(k:Int)+44+7*p*((c:Int)+3+(h:Int))+7*f)
      =(16+7*(p+q)*(C:Int))*P := by
  dsimp only
  let P : Int := (2^(24*k+21):Nat)
  have ⟨hrank,_⟩ := highBalance h0
  have hw' : (d:Int)+3=(C:Int)*P := by
    have hh := congrArg (fun x : Nat => (x:Int)) hw
    simpa [P] using hh
  have ht' : 7*((A:Int)+2)+(42*(k:Int)+44)=16*P := by
    have hh := congrArg (fun x : Nat => (x:Int)) ht
    simp only [Int.natCast_add,Int.natCast_mul] at hh
    change 7*(A:Int)+42*(k:Int)+58=16*P at hh
    omega
  have he : (a:Int)+2=(r:Int)+2+((c:Int)+3+(h:Int))-((d:Int)+3) := by omega
  have hRun := guarded_eval hs
  rw [he] at hRun
  exact target_equation hw' hRun ht'

/-- Guarded-word uniqueness is not restricted to the two-run epoch.
Every fixed word and leading label gives at most one start counter. -/
theorem source_word_unique {w : List Letter} {k r s c h a d A D b e B E C : Nat}
    (h0 : HighBlock h r c a d) (h1 : HighBlock h s c b e)
    (hs : Guarded w a d A D) (hs' : Guarded w b e B E)
    (hw : d+3=C*2^(24*k+21)) (hw' : e+3=C*2^(24*k+21))
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (ht' : 7*B+42*k+58=16*2^(24*k+21)) :
    r=s := by
  have hA := source_word_equation h0 hs hw ht
  have hB := source_word_equation h1 hs' hw' ht'
  dsimp only at hA hB
  have hp := (coeff_pos w).1
  have he : 7*(coeffs w).p*((r:Int)+2)=7*(coeffs w).p*((s:Int)+2) := by omega
  have hn : 7*(coeffs w).p≠0 := by omega
  have hh := Int.eq_of_mul_eq_mul_left hn he
  omega

#print axioms source_guarded
#print axioms guarded_eval
#print axioms guarded_source
#print axioms source_word_equation
#print axioms source_word_unique
end BB6.Agent2F321WordAffine
