import WordShortGuard
import WordAffineSource
namespace BB6.Agent2F321WordAffine

theorem legal_guarded {w : List Letter} {a d A D : Nat}
    (hl : interiorLegal w ((a:Int)+2,(d:Int)+3))
    (hr : run w ((a:Int)+2,(d:Int)+3)=((A:Int)+2,(D:Int)+3)) :
    Guarded w a d A D := by
  induction w generalizing a d with
  | nil =>
    simp only [run,Prod.mk.injEq] at hr
    have ha : a=A := by omega
    have hd : d=D := by omega
    subst A
    subst D
    exact .nil a d
  | cons l w ih =>
    cases l with
    | high =>
      simp only [interiorLegal,Prod.fst,Prod.snd] at hl
      have hg : d+2≤a := by omega
      have he : step .high ((a:Int)+2,(d:Int)+3)=
          (((a-d-2:Nat):Int)+2,((2*d+3:Nat):Int)+3) := by
        simp only [step]
        congr 1 <;> omega
      apply Guarded.high hg
      apply ih
      · simpa only [he] using hl.2.2
      · simpa only [run,he] using hr
    | far =>
      simp only [interiorLegal,Prod.fst,Prod.snd] at hl
      have hg : 3*a+3≤d := by omega
      have he : step .far ((a:Int)+2,(d:Int)+3)=
          (((4*a+6:Nat):Int)+2,((d-3*a:Nat):Int)+3) := by
        simp only [step]
        congr 1 <;> omega
      apply Guarded.far hg
      apply ih
      · simpa only [he] using hl.2.2
      · simpa only [run,he] using hr

theorem short_guarded {w : List Letter} {a d A D m : Nat}
    (hw : wordWeight w+2≤m)
    (hx : 2*2^m≤A+2) (hy : 2*2^m≤D+3)
    (hr : run w ((a:Int)+2,(d:Int)+3)=((A:Int)+2,(D:Int)+3)) :
    Guarded w a d A D := by
  apply legal_guarded _ hr
  apply (short_power_guard w _ m hw _ _).2.2
  · rw [hr]
    change (2:Int)*2^m≤(A:Int)+2
    exact_mod_cast hx
  · rw [hr]
    change (2:Int)*2^m≤(D:Int)+3
    exact_mod_cast hy

#print axioms legal_guarded
#print axioms short_guarded
end BB6.Agent2F321WordAffine
