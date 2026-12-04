import Raw30OneREZeroLDR1Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLDR1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.AutoN BB6Coverage.Agent50Zipper
theorem repAdd (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,rep,ih]
    simp only [rep,List.append_assoc]
theorem repMul (P : List Bool) (a b : Nat) : rep (rep P a) b = rep P (a*b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [rep,ih,Nat.mul_succ,Nat.add_comm (a*b) a,repAdd]
def S (a b : Nat) : Z0 := ⟨1,[], w "11111111" ++ rep (w "1111") a ++ w "0" ++ rep (w "0") b ++ w "1111110"⟩
def U (b : Nat) : Z0 := ⟨1,[], w "1111110000" ++ rep (w "00") b ++ w "1111110"⟩
def V (a b : Nat) : Z0 := ⟨1,[], w "111111000111" ++ rep (w "11111111") a ++ w "0" ++ rep (w "00") b ++ w "1111110"⟩
def W (a b : Nat) : Z0 := ⟨1,[], w "11111100011111111" ++ rep (w "11111111") a ++ w "0" ++ rep (w "00") b ++ w "1111110"⟩

theorem sGrow_start (a b : Nat) : sGrow.start.eval (exps a b) = S a (b+2) := by
  simp [sGrow.start,PZ.eval,Word.eval,exps,S,rep,List.append_assoc,w]
theorem sGrow_finish (a b : Nat) : sGrow.finish.eval (exps a b) = S (a+1) b := by
  simp [sGrow.finish,PZ.eval,Word.eval,exps,S,rep,List.append_assoc,w]
theorem sOdd_start (a : Nat) : sOdd.start.eval (exps a 0) = S a 0 := by
  simp [sOdd.start,PZ.eval,Word.eval,exps,S,rep,List.append_assoc,w]
theorem sOdd_finish (a : Nat) : sOdd.finish.eval (exps a 0) = U (1+2*a) := by
  simp only [sOdd.finish,PZ.eval,Word.eval,exps,ite_true,U]
  rw [show w "0000" = rep (w "00") 2 by rfl,repMul,repAdd]
  simp only [rep,List.append_assoc]
  rfl
theorem sEven_start (a : Nat) : sEven.start.eval (exps a 0) = S a 1 := by
  simp [sEven.start,PZ.eval,Word.eval,exps,S,rep,List.append_assoc,w]
theorem sEven_finish (a : Nat) : sEven.finish.eval (exps a 0) = U (4+2*a) := by
  simp only [sEven.finish,PZ.eval,Word.eval,exps,ite_true,U]
  rw [show w "0000" = rep (w "00") 2 by rfl,repMul,repAdd]
  simp only [rep,List.append_assoc]
  rfl
theorem uGrow_start (b : Nat) : uGrow.start.eval (exps 0 b) = U b := by rfl
theorem uGrow_finish (b : Nat) : uGrow.finish.eval (exps 0 b) = V 0 b := by rfl
theorem vGrow_start (a b : Nat) : vGrow.start.eval (exps a b) = V a (b+1) := by
  simp [vGrow.start,PZ.eval,Word.eval,exps,V,rep,List.append_assoc,w]
theorem vGrow_finish (a b : Nat) : vGrow.finish.eval (exps a b) = W a b := by
  simp [vGrow.finish,PZ.eval,Word.eval,exps,W,List.append_assoc,w]
theorem vReset_start (a : Nat) : vReset.start.eval (exps a 0) = V a 0 := by
  simp [vReset.start,PZ.eval,Word.eval,exps,V,rep,List.append_assoc,w]
theorem vReset_finish (a : Nat) : vReset.finish.eval (exps a 0) = S 1 (2+8*a) := by
  simp only [vReset.finish,PZ.eval,Word.eval,exps,ite_true,S]
  rw [show w "00000000" = rep (w "0") 8 by rfl,repMul,repAdd]
  simp only [rep,List.append_assoc]
  rfl
theorem wGrow_start (a b : Nat) : wGrow.start.eval (exps a b) = W a b := by
  simp [wGrow.start,PZ.eval,Word.eval,exps,W,List.append_assoc,w]
theorem wGrow_finish (a b : Nat) : wGrow.finish.eval (exps a b) = V (a+1) b := by
  simp [wGrow.finish,PZ.eval,Word.eval,exps,V,rep,List.append_assoc,w]

theorem Sg (a b : Nat) : run0 table (12*a+34) (S a (b+2)) = some (S (a+1) b) := by
  have H := sGrow.advance (exps a b)
  rw [sGrow_start,sGrow_finish] at H
  simpa [exps] using H
theorem So (a : Nat) : run0 table (12*a+45) (S a 0) = some (U (1+2*a)) := by
  have H := sOdd.advance (exps a 0)
  rw [sOdd_start,sOdd_finish] at H
  simpa [exps] using H
theorem Se (a : Nat) : run0 table (12*a+77) (S a 1) = some (U (4+2*a)) := by
  have H := sEven.advance (exps a 0)
  rw [sEven_start,sEven_finish] at H
  simpa [exps] using H
theorem Ug (b : Nat) : run0 table 43 (U b) = some (V 0 b) := by
  have H := uGrow.advance (exps 0 b)
  rw [uGrow_start,uGrow_finish] at H
  simpa [exps] using H
theorem Vg (a b : Nat) : run0 table (24*a+59) (V a (b+1)) = some (W a b) := by
  have H := vGrow.advance (exps a b)
  rw [vGrow_start,vGrow_finish] at H
  simpa [exps] using H
theorem Vr (a : Nat) : run0 table (24*a+54) (V a 0) = some (S 1 (2+8*a)) := by
  have H := vReset.advance (exps a 0)
  rw [vReset_start,vReset_finish] at H
  simpa [exps] using H
theorem Wg (a b : Nat) : run0 table (24*a+67) (W a b) = some (V (a+1) b) := by
  have H := wGrow.advance (exps a b)
  rw [wGrow_start,wGrow_finish] at H
  simpa [exps] using H

inductive Shape : Z0 → Prop
  | s (a b : Nat) : Shape (S a b)
  | u (b : Nat) : Shape (U b)
  | v (a b : Nat) : Shape (V a b)
  | w (a b : Nat) : Shape (W a b)

theorem next {z : Z0} (hz : Shape z) :
    ∃ t z', 0<t ∧ run0 table t z = some z' ∧ Shape z' := by
  cases hz with
  | s a b =>
    cases b with
    | zero => exact ⟨_,_,by omega,So a,Shape.u _⟩
    | succ b =>
      cases b with
      | zero => exact ⟨_,_,by omega,Se a,Shape.u _⟩
      | succ b => exact ⟨_,_,by omega,Sg a b,Shape.s _ _⟩
  | u b => exact ⟨_,_,by decide,Ug b,Shape.v _ _⟩
  | v a b =>
    cases b with
    | zero => exact ⟨_,_,by omega,Vr a,Shape.s _ _⟩
    | succ b => exact ⟨_,_,by omega,Vg a b,Shape.w _ _⟩
  | w a b => exact ⟨_,_,by omega,Wg a b,Shape.v _ _⟩

theorem seed0 : run0 table 40 ⟨0,w "",w ""⟩ = some ⟨4,w "1111111",w "10"⟩ := rfl
theorem seed40 : run0 table 40 ⟨4,w "1111111",w "10"⟩ = some ⟨2,w "11",w "111110001111110"⟩ := rfl
theorem seed80 : run0 table 40 ⟨2,w "11",w "111110001111110"⟩ = some ⟨1,w "11111110111111",w "11111110"⟩ := rfl
theorem seed120 : run0 table 29 ⟨1,w "11111110111111",w "11111110"⟩ = some ⟨1,w "",w "11111111111100001111110"⟩ := rfl
theorem seed : run0 table 149 ⟨0,[],[]⟩ = some (S 1 3) := by
  exact (join0 (join0 (join0 seed0 seed40) seed80) seed120)
theorem prefixes (n : Nat) :
    ∃ t z, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Shape z := by
  induction n with
  | zero => exact ⟨149,_,by omega,seed,Shape.s 1 3⟩
  | succ n ih =>
    obtain ⟨t,z,ht,hr,hg⟩ := ih
    obtain ⟨s,z',hs,hr',hg'⟩ := next hg
    exact ⟨t+s,z',by omega,join0 hr hr',hg'⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro a
  obtain ⟨t,z,ha,hr,_⟩ := prefixes a
  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map project = some z :=
    (run_project table t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun table t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent32Raw30OneREZeroLDR1
