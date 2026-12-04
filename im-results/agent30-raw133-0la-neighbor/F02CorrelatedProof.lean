import F02CorrelatedData

namespace BB6.Agent10F02Correlated
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.CorrelatedMacro BB6.CorrelatedSection BB6.CorrelatedPeriodic
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The exceptional 11(01)^m suffix transfers its pairs to the left,
    runs two blank-end bridges, and transfers m+1 pairs back. -/
theorem take_pair (L R : List Bool) :
    run0 parent 6 ⟨0,false::L,[true,true]++Q++R⟩ =
      some ⟨0,false::(Q++L),[true,true]++R⟩ := by rfl

theorem put_pair (L R : List Bool) :
    run0 parent 6 ⟨0,true::(Q++L),[true,true]++R⟩ =
      some ⟨0,true::L,[true,true]++Q++R⟩ := by rfl

theorem take_pairs (m : Nat) (L R : List Bool) :
    run0 parent (6*m) ⟨0,false::L,[true,true]++rep Q m++R⟩ =
      some ⟨0,false::(rep Q m++L),[true,true]++R⟩ := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    have h1 := take_pair L (rep Q m++R)
    have h2 := ih (Q++L)
    have h := join0 h1 h2
    rw [Nat.mul_succ, Nat.add_comm (6*m) 6]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q m) Q L,rep_snoc Q m] using h

theorem put_pairs (m : Nat) (L R : List Bool) :
    run0 parent (6*m) ⟨0,true::(rep Q m++L),[true,true]++R⟩ =
      some ⟨0,true::L,[true,true]++rep Q m++R⟩ := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
    have h1 := put_pair (rep Q m++L) R
    have h2 := ih (Q++R)
    have h := join0 h1 h2
    rw [Nat.mul_succ, Nat.add_comm (6*m) 6]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q m) Q R,rep_snoc Q m] using h

theorem bridge_one (L : List Bool) :
    run0 parent 7 ⟨0,false::L,[true,true]⟩ =
      some ⟨0,true::false::false::true::L,Q⟩ := by rfl

theorem bridge_two (L : List Bool) :
    run0 parent 7 ⟨0,true::false::false::true::L,Q⟩ =
      some ⟨0,true::(Q++L),[true,true,false]⟩ := by rfl

theorem bounce_run (L : List Bool) (m : Nat) :
    ∃ k z, 0<k ∧ run0 parent k (cfg (false::L) [true,true] m) = some z ∧
      ZEq z (cfg (true::L) [true,true] (m+1)) := by
  have h1 := take_pairs m L []
  simp only [List.append_nil] at h1
  have h2 := bridge_one (rep Q m++L)
  have h3 := bridge_two (rep Q m++L)
  have h := join0 (join0 h1 h2) h3
  have hh : run0 parent (6*m+7+7) (cfg (false::L) [true,true] m) =
      some ⟨0,true::(rep Q (m+1)++L),[true,true,false]⟩ := by
    simpa only [cfg,rep,List.append_assoc] using h
  have h4 := put_pairs (m+1) L []
  simp only [List.append_nil] at h4
  have hp : ZEq ⟨0,true::(rep Q (m+1)++L),[true,true]⟩
      ⟨0,true::(rep Q (m+1)++L),[true,true,false]⟩ :=
    ⟨rfl,stack_refl _,stack_pad [true,true] 1⟩
  obtain ⟨z,hz,he⟩ := run_congr parent _ hp h4
  exact ⟨_,z,by omega,join0 hh hz,z_symm he⟩

def entryR : List Bool := [true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true]
theorem entry_run : run0 parent 739 ⟨0,[],[]⟩ =
    some ⟨0,[],entryR++rep Q 7++[false]⟩ := by decide +kernel

theorem entry_eq : ZEq ⟨0,[],entryR++rep Q 7++[false]⟩ (cfg [false] entryR 7) :=
  ⟨rfl,stack_blank 1,stack_symm (stack_pad _ 1)⟩

theorem bounce_step (z : Z0) (l r : List Bool) (m : Nat) (hl : l ≠ [])
    (he : ZEq z (cfg l r m)) (ha : accepts dfa (encode l r) = true)
    (hb : bounceB l r = true) :
    ∃ k z', 0 < k ∧ run0 parent k z = some z' ∧ Section dfa z' := by
  cases l with
  | nil => contradiction
  | cons b L =>
    cases b with
    | true => simp [bounceB] at hb
    | false =>
      have hr : r = [true,true] := by simpa [bounceB] using hb
      subst r
      have hin : accepts dfa (bits L.reverse ++ bounceRule.src) = true := by
        simpa [encode,mark,bits,bit,bounceRule] using ha
      obtain ⟨_,_,hout⟩ := exact_rewrite dfa certificate _ rules_checked bounceRule
        (by simp [rules]) rfl L.reverse hin
      obtain ⟨k,w,hk,hw,hew⟩ := bounce_run L m
      obtain ⟨z',hz',hez'⟩ := run_congr parent k (z_symm he) hw
      refine ⟨k,z',hk,hz',true::L,[true,true],m+1,by simp,z_trans (z_symm hez') hew,?_,Or.inr (by omega)⟩
      simpa [encode,mark,bits,bit,bounceRule] using hout

theorem section_progress (z : Z0) (hz : Section dfa z) :
    ∃ k z', 0 < k ∧ run0 parent k z = some z' ∧ Section dfa z' := by
  obtain ⟨l,r,m,hl,he,ha,hm⟩ := hz
  cases hb : bounceB l r with
  | true => exact bounce_step z l r m hl he ha hb
  | false =>
    have hpos : 0 < m := hm.resolve_left (by simp [hb])
    exact regular_step dfa certificate parent tree tree_checked shapes_checked rules_checked zero_checked z l r m hl he ha hb hpos

theorem entry_section :
    Section dfa ⟨0,[],entryR++rep Q 7++[false]⟩ :=
  ⟨[false],entryR,7,by simp,entry_eq,by decide +kernel,Or.inr (by omega)⟩

/-- An invariant with strictly positive return times gives arbitrarily long
    defined computations; use the existing zipper soundness to transport
    them to every full completion of the partial machine. -/
theorem never_of_section (p : PartialMachine) (Inv : Z0 → Prop) (entry : Nat) (z0 : Z0)
    (hentry : run0 p entry ⟨0,[],[]⟩ = some z0)
    (hI : Inv z0)
    (hstep : ∀ z, Inv z → ∃ k z', 0 < k ∧ run0 p k z = some z' ∧ Inv z')
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ n : Nat, ∃ t z, n ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some z ∧ Inv z := by
    intro n
    induction n with
    | zero => exact ⟨entry,z0,by omega,hentry,hI⟩
    | succ n ih =>
      obtain ⟨t,z,ht,hr,hz⟩ := ih
      obtain ⟨k,z',hk,hs,hI'⟩ := hstep z hz
      exact ⟨t+k,z',by omega,join0 hr hs,hI'⟩
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := arbitrary n
  have hz : (zrun p t start).map project = some z := (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some z' =>
    have H := zrun_sound p m hm t start z' h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,BB6Coverage.run_append] at H
    cases he : BB6Coverage.run m n blank with
    | none =>
      change (BB6Coverage.run m n blank).bind (BB6Coverage.run m (t-n)) = some (embed z') at H
      rw [he] at H
      contradiction
    | some c => rfl

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  never_of_section parent (Section dfa) 739 _ entry_run entry_section section_progress m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms bounce_run
#print axioms section_progress
#print axioms never
#print axioms cover
end BB6.Agent10F02Correlated
