import ZeroRCScan
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent14F0ZeroRCRecursive
open BB6Coverage BB6Coverage.Agent31Pump

def ctr : PartialMachine := FAR.fromCodes [7,13,11,24,14,21,3,16,12,11,9,17]
abbrev O : List Bool := [true,true,true]
abbrev Z : List Bool := [false,false,true]
abbrev Q : List Bool := [true,true,false,true,false,true]
abbrev dl : List Bool := [true,false,true]
abbrev fl : List Bool := [false,false,true]
abbrev zz : List Bool := [false,false]
abbrev oo : List Bool := [true,true]
abbrev h : List Bool := [true]
abbrev marker (m : Nat) : List Bool := zz ++ rep O m ++ oo ++ zz

def D (W R : List Bool) : Z0 := ⟨3,dl++W,R⟩
def F (W R : List Bool) : Z0 := ⟨5,fl++W,R⟩
def Reach (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 ctr t a = some b
theorem reach {a b : Z0} {t : Nat} (ht : 0 < t) (e : run0 ctr t a = some b) : Reach a b := ⟨t,ht,e⟩
theorem trans {a b c : Z0} (e : Reach a b) (f : Reach b c) : Reach a c := by
  obtain ⟨t,ht,he⟩ := e
  obtain ⟨u,hu,hf⟩ := f
  exact ⟨t+u,by omega,join0 he hf⟩

-- Literal arbitrary-tail micro-transitions.
theorem dEnter (L R : List Bool) : run0 ctr 2 (D L R) = some ⟨3,h++L,zz++R⟩ := by rfl
theorem dOne (L R : List Bool) : run0 ctr 3 ⟨3,h++h++L,R⟩ = some ⟨3,h++L,h++R⟩ := by rfl
theorem dTriple (L R : List Bool) : run0 ctr 9 ⟨3,h++O++L,R⟩ = some ⟨3,h++L,O++R⟩ := by rfl
theorem dPushEnd (L R : List Bool) : run0 ctr 8 ⟨3,h++Q++L,R⟩ = some (D L (zz++oo++R)) := by rfl
theorem dTurn (L R : List Bool) : run0 ctr 6 ⟨3,h++Z++L,O++R⟩ = some ⟨5,dl++O++L,h++R⟩ := by rfl
theorem fTriple (L R : List Bool) : run0 ctr 3 ⟨5,dl++L,O++R⟩ = some ⟨5,dl++Z++L,R⟩ := by rfl
theorem fEnd (L R : List Bool) : run0 ctr 9 ⟨5,dl++L,h++zz++R⟩ = some (F (O++L) R) := by rfl

theorem fEnterB (L R : List Bool) : run0 ctr 10 (F L (zz++oo++R)) = some (D L (zz++zz++R)) := by rfl
theorem fEnterA (L R : List Bool) : run0 ctr 16 (F L ([false,false,false,false,false]++R)) = some (D L ([false,false,true,true,true]++R)) := by rfl
theorem fEnterBlank (L : List Bool) : run0 ctr 16 (F L []) = some (D L [false,false,true,true,true]) := by rfl
theorem fPopQ (L R : List Bool) : run0 ctr 8 (F L ([false,false,false,false,true,false]++R)) = some (F (Q++L) R) := by rfl

theorem dScan (m : Nat) (L R : List Bool) :
    run0 ctr (9*m) ⟨3,h++rep O m++L,R⟩ = some ⟨3,h++L,rep O m++R⟩ := by
  simpa only [List.nil_append] using sweepL ctr 3 h [] O O 9
    (by intro L R; simpa only [List.nil_append] using dTriple L R) m L R

theorem fScan (m : Nat) (L R : List Bool) :
    run0 ctr (3*m) ⟨5,dl++L,rep O m++R⟩ = some ⟨5,dl++rep Z m++L,R⟩ := by
  simpa only [List.nil_append] using sweepR ctr 5 dl [] O Z 3
    (by intro L R; simpa only [List.nil_append] using fTriple L R) m L R

theorem repLast (P : List Bool) (m : Nat) (L : List Bool) : rep P m ++ (P++L) = rep P (m+1)++L := by
  rw [← List.append_assoc,rep_snoc]; rfl

theorem oneComm (m : Nat) (R : List Bool) : h ++ (rep O m ++ R) = rep O m ++ (h++R) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rep,List.append_assoc]
    change true :: true :: true :: (h ++ (rep O m ++ R)) = _
    rw [ih]
    rfl

theorem twoComm (m : Nat) (R : List Bool) : oo ++ (rep O m ++ R) = rep O m ++ (oo++R) := by
  have e := oneComm m (h++R)
  have g := congrArg (fun x => h++x) (oneComm m R)
  exact g.trans e

theorem dPush (m : Nat) (L R : List Bool) :
    run0 ctr (9*m+10) (D (rep O m++Q++L) R) = some (D L (marker m++R)) := by
  have a := dEnter (rep O m++Q++L) R
  have b := dScan m (Q++L) (zz++R)
  have c := dPushEnd L (rep O m++zz++R)
  simp only [List.append_assoc] at a b c
  have e := join0 (join0 a b) c
  rw [show 2+9*m+8=9*m+10 by omega] at e
  unfold marker
  simp only [List.append_assoc]
  rw [← twoComm m (zz++R)]
  exact e

theorem dCarry (m : Nat) (L R : List Bool) :
    run0 ctr (26+12*m) (D (rep O (m+1)++Z++L) R) =
      some (F (O++rep Z m++O++L) R) := by
  have a := dEnter (rep O (m+1)++Z++L) R
  have b := dScan (m+1) (Z++L) (zz++R)
  have c := dTurn L (rep O m++zz++R)
  have d := fScan m (O++L) (h++zz++R)
  have e := fEnd (rep Z m++O++L) R
  simp only [List.append_assoc,rep] at a b c d e
  rw [oneComm m (zz++R)] at c
  have ab := join0 a b
  have abc := join0 ab c
  have abcd := join0 abc d
  have abcde := join0 abcd e
  rw [show 2+9*(m+1)+6+3*m+9=26+12*m by omega] at abcde
  simpa only [rep,List.append_assoc] using abcde

theorem fPopEnter (L R : List Bool) : run0 ctr 8 ⟨5,false::L,zz++zz++O++R⟩ =
    some ⟨5,dl++[true,true,false,true]++L,h++R⟩ := by rfl

theorem fPopRun (m : Nat) (L R : List Bool) :
    run0 ctr (17+3*m) (F L (zz++zz++rep O (m+1)++zz++R)) =
      some (F (O++rep Z m++Q++L) R) := by
  have a := fPopEnter ([false,true]++L) (rep O m++zz++R)
  have b := fScan m (Q++L) (h++zz++R)
  have c := fEnd (rep Z m++Q++L) R
  simp only [List.append_assoc,rep] at a b c
  rw [oneComm m (zz++R)] at a
  have e := join0 (join0 a b) c
  rw [show 8+3*m+9=17+3*m by omega] at e
  simpa only [F,rep,List.append_assoc,fl,List.cons_append,List.nil_append] using e

#print axioms dPush
#print axioms dCarry
#print axioms fPopRun

/-- Completed inner evaluation, excluding overflow at the final delimiter. -/
inductive Eval : List Bool → List Bool → Prop where
  | carry (m : Nat) (L : List Bool) :
      Eval (rep O (m+1)++Z++L) (O++rep Z m++O++L)
  | quad {a b c d e : List Bool} :
      Eval a b → Eval b c → Eval c d → Eval d e → Eval (Q++a) (Q++e)
  | two (m : Nat) {a b c : List Bool} :
      Eval a b → Eval b c → Eval (rep O (m+1)++Q++a) (O++rep Z m++Q++c)

theorem eval_sound {a b : List Bool} (ev : Eval a b) (R : List Bool) : Reach (D a R) (F b R) := by
  induction ev generalizing R with
  | carry m L => exact reach (by omega) (dCarry m L R)
  | @quad a b c d e ab bc cd de hab hbc hcd hde =>
    have h0 : Reach (D (Q++a) R) (D a ([false,false,true,true,false,false]++R)) :=
      reach (by decide) (dPush 0 a R)
    have h1 := hab ([false,false,true,true,false,false]++R)
    have h2 : Reach (F b ([false,false,true,true,false,false]++R)) (D b ([false,false,false,false,false,false]++R)) :=
      reach (by decide) (fEnterB b ([false,false]++R))
    have h3 := hbc ([false,false,false,false,false,false]++R)
    have h4 : Reach (F c ([false,false,false,false,false,false]++R)) (D c ([false,false,true,true,true,false]++R)) :=
      reach (by decide) (fEnterA c (false::R))
    have h5 := hcd ([false,false,true,true,true,false]++R)
    have h6 : Reach (F d ([false,false,true,true,true,false]++R)) (D d ([false,false,false,false,true,false]++R)) :=
      reach (by decide) (fEnterB d (true::false::R))
    have h7 := hde ([false,false,false,false,true,false]++R)
    have h8 := reach (by decide) (fPopQ e R)
    exact trans (trans (trans (trans (trans (trans (trans (trans h0 h1) h2) h3) h4) h5) h6) h7) h8
  | @two m a b c ab bc hab hbc =>
    have h0 := reach (by omega) (dPush (m+1) a R)
    have h1 := hab (marker (m+1)++R)
    have h2 : Reach (F b (marker (m+1)++R)) (D b (zz++zz++rep O (m+1)++zz++R)) := by
      have e := fEnterB b (rep O (m+1)++zz++R)
      unfold marker
      simp only [List.append_assoc] at e ⊢
      rw [← twoComm (m+1) (zz++R)]
      exact reach (by decide) e
    have h3 := hbc (zz++zz++rep O (m+1)++zz++R)
    have h4 := reach (by omega) (fPopRun m c R)
    exact trans (trans (trans (trans h0 h1) h2) h3) h4

theorem boundary_eval {a b c : List Bool} (ab : Eval a b) (bc : Eval b c) :
    Reach (F a []) (F (Q++c) []) := by
  have h0 := reach (by decide) (fEnterBlank a)
  have h1 := eval_sound ab [false,false,true,true,true]
  have h2 : Reach (F b [false,false,true,true,true]) (D b [false,false,false,false,true]) :=
    reach (by decide) (fEnterB b [true])
  have h3 := eval_sound bc [false,false,false,false,true]
  have e : run0 ctr 8 (F c [false,false,false,false,true]) = some (F (Q++c) []) := by rfl
  exact trans (trans (trans (trans h0 h1) h2) h3) (reach (by decide) e)

#print axioms eval_sound
#print axioms boundary_eval
end BB6.Agent14F0ZeroRCRecursive
