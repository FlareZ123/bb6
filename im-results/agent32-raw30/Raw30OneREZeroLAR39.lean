import Raw30OneREZeroLECounter
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneREZeroLAR39
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent32Raw30OneREZeroLE (PE ZE pe_refl pe_cons pe_append pe_zeros pe_symm pe_trans ze_refl ze_trans run_equiv reps_add)

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some ⟨true,true,2⟩)
  | _,_ => none
abbrev P : List Bool := [true,true,false]
abbrev Q : List Bool := [true,false,true]
abbrev O : List Bool := [false,false,false,false]
def S (n : Nat) (W : List Bool) : Z0 :=
  ⟨5,false::false::W,false::(rep [true] (2*n) ++ O)⟩

theorem pairK (X Y : List Bool) :
    run0 table 6 ⟨5,false::false::true::true::X,false::Y⟩ =
      some ⟨5,false::false::X,false::true::true::Y⟩ := rfl
theorem specialK (X Y : List Bool) :
    run0 table 16 ⟨5,false::false::true::false::true::true::false::X,false::Y⟩ =
      some ⟨5,false::false::true::true::true::X,false::true::true::Y⟩ := rfl
theorem enter (X Y : List Bool) :
    run0 table 6 ⟨5,false::false::false::X,false::Y⟩ =
      some ⟨2,true::true::true::X,true::Y⟩ := rfl
theorem sweepK (L R : List Bool) :
    run0 table 3 ⟨2,true::L,true::true::true::R⟩ =
      some ⟨2,true::true::false::true::L,R⟩ := rfl
theorem finish0 (L Y : List Bool) :
    run0 table 2 ⟨2,true::L,true::false::false::false::false::Y⟩ =
      some ⟨5,false::false::true::L,false::false::false::Y⟩ := rfl
theorem finish1 (L Y : List Bool) :
    run0 table 7 ⟨2,true::L,true::true::true::false::false::false::false::Y⟩ =
      some ⟨5,false::false::false::true::L,false::false::false::false::Y⟩ := rfl
theorem finish2 (L Y : List Bool) :
    run0 table 13 ⟨2,true::L,true::true::true::true::true::false::false::false::false::Y⟩ =
      some ⟨5,false::false::true::false::true::true::false::true::L,false::false::Y⟩ := rfl
theorem terminalK (X Y : List Bool) :
    run0 table 11 ⟨5,false::false::true::false::false::X,false::Y⟩ =
      some ⟨2,true::true::true::true::X,true::true::Y⟩ := rfl

theorem sweep (k : Nat) (L R : List Bool) :
    run0 table (3*k) ⟨2,true::L,rep [true] (3*k) ++ R⟩ =
      some ⟨2,true::(rep Q k ++ L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have H := join0 (sweepK L (rep [true] (3*k) ++ R)) (ih (Q ++ L))
    rw [← List.append_assoc,rep_snoc] at H
    simpa [rep,show 3*(k+1)=3+3*k by omega,reps_add,List.append_assoc] using H

theorem rotate (k : Nat) (L : List Bool) :
    true::(rep Q k ++ L) = rep P k ++ true::L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,List.append_assoc]
    change true::true::false::(true::(rep Q k ++ L)) = true::true::false::(rep P k ++ true::L)
    rw [ih]

theorem pairStep (n : Nat) (X : List Bool) :
    run0 table 6 (S n (true::true::X)) = some (S (n+1) X) := by
  unfold S
  rw [show 2*(n+1)=2+2*n by omega,reps_add]
  exact pairK X _
theorem specialStep (n : Nat) (X : List Bool) :
    run0 table 16 (S n (true::false::true::true::false::X)) =
      some (S (n+1) (true::true::true::X)) := by
  unfold S
  rw [show 2*(n+1)=2+2*n by omega,reps_add]
  exact specialK X _

theorem zeroSweep (j a : Nat) (X : List Bool) :
    run0 table (6+6*j) (S (3*j+a) (false::X)) =
      some ⟨2,true::(rep Q (2*j) ++ true::true::X),
        rep [true] (2*a+1) ++ O⟩ := by
  have e : true::(rep [true] (2*(3*j+a)) ++ O) =
      rep [true] (3*(2*j)) ++ (rep [true] (2*a+1) ++ O) := by
    calc
      _ = rep [true] 1 ++ (rep [true] (2*(3*j+a)) ++ O) := rfl
      _ = rep [true] (1+2*(3*j+a)) ++ O := by rw [reps_add,List.append_assoc]
      _ = _ := by rw [show 1+2*(3*j+a)=3*(2*j)+(2*a+1) by omega,reps_add,List.append_assoc]
  -- join only after aligning the intermediate right word
  have H1 := enter X (rep [true] (2*(3*j+a)) ++ O)
  rw [e] at H1
  simpa [S,show 6+6*j=6+3*(2*j) by omega] using join0 H1
    (sweep (2*j) (true::true::X) (rep [true] (2*a+1) ++ O))

theorem zero0 (j : Nat) (X : List Bool) :
    run0 table (8+6*j) (S (3*j) (false::X)) =
      some ⟨5,false::false::(rep P (2*j) ++ true::true::true::X),[false,false,false]⟩ := by
  have H := zeroSweep j 0 X
  rw [show 3*j+0=3*j by omega] at H
  have H' := join0 H (finish0 (rep Q (2*j) ++ true::true::X) [])
  rw [show 8+6*j=6+6*j+2 by omega]
  simpa only [rotate] using H'
theorem zero1 (j : Nat) (X : List Bool) :
    run0 table (13+6*j) (S (3*j+1) (false::X)) =
      some ⟨5,false::false::false::(rep P (2*j) ++ true::true::true::X),O⟩ := by
  have H := join0 (zeroSweep j 1 X) (finish1 (rep Q (2*j) ++ true::true::X) [])
  rw [show 13+6*j=6+6*j+7 by omega]
  simpa only [rotate] using H
theorem zero2 (j : Nat) (X : List Bool) :
    run0 table (19+6*j) (S (3*j+2) (false::X)) =
      some ⟨5,false::false::true::false::(rep P (2*j+1) ++ true::true::true::X),[false,false]⟩ := by
  have H := join0 (zeroSweep j 2 X) (finish2 (rep Q (2*j) ++ true::true::X) [])
  rw [show 19+6*j=6+6*j+13 by omega]
  simpa only [rep, List.append_assoc,rotate,P,List.cons_append,List.nil_append] using H

theorem terminal (j : Nat) :
    run0 table (16+6*j) (S (3*j+1) [true,false,false]) =
      some ⟨5,false::false::(rep P (2*j+1) ++ [true,true,true,true]),[false,false,false]⟩ := by
  have H1 := terminalK [] (rep [true] (2*(3*j+1)) ++ O)
  have e : true::true::(rep [true] (2*(3*j+1)) ++ O) =
      rep [true] (3*(2*j+1)) ++ (true::O) := by
    calc
      _ = rep [true] 2 ++ (rep [true] (2*(3*j+1)) ++ O) := rfl
      _ = rep [true] (2+2*(3*j+1)) ++ O := by rw [reps_add,List.append_assoc]
      _ = _ := by rw [show 2+2*(3*j+1)=3*(2*j+1)+1 by omega,reps_add,List.append_assoc]; rfl
  rw [e] at H1
  have H2 := sweep (2*j+1) [true,true,true] (true::O)
  have H3 := finish0 (rep Q (2*j+1) ++ [true,true,true]) []
  rw [show 16+6*j=11+3*(2*j+1)+2 by omega]
  simpa only [S,rotate] using join0 (join0 H1 H2) H3

def phase (n : Nat) : Fin 3 := ⟨n%3,by omega⟩
theorem phaseSucc (n : Nat) : phase (n+1) = phase n + 1 := by
  apply Fin.ext
  simp [phase,Fin.val_add] <;> omega
theorem add12 (r : Fin 3) : (r+1)+2=r := by
  apply Fin.ext
  simp [Fin.val_add] <;> omega
theorem phaseN (n : Nat) (r : Fin 3) (h : phase n = r) :
    n = 3*(n/3)+r.val := by
  have e := congrArg Fin.val h
  simp [phase] at e
  omega

inductive Safe : Fin 3 → List Bool → Prop
  | nil (r : Fin 3) : Safe r []
  | terminal : Safe 1 [true]
  | pair (r : Fin 3) (X : List Bool) : Safe (r+1) X → Safe r (true::true::X)
  | zero0 (X : List Bool) : Safe 1 (true::X) → Safe 0 (false::X)
  | zero1 (X : List Bool) : Safe 0 X → Safe 1 (false::X)
  | zero2 (X : List Bool) : Safe 1 X → Safe 2 (false::X)
  | special (r : Fin 3) (X : List Bool) : Safe (r+2) (true::X) → Safe r (true::false::true::true::false::X)

theorem prependP (k : Nat) (W : List Bool) (hw : Safe 0 W) : Safe 0 (rep P k ++ W) := by
  induction k with
  | zero => exact hw
  | succ k ih => exact Safe.pair 0 _ (Safe.zero1 _ ih)
theorem prependPP (r : Fin 3) (k : Nat) (W : List Bool) (hw : Safe r (true::W)) :
    Safe r (true::(rep P (2*k) ++ W)) := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    have H := Safe.pair r _ (Safe.special (r+1) _ (by rw [add12]; exact ih))
    rw [show 2*(k+1)=2+2*k by omega,reps_add]
    exact H

theorem resetShape0 (j : Nat) (X : List Bool) (h : Safe 1 (true::X)) :
    Safe 0 (rep P (2*j) ++ true::true::true::X) :=
  prependP _ _ (Safe.pair 0 _ h)
theorem resetShape1 (j : Nat) (X : List Bool) (h : Safe 0 X) :
    Safe 0 (false::(rep P (2*j) ++ true::true::true::X)) :=
  Safe.zero0 _ (prependPP 1 j _ (Safe.pair 1 _ (Safe.pair 2 _ h)))
theorem resetShape2 (j : Nat) (X : List Bool) (h : Safe 1 X) :
    Safe 0 (true::false::(rep P (2*j+1) ++ true::true::true::X)) := by
  rw [show 2*j+1=1+2*j by omega,reps_add]
  exact Safe.special 0 _ (prependPP 2 j _ (Safe.pair 2 _ (Safe.pair 0 _ h)))
theorem terminalShape (j : Nat) : Safe 0 (rep P (2*j+1) ++ [true,true,true,true]) :=
  prependP _ _ (Safe.pair 0 _ (Safe.pair 1 _ (Safe.nil 2)))

def Good (z : Z0) : Prop := ∃ n W, Safe (phase n) W ∧ ZE (S n W) z
theorem zeroRel (W : List Bool) (k : Nat) :
    ZE (S 0 W) ⟨5,false::false::W,rep [false] k⟩ := by
  exact ⟨rfl,pe_refl _,pe_trans (pe_zeros 5) (pe_symm (pe_zeros k))⟩
theorem padL (n : Nat) (W : List Bool) (k : Nat) :
    ZE (S n (W ++ rep [false] k)) (S n W) := by
  refine ⟨rfl,?_,pe_refl _⟩
  apply pe_cons
  apply pe_cons
  simpa using pe_append W (pe_zeros k)

theorem goodZero0 (j : Nat) (X : List Bool) (h : Safe 1 (true::X)) :
    ∃ t z', 0<t ∧ run0 table t (S (3*j) (false::X)) = some z' ∧ Good z' := by
  refine ⟨_,_,by omega,zero0 j X,0,_,?_,zeroRel _ 3⟩
  exact resetShape0 j X h
theorem goodZero1 (j : Nat) (X : List Bool) (h : Safe 0 X) :
    ∃ t z', 0<t ∧ run0 table t (S (3*j+1) (false::X)) = some z' ∧ Good z' := by
  refine ⟨_,_,by omega,zero1 j X,0,_,?_,zeroRel _ 4⟩
  exact resetShape1 j X h
theorem goodZero2 (j : Nat) (X : List Bool) (h : Safe 1 X) :
    ∃ t z', 0<t ∧ run0 table t (S (3*j+2) (false::X)) = some z' ∧ Good z' := by
  refine ⟨_,_,by omega,zero2 j X,0,_,?_,zeroRel _ 2⟩
  exact resetShape2 j X h
theorem transport {u z : Z0} (he : ZE u z)
    (h : ∃ t z', 0<t ∧ run0 table t u = some z' ∧ Good z') :
    ∃ t z', 0<t ∧ run0 table t z = some z' ∧ Good z' := by
  obtain ⟨t,w,ht,hr,n,W,hs,hz⟩ := h
  obtain ⟨z',hz',he'⟩ := run_equiv table t he hr
  exact ⟨t,z',ht,hz',n,W,hs,ze_trans hz he'⟩

theorem advance (r : Fin 3) (W : List Bool) (hs : Safe r W) (n : Nat) (hn : phase n = r) :
    ∃ t z', 0<t ∧ run0 table t (S n W) = some z' ∧ Good z' := by
  cases hs with
  | nil r =>
    have h := phaseN n r hn
    have hr : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases hr with hr|hr|hr
    · rw [hr] at h
      have e : n=3*(n/3) := by simpa using h
      rw [e]
      exact transport (padL _ [] 1) (goodZero0 _ [] Safe.terminal)
    · rw [hr] at h
      have e : n=3*(n/3)+1 := by simpa using h
      rw [e]
      exact transport (padL _ [] 1) (goodZero1 _ [] (Safe.nil 0))
    · rw [hr] at h
      have e : n=3*(n/3)+2 := by simpa using h
      rw [e]
      exact transport (padL _ [] 1) (goodZero2 _ [] (Safe.nil 1))
  | terminal =>
    have e : n=3*(n/3)+1 := by simpa using phaseN n 1 hn
    rw [e]
    apply transport (padL _ [true] 2)
    refine ⟨_,_,by omega,terminal _,0,_,terminalShape _,zeroRel _ 3⟩
  | pair r X hh =>
    refine ⟨6,_,by decide,pairStep n X,n+1,X,?_,ze_refl _⟩
    rw [phaseSucc,hn]
    exact hh
  | zero0 X hh =>
    have e : n=3*(n/3) := by simpa using phaseN n 0 hn
    rw [e]
    exact goodZero0 _ X hh
  | zero1 X hh =>
    have e : n=3*(n/3)+1 := by simpa using phaseN n 1 hn
    rw [e]
    exact goodZero1 _ X hh
  | zero2 X hh =>
    have e : n=3*(n/3)+2 := by simpa using phaseN n 2 hn
    rw [e]
    exact goodZero2 _ X hh
  | special r X hh =>
    refine ⟨16,_,by decide,specialStep n X,n+1,_,?_,ze_refl _⟩
    rw [phaseSucc,hn]
    have e : (r+1)+1=r+2 := by
      apply Fin.ext
      simp [Fin.val_add] <;> omega
    exact Safe.pair (r+1) _ (by rw [e]; exact hh)

theorem next {z : Z0} (hg : Good z) :
    ∃ t z', 0<t ∧ run0 table t z = some z' ∧ Good z' := by
  obtain ⟨n,W,hs,he⟩ := hg
  exact transport he (advance _ _ hs n rfl)
theorem seed : run0 table 9 ⟨0,[],[]⟩ = some ⟨5,[false,false,true,true],[false]⟩ := rfl
theorem prefixes (n : Nat) :
    ∃ t z, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Good z := by
  induction n with
  | zero =>
    refine ⟨9,_,by omega,seed,0,[true,true],Safe.pair 0 _ (Safe.nil 1),rfl,pe_refl _,?_⟩
    exact pe_cons false (pe_zeros 4)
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
  | some w =>
    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start w h
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent32Raw30OneREZeroLAR39
