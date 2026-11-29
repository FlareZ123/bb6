import SweepPumping
import Raw54OneRDBankAudit
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.LB2415
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true  => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true  => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | _,_ => none

abbrev O : List Bool := [true]
abbrev Z : List Bool := [false]
abbrev I : List Bool := [true,true,false,false]
abbrev Lb : List Bool := [true,false,true,true]
abbrev Ob : List Bool := [false,false,true,true]
abbrev P : List Bool := [true,true,true,true,false,false,false,false]
abbrev Q : List Bool := [false,false,true,true,true,true]

def enc : List Bool → List Bool
  | [] => []
  | false::bs => false::enc bs
  | true::bs => true::true::enc bs

def phaseI (k : Nat) (bs : List Bool) : Z0 :=
  ⟨5,[false,true],rep I k ++ P ++ enc bs⟩
def phaseII (k : Nat) (bs : List Bool) : Z0 :=
  ⟨5,[false,true],rep I k ++ Q ++ enc bs⟩

theorem transferOne (L R : List Bool) :
    run0 table 6 ⟨5,false::L,I++R⟩ =
      some ⟨5,false::(Lb++L),R⟩ := by rfl

theorem transfer (k : Nat) (R : List Bool) :
    run0 table (6*k) ⟨5,[false,true],rep I k ++ R⟩ =
      some ⟨5,false::(rep Lb k ++ [true]),R⟩ := by
  simpa only [List.nil_append,List.cons_append,List.append_assoc] using
    sweepR table 5 Z [] I Lb 6 transferOne k [true] R

theorem restoreOne (L R : List Bool) :
    run0 table 8 ⟨1,Lb++L,false::R⟩ =
      some ⟨1,L,false::(Ob++R)⟩ := by rfl

theorem restoreEnd (R : List Bool) :
    run0 table 7 ⟨1,[true],false::R⟩ =
      some ⟨5,[false,true],true::true::R⟩ := by rfl

theorem rotatePair (k : Nat) (R : List Bool) :
    [true,true] ++ (rep Ob k ++ R) = rep I k ++ ([true,true] ++ R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,List.append_assoc]
    exact congrArg (fun r => I ++ r) ih

theorem restore1 (k : Nat) (R : List Bool) :
    run0 table (8*k+7) ⟨1,rep Lb k ++ [true],false::R⟩ =
      some ⟨5,[false,true],rep I k ++ [true,true] ++ R⟩ := by
  have a := sweepL table 1 [] Z Lb Ob 8 restoreOne k [true] R
  simp only [List.nil_append,List.cons_append] at a
  have h := join0 a (restoreEnd (rep Ob k ++ R))
  change run0 table (8*k+7) ⟨1,rep Lb k ++ [true],false::R⟩ =
    some ⟨5,[false,true],[true,true] ++ (rep Ob k ++ R)⟩ at h
  rw [rotatePair] at h
  simpa only [List.append_assoc] using h

theorem restore0Base (R : List Bool) :
    run0 table 12 ⟨1,[false,true],false::false::R⟩ =
      some ⟨5,[false,true],true::true::true::true::R⟩ := by rfl

theorem restore0One (L R : List Bool) :
    run0 table 13 ⟨1,false::(Lb++L),false::false::R⟩ =
      some ⟨1,L,false::(Ob++[true,true]++R)⟩ := by rfl

theorem restore0 (k : Nat) (R : List Bool) :
    run0 table (8*k+12) ⟨1,false::(rep Lb k ++ [true]),false::false::R⟩ =
      some ⟨5,[false,true],rep I k ++ [true,true,true,true] ++ R⟩ := by
  cases k with
  | zero => exact restore0Base R
  | succ k =>
    have h := join0 (restore0One (rep Lb k ++ [true]) R)
      (restore1 k (Ob++[true,true]++R))
    rw [show 8*(k+1)+12=13+(8*k+7) by omega]
    have eq : rep I (k+1) = rep I k ++ I := by rw [rep, rep_snoc]
    rw [eq]
    simp only [List.append_assoc,rep] at h ⊢
    exact h

theorem I_to_II (k : Nat) (bs : List Bool) :
    run0 table (14*k+34) (phaseI k bs) = some (phaseII (k+1) bs) := by
  have a := transfer k (P++enc bs)
  have b : run0 table 27 ⟨5,false::(rep Lb k ++ [true]),P++enc bs⟩ =
      some ⟨1,rep Lb k ++ [true],false::([false,false,false,false,true,true,true,true]++enc bs)⟩ := by rfl
  have c := restore1 k ([false,false,false,false,true,true,true,true]++enc bs)
  have H := join0 (join0 a b) c
  rw [show 14*k+34=6*k+27+(8*k+7) by omega]
  simp only [phaseI,phaseII,List.append_assoc] at H ⊢
  have eq : rep I (k+1) = rep I k ++ I := by rw [rep, rep_snoc]
  rw [eq]
  simp only [List.append_assoc] at H ⊢
  exact H

def carryCfg (k c : Nat) (bs : List Bool) : Z0 :=
  ⟨5,false::(rep O (c+4) ++ false::(rep Lb k ++ [true])),true::enc bs⟩
def backCfg (k c : Nat) (bs : List Bool) : Z0 :=
  ⟨1,rep O (c+4) ++ false::(rep Lb k ++ [true]),Ob++enc bs⟩

theorem II_enter (k : Nat) (bs : List Bool) :
    run0 table (6*k+9) (phaseII k bs) = some (carryCfg k 0 bs) := by
  have a := transfer k (Q++enc bs)
  have b : run0 table 9 ⟨5,false::(rep Lb k ++ [true]),Q++enc bs⟩ =
      some (carryCfg k 0 bs) := by rfl
  simpa only [phaseII,List.append_assoc] using join0 a b

theorem carry3 (k c : Nat) (bs : List Bool) :
    run0 table 7 (carryCfg k c (false::true::bs)) =
      some (carryCfg k (c+3) bs) := by rfl
theorem carry4 (k c : Nat) (bs : List Bool) :
    run0 table 10 (carryCfg k c (true::true::bs)) =
      some (carryCfg k (c+4) bs) := by rfl
theorem stop00 (k c : Nat) (bs : List Bool) :
    run0 table 9 (carryCfg k c (false::false::bs)) = some (backCfg k c bs) := by rfl
theorem stopNil (k c : Nat) :
    run0 table 9 (carryCfg k c []) = some (backCfg k c []) := by rfl
theorem stopZero (k c : Nat) :
    run0 table 9 (carryCfg k c [false]) = some (backCfg k c []) := by rfl
theorem stop110 (k c : Nat) (bs : List Bool) :
    run0 table 12 (carryCfg k c (true::false::bs)) = some (backCfg k (c+1) bs) := by rfl
theorem stopPair (k c : Nat) :
    run0 table 12 (carryCfg k c [true]) = some (backCfg k (c+1) []) := by rfl


theorem encZeros (c : Nat) (bs : List Bool) :
    enc (List.replicate c false ++ bs) = rep Z c ++ enc bs := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [List.replicate_succ,List.cons_append,enc,rep]
    rw [ih]
    rfl

theorem zerosShift (c : Nat) (R : List Bool) :
    rep Z (c+4) ++ (Ob++R) =
      false::false::false::false::false::false::(rep Z c ++ true::true::R) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change false::(rep Z (c+4) ++ (Ob++R)) =
      false::false::false::false::false::false::false::(rep Z c ++ true::true::R)
    rw [ih]

theorem clearOne (L R : List Bool) :
    run0 table 1 ⟨1,true::L,R⟩ = some ⟨1,L,false::R⟩ := by rfl

theorem finish (k c : Nat) (bs : List Bool) :
    run0 table (8*k+c+16) (backCfg k c bs) =
      some (phaseI k (List.replicate c false ++ true::bs)) := by
  have a := sweepL table 1 [] [] O Z 1 clearOne (c+4)
    (false::(rep Lb k ++ [true])) (Ob++enc bs)
  simp only [List.nil_append,Nat.one_mul] at a
  rw [zerosShift] at a
  have b := restore0 k (false::false::false::false::(rep Z c ++ true::true::enc bs))
  have H := join0 a b
  rw [show 8*k+c+16=(c+4)+(8*k+12) by omega]
  unfold backCfg phaseI
  rw [encZeros]
  simp only [List.append_assoc] at H ⊢
  exact H

theorem carry_done (k : Nat) (bs : List Bool) (c : Nat) :
    ∃ n : Nat, 0<n ∧ ∃ out : List Bool,
      run0 table n (carryCfg k c bs) = some (phaseI k out) := by
  cases bs with
  | nil =>
    exact ⟨9+(8*k+c+16),by omega,_,join0 (stopNil k c) (finish k c [])⟩
  | cons b bs =>
    cases bs with
    | nil =>
      cases b
      · exact ⟨9+(8*k+c+16),by omega,_,join0 (stopZero k c) (finish k c [])⟩
      · exact ⟨12+(8*k+(c+1)+16),by omega,_,join0 (stopPair k c) (finish k (c+1) [])⟩
    | cons d ds =>
      cases b <;> cases d
      · exact ⟨9+(8*k+c+16),by omega,_,join0 (stop00 k c ds) (finish k c ds)⟩
      · obtain ⟨n,hn,out,h⟩ := carry_done k ds (c+3)
        exact ⟨7+n,by omega,out,join0 (carry3 k c ds) h⟩
      · exact ⟨12+(8*k+(c+1)+16),by omega,_,join0 (stop110 k c ds) (finish k (c+1) ds)⟩
      · obtain ⟨n,hn,out,h⟩ := carry_done k ds (c+4)
        exact ⟨10+n,by omega,out,join0 (carry4 k c ds) h⟩
termination_by bs.length
decreasing_by all_goals (simp_wf; omega)

theorem II_to_II (k : Nat) (bs : List Bool) :
    ∃ n : Nat, 0<n ∧ ∃ out : List Bool,
      run0 table n (phaseII k bs) = some (phaseII (k+1) out) := by
  obtain ⟨n,hn,out,h⟩ := carry_done k bs 0
  exact ⟨6*k+9+n+(14*k+34),by omega,out,
    join0 (join0 (II_enter k bs) h) (I_to_II k out)⟩

theorem entry : run0 table 47 ⟨0,[],[]⟩ = some (phaseII 1 []) := by rfl


theorem arbitrary (n : Nat) : ∃ t : Nat, n ≤ t ∧ ∃ bs : List Bool,
    run0 table t ⟨0,[],[]⟩ = some (phaseII (n+1) bs) := by
  induction n with
  | zero => exact ⟨47,by omega,[],entry⟩
  | succ n ih =>
    obtain ⟨t,ht,bs,h⟩ := ih
    obtain ⟨d,hd,out,g⟩ := II_to_II (n+1) bs
    exact ⟨t+d,by omega,out,join0 h g⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,bs,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t Agent31Pump.start).map project =
      some (phaseII (n+1) bs) :=
    (run_project table t Agent31Pump.start).trans hr
  cases h : Agent50Zipper.zrun table t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := Agent50Zipper.zrun_sound table m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (Agent50Zipper.embed z) at H
    cases he : run m n (emptyAt 0) with
    | none => simp [he] at H
    | some c =>
      change (run m n (emptyAt 0)).isSome = true
      rw [he]
      rfl

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms I_to_II
#print axioms carry_done
#print axioms never
#print axioms cover
end BB6.Agent8Raw54.LB2415
