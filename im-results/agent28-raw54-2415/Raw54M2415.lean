import SweepPumping

namespace BB6Coverage.Agent28Raw54M2415
open BB6Coverage Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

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

def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
abbrev U : List Bool := [true,true,false,false]
abbrev V : List Bool := [true,false,true,true]

theorem scanOne (L R : List Bool) :
    run0 table 6 (cfg 0 (false::L) (U++R)) = some (cfg 0 (false::(V++L)) R) := by rfl

theorem scanBlocks (n : Nat) (L R : List Bool) :
    run0 table (6*n) (cfg 0 (false::L) (rep U n ++ R)) =
      some (cfg 0 (false::(rep V n ++ L)) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have a := scanOne L (rep U n ++ R)
    have b := ih (V ++ L)
    have H := join0 a b
    rw [Nat.mul_succ, Nat.add_comm (6*n) 6]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep V n) V L,rep_snoc V n] using H

theorem scanFour (L R : List Bool) :
    run0 table 10 (cfg 0 (false::L) ([true,true,true,true]++R)) =
      some (cfg 0 (false::true::true::true::true::L) R) := by rfl

theorem openCarry (L R : List Bool) :
    run0 table 9 (cfg 0 (false::L) ([false,false,true,true,true,true]++R)) =
      some (cfg 0 (false::true::true::true::true::false::L) (true::R)) := by rfl

inductive Word : List Bool → Prop
  | nil : Word []
  | zero {w} : Word w → Word (false::w)
  | pair {w} : Word w → Word (true::true::w)

def carry (p : Nat) (Y W : List Bool) : Z0 :=
  cfg 0 (false::(List.replicate p true ++ false::Y)) (true::W)
def ending (p : Nat) (Y W : List Bool) : Z0 :=
  cfg 4 (List.replicate p true ++ false::Y) ([true,false,true,true]++W)

theorem carryNil (p : Nat) (Y : List Bool) :
    run0 table 7 (carry p Y []) = some (ending p Y []) := by rfl
theorem carryZero (p : Nat) (Y : List Bool) :
    run0 table 7 (carry p Y [false]) = some (ending p Y []) := by rfl
theorem carry00 (p : Nat) (Y R : List Bool) :
    run0 table 7 (carry p Y (false::false::R)) = some (ending p Y R) := by rfl
theorem carry11 (p : Nat) (Y : List Bool) :
    run0 table 10 (carry p Y [true,true]) = some (ending (1+p) Y []) := by rw [Nat.add_comm 1 p]; rfl
theorem carry110 (p : Nat) (Y R : List Bool) :
    run0 table 10 (carry p Y (true::true::false::R)) = some (ending (1+p) Y R) := by rw [Nat.add_comm 1 p]; rfl
theorem carry011 (p : Nat) (Y R : List Bool) :
    run0 table 7 (carry p Y (false::true::true::R)) = some (carry (3+p) Y R) := by rw [Nat.add_comm 3 p]; rfl
theorem carry1111 (p : Nat) (Y R : List Bool) :
    run0 table 10 (carry p Y (true::true::true::true::R)) = some (carry (4+p) Y R) := by rw [Nat.add_comm 4 p]; rfl

theorem carryScan (W : List Bool) (hw : Word W) (p : Nat) (Y : List Bool) :
    ∃ t p' T, p ≤ p' ∧ 0 < t ∧ Word T ∧ run0 table t (carry p Y W) = some (ending p' Y T) := by
  cases hw with
  | nil => exact ⟨7,p,[],by omega,by omega,.nil,carryNil p Y⟩
  | @zero w h =>
    cases h with
    | nil => exact ⟨7,p,[],by omega,by omega,.nil,carryZero p Y⟩
    | @zero r h => exact ⟨7,p,r,by omega,by omega,h,carry00 p Y r⟩
    | @pair r h =>
      obtain ⟨t,p',T,hp,ht,hT,hr⟩ := carryScan r h (3+p) Y
      exact ⟨7+t,p',T,by omega,by omega,hT,join0 (carry011 p Y r) hr⟩
  | @pair w h =>
    cases h with
    | nil => exact ⟨10,1+p,[],by omega,by omega,.nil,carry11 p Y⟩
    | @zero r h => exact ⟨10,1+p,r,by omega,by omega,h,carry110 p Y r⟩
    | @pair r h =>
      obtain ⟨t,p',T,hp,ht,hT,hr⟩ := carryScan r h (4+p) Y
      exact ⟨10+t,p',T,by omega,by omega,hT,join0 (carry1111 p Y r) hr⟩
termination_by W.length

theorem erase (n : Nat) (L R : List Bool) :
    run0 table n ⟨1,List.replicate n true ++ L,R⟩ =
      some ⟨1,L,List.replicate n false ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 table n ⟨1,List.replicate n true ++ L,false::R⟩ =
      some ⟨1,L,false::(List.replicate n false ++ R)⟩
    rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]
    exact ih (false::R)

theorem exitCarry (p : Nat) (Y T : List Bool) :
    run0 table (1+p) (ending p Y T) =
      some ⟨1,false::Y,[false,false] ++ List.replicate p false ++ [true,true] ++ T⟩ := by
  have h : run0 table 1 (ending p Y T) =
      some ⟨1,List.replicate p true ++ false::Y,[false,false,true,true]++T⟩ := by rfl
  have H := join0 h (erase p (false::Y) ([false,false,true,true]++T))
  rw [show [false,false,true,true]++T = List.replicate 2 false ++ ([true,true]++T) by rfl] at H
  simp only [← List.append_assoc,List.replicate_append_replicate] at H ⊢
  rw [Nat.add_comm p 2] at H
  rw [Nat.add_comm 2 p, List.replicate_succ, List.replicate_succ] at H
  exact H

def clean (n : Nat) (R : List Bool) : Z0 :=
  ⟨1,true::(rep V n ++ [true]),[false,false]++R⟩

theorem cleanOne (L R : List Bool) :
    run0 table 8 ⟨1,true::(V++L),[false,false]++R⟩ =
      some ⟨1,true::L,[false,false]++U++R⟩ := by rfl

theorem cleanBlocks (n : Nat) (R : List Bool) :
    run0 table (8*n) (clean n R) = some (clean 0 (rep U n ++ R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have a := cleanOne (rep V n ++ [true]) R
    have b := ih (U++R)
    have H := join0 a b
    rw [Nat.mul_succ,Nat.add_comm (8*n) 8]
    simpa only [clean,rep,List.append_assoc,← List.append_assoc (rep U n) U R,rep_snoc U n] using H

theorem cleanFinish (R : List Bool) :
    run0 table 9 (clean 0 R) = some (cfg 0 [false,true] (U++R)) := by rfl

theorem cleanAll (n : Nat) (R : List Bool) :
    run0 table (8*n+9) (clean n R) = some (cfg 0 [false,true] (rep U (n+1)++R)) := by
  have H := join0 (cleanBlocks n R) (cleanFinish (rep U n++R))
  simpa only [rep,List.append_assoc] using H

theorem cleanZero (R : List Bool) :
    run0 table 13 ⟨1,[false,true],[false,false]++R⟩ =
      some (cfg 0 [false,true] ([true,true,true,true]++R)) := by rfl

theorem cleanFirst (L R : List Bool) :
    run0 table 12 ⟨1,false::(V++L),[false,false]++R⟩ =
      some ⟨1,true::L,[false,false,true,true,true,true]++R⟩ := by rfl

theorem cleanFromZero (n : Nat) (R : List Bool) :
    run0 table (8*n+13) ⟨1,false::(rep V n ++ [true]),[false,false]++R⟩ =
      some (cfg 0 [false,true] (rep U n ++ [true,true,true,true]++R)) := by
  cases n with
  | zero => exact cleanZero R
  | succ n =>
    have a := cleanFirst (rep V n ++ [true]) R
    have b := cleanAll n ([true,true,true,true]++R)
    have H := join0 a b
    rw [show 8*(n+1)+13 = 12+(8*n+9) by omega]
    simpa only [clean,rep,List.append_assoc] using H

def outer (k : Nat) (W : List Bool) : Z0 :=
  cfg 0 [false,true] (rep U k ++ [false,false,true,true,true,true]++W)
def inner (k : Nat) (W : List Bool) : Z0 :=
  cfg 0 [false,true] (rep U k ++ [true,true,true,true,false,false,false,false]++W)

theorem toClean (L W : List Bool) :
    run0 table 15 (cfg 0 (false::true::true::true::true::L) ([false,false,false,false]++W)) =
      some ⟨1,true::L,[false,false,false,false,true,true,true,true]++W⟩ := by rfl

theorem innerOuter (k : Nat) (W : List Bool) :
    run0 table (14*k+34) (inner k W) = some (outer (k+1) W) := by
  have a := scanBlocks k [true] ([true,true,true,true,false,false,false,false]++W)
  have b := scanFour (rep V k++[true]) ([false,false,false,false]++W)
  have c := toClean (rep V k++[true]) W
  have d := cleanAll k ([false,false,true,true,true,true]++W)
  have H := join0 (join0 (join0 a b) c) d
  rw [show 14*k+34 = ((6*k+10)+15)+(8*k+9) by omega]
  simpa only [inner,outer,rep,List.append_assoc] using H

theorem wordZeros (n : Nat) {W : List Bool} (h : Word W) : Word (List.replicate n false ++ W) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .zero ih

theorem outerInner (k : Nat) (W : List Bool) (hW : Word W) :
    ∃ t T, 0<t ∧ Word T ∧ run0 table t (outer k W) = some (inner k T) := by
  have a := scanBlocks k [true] ([false,false,true,true,true,true]++W)
  have b := openCarry (rep V k++[true]) W
  obtain ⟨t,p,T,hp,ht,hT,c⟩ := carryScan W hW 4 (rep V k++[true])
  have d := exitCarry p (rep V k++[true]) T
  have e := cleanFromZero k (List.replicate p false ++ [true,true]++T)
  have H := join0 (join0 (join0 (join0 a b) c) d) e
  refine ⟨6*k+9+t+(1+p)+(8*k+13),List.replicate (p-4) false ++ true::true::T,by omega,wordZeros _ (.pair hT),?_⟩
  have eq : List.replicate p false = [false,false,false,false] ++ List.replicate (p-4) false := by
    rw [show [false,false,false,false] = List.replicate 4 false by rfl,List.replicate_append_replicate]
    congr 1
    omega
  rw [eq] at H
  simpa only [outer,inner,List.append_assoc,List.cons_append,List.nil_append] using H

theorem seed : run0 table 48 ⟨0,[],[]⟩ = some (outer 1 []) := by decide

theorem growth (k : Nat) (W : List Bool) (h : Word W) :
    ∃ t T, 0<t ∧ Word T ∧ run0 table t (outer k W) = some (outer (k+1) T) := by
  obtain ⟨t,T,ht,hT,H⟩ := outerInner k W h
  exact ⟨t+(14*k+34),T,by omega,hT,join0 H (innerOuter k T)⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t W, k≤t ∧ Word W ∧ run0 table t ⟨0,[],[]⟩ = some (outer (k+1) W) := by
    intro k
    induction k with
    | zero => exact ⟨48,[],by omega,.nil,seed⟩
    | succ k ih =>
      obtain ⟨t,W,ht,hW,hr⟩ := ih
      obtain ⟨s,T,hs,hT,H⟩ := growth (k+1) W hW
      exact ⟨t+s,T,by omega,hT,join0 hr H⟩
  intro n
  obtain ⟨t,W,ht,_,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (outer (n+1) W) :=
    (run_project table t start).trans hr
  cases h : Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
end BB6Coverage.Agent28Raw54M2415
