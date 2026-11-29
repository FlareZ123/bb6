import SweepPumping
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RA2015
open BB6Coverage BB6Coverage.Agent31Pump

def P : List Bool := [false,true,true,false]
def F : List Bool := [false,true,true]
def O : List Bool := [true,true,true]
def Z : List Bool := [false,false,false]
def D1 : List Bool := [false,true,false]
def T0 : List Bool := [false,false,true]
def T1 : List Bool := [false,true,true]
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def home (R : List Bool) : Z0 := cfg 0 [false] (P++R)

inductive Digits : List Bool → Prop where
  | t0 : Digits T0
  | t1 : Digits T1
  | d0 {R} : Digits R → Digits (Z++R)
  | d1 {R} : Digits R → Digits (D1++R)

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨true,true,1⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none

theorem entry : run0 table 40 ⟨0,[],[]⟩ = some (home T0) := rfl

theorem forward (R : List Bool) :
    run0 table 3 (home R) = some (cfg 1 (O++[false]) ([false]++R)) := rfl

theorem oneCarry (L R : List Bool) :
    run0 table 5 (cfg 1 L ([false]++D1++R)) =
      some (cfg 1 (O++L) ([false]++R)) := rfl

theorem stopBit (L R : List Bool) (b : Bool) :
    run0 table 6 (cfg 1 (O++L) ([false,false,false,b]++R)) =
      some ⟨4,[true,true]++L,F++[true,b]++R⟩ := rfl

theorem terminal (L : List Bool) :
    run0 table 12 (cfg 1 (O++L) ([false]++T1)) =
      some ⟨4,O++O++L,F++[true]⟩ := rfl

theorem erase2 (L R : List Bool) :
    run0 table 14 ⟨4,[true,true]++L,F++R⟩ =
      some ⟨4,L,F++[false,false]++R⟩ := rfl

theorem erase3 (L R : List Bool) :
    run0 table 21 ⟨4,O++L,F++R⟩ =
      some ⟨4,L,F++Z++R⟩ := rfl

theorem finish (R : List Bool) :
    run0 table 1 ⟨4,[false],R⟩ = some (cfg 0 [false] R) := by
  cases R <;> rfl

theorem zero_comm (n : Nat) : [false]++rep Z n = rep Z n++[false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [false]++(Z++rep Z n) = (Z++rep Z n)++[false]
    calc
      _ = Z++([false]++rep Z n) := rfl
      _ = Z++(rep Z n++[false]) := by rw [ih]
      _ = _ := by rw [List.append_assoc]

theorem drain (n : Nat) (R : List Bool) :
    run0 table (21*n+1) ⟨4,rep O n++[false],F++[false]++R⟩ =
      some (home (rep Z n++R)) := by
  have h1 := sweepL table 4 [] F O Z 21 erase3 n [false] ([false]++R)
  simp only [List.nil_append,List.append_assoc] at h1
  have H := join0 h1 (finish _)
  have hw : F++(rep Z n++[false]++R) = P++(rep Z n++R) := by
    calc
      _ = F++((rep Z n++[false])++R) := by simp only [List.append_assoc]
      _ = F++(([false]++rep Z n)++R) := by rw [zero_comm]
      _ = _ := by simp only [P,F,List.append_assoc]; rfl
  simpa only [home,hw,List.append_assoc] using H

theorem stopAndRestore (n : Nat) (R : List Bool) (b : Bool) :
    run0 table (6+14+(21*n+1)) (cfg 1 (rep O (n+1)++[false]) ([false,false,false,b]++R)) =
      some (home (rep Z n++[false,true,b]++R)) := by
  have h1 := stopBit (rep O n++[false]) R b
  have h2 := erase2 (rep O n++[false]) ([true,b]++R)
  have H := join0 h1 h2
  have H' : run0 table (6+14) (cfg 1 (rep O (n+1)++[false]) ([false,false,false,b]++R)) =
      some ⟨4,rep O n++[false],F++[false]++([false,true,b]++R)⟩ := by
    simpa only [rep,List.append_assoc] using H
  simpa only [Nat.add_assoc,List.append_assoc] using join0 H' (drain n ([false,true,b]++R))

theorem carry (n : Nat) {R : List Bool} (hd : Digits R) :
    ∃ t S, 0<t ∧ Digits S ∧
      run0 table t (cfg 1 (rep O (n+1)++[false]) ([false]++R)) =
        some (home (rep Z n++S)) := by
  induction hd generalizing n with
  | t0 =>
    exact ⟨6+14+(21*n+1),T1,by omega,Digits.t1,by
      simpa only [T0,T1,List.append_nil,List.append_assoc] using stopAndRestore n [] true⟩
  | t1 =>
    have h1 := terminal (rep O n++[false])
    have h2 := erase3 (rep O (n+1)++[false]) [true]
    have h1' : run0 table 12 (cfg 1 (rep O (n+1)++[false]) ([false]++T1)) =
        some ⟨4,O++(rep O (n+1)++[false]),F++[true]⟩ := by
      simpa only [rep,List.append_assoc] using h1
    have H := join0 h1' h2
    have H' : run0 table (12+21) (cfg 1 (rep O (n+1)++[false]) ([false]++T1)) =
        some ⟨4,rep O (n+1)++[false],F++[false]++T0⟩ := by
      simpa only [F,Z,T0,List.append_assoc] using H
    refine ⟨12+21+(21*(n+1)+1),Z++T0,by omega,Digits.d0 Digits.t0,?_⟩
    have HH := join0 H' (drain (n+1) T0)
    have he : rep Z (n+1) = rep Z n++Z := (rep_snoc Z n).symm
    rw [he] at HH
    simpa only [Nat.add_assoc,List.append_assoc] using HH
  | @d0 R hr ih =>
    exact ⟨6+14+(21*n+1),D1++R,by omega,Digits.d1 hr,by
      simpa only [Z,D1,List.append_assoc] using stopAndRestore n R false⟩
  | @d1 R hr ih =>
    obtain ⟨t,S,ht,hS,h2⟩ := ih (n+1)
    have h1 := oneCarry (rep O (n+1)++[false]) R
    have h1' : run0 table 5 (cfg 1 (rep O (n+1)++[false]) ([false]++(D1++R))) =
        some (cfg 1 (rep O ((n+1)+1)++[false]) ([false]++R)) := by
      simpa only [rep,List.append_assoc] using h1
    refine ⟨5+t,Z++S,by omega,Digits.d0 hS,?_⟩
    have H := join0 h1' h2
    have he : rep Z (n+1) = rep Z n++Z := (rep_snoc Z n).symm
    rw [he] at H
    simpa only [List.append_assoc] using H

theorem live (k : Nat) :
    ∃ t R, k≤t ∧ Digits R ∧ run0 table t ⟨0,[],[]⟩ = some (home R) := by
  induction k with
  | zero => exact ⟨40,T0,by decide,Digits.t0,entry⟩
  | succ k ih =>
    obtain ⟨t,R,ht,hd,hr⟩ := ih
    obtain ⟨u,S,hu,hs,h2⟩ := carry 0 hd
    have h2' : run0 table u (cfg 1 (O++[false]) ([false]++R)) = some (home S) := by
      simpa only [rep,List.nil_append,List.append_nil] using h2
    exact ⟨t+(3+u),S,by omega,hs,join0 hr (join0 (forward R) h2')⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,_,hr⟩ := live n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home R) :=
    (run_project table t start).trans hr
  cases he : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [he] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases hh : run m n blank with
    | none => simp [hh] at H
    | some z => rfl

#print axioms never
end BB6.Agent19Raw40.E00RA2015
