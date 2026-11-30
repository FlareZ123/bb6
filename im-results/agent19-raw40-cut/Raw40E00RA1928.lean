import SweepPumping
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RA1928
open BB6Coverage BB6Coverage.Agent31Pump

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
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def P : List Bool := [false,true,true,false,false]
def Z : List Bool := [false,false,false]
def U : List Bool := [true,false,false]
def T0 : List Bool := [false,true]
def T1 : List Bool := [true,true]
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def home (R : List Bool) : Z0 := cfg 0 [false] (P++R)
def bits (b : Bool) (n : Nat) := rep [b] n

theorem bits_add (b : Bool) (a c : Nat) :
    bits b (a+c) = bits b a ++ bits b c := by
  induction a with
  | zero => simp [bits,rep]
  | succ a ih =>
    rw [show a+1+c=(a+c)+1 by omega]
    change b::bits b (a+c) = b::(bits b a++bits b c)
    rw [ih]

theorem bits_three (b : Bool) (n : Nat) :
    rep [b,b,b] n = bits b (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega,bits_add]
    change [b,b,b]++rep [b,b,b] n = [b,b,b]++bits b (3*n)
    rw [ih]

def Reaches (x y : Z0) : Prop := ∃ t, 0<t ∧ run0 table t x = some y
theorem reach {x y : Z0} {t : Nat} (ht : 0<t) (h : run0 table t x = some y) :
    Reaches x y := ⟨t,ht,h⟩
theorem chain {x y z : Z0} (h : Reaches x y) (g : Reaches y z) : Reaches x z := by
  obtain ⟨a,ha,h1⟩ := h
  obtain ⟨b,hb,h2⟩ := g
  exact ⟨a+b,by omega,join0 h1 h2⟩

theorem entry : run0 table 58 ⟨0,[],[]⟩ = some (home T0) := rfl

theorem setup (R : List Bool) :
    run0 table 6 (home (true::R)) =
      some ⟨0,[false,true,true,true,true,false],true::R⟩ := rfl

theorem advanceOne (L R : List Bool) :
    run0 table 5 ⟨0,false::L,[true,false,false,true]++R⟩ =
      some ⟨0,false::(bits true 3++L),true::R⟩ := rfl

theorem stop (L R : List Bool) :
    run0 table 8 ⟨0,false::L,[true,false,false,false]++R⟩ =
      some ⟨4,true::L,[false,true,true,true]++R⟩ := rfl

theorem overflow (L : List Bool) :
    run0 table 9 ⟨0,false::L,[true,true]⟩ =
      some ⟨4,[true,true]++L,[false,true,true,true]⟩ := rfl

theorem stop0 (R : List Bool) :
    run0 table 9 (home (false::R)) =
      some ⟨4,[true,true,false],[false,true,true,true]++R⟩ := rfl

/-- Carrying across complete 100 blocks, stopping at a known next one. -/
theorem advance (n : Nat) (L R : List Bool) :
    run0 table (5*n) ⟨0,false::L,rep U n++true::R⟩ =
      some ⟨0,false::(bits true (3*n)++L),true::R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      simpa only [rep,U,bits,List.append_assoc,List.nil_append] using advanceOne L R
    | succ n =>
      have h1 := advanceOne L ([false,false]++(rep U n++true::R))
      have h1' : run0 table 5 ⟨0,false::L,rep U (n+2)++true::R⟩ =
          some ⟨0,false::(bits true 3++L),rep U (n+1)++true::R⟩ := by
        simpa only [rep,U,List.append_assoc] using h1
      have H := join0 h1' (ih (bits true 3++L))
      rw [show 5*(n+2)=5+5*(n+1) by omega,
          show 3*(n+2)=3*(n+1)+3 by omega,bits_add]
      simpa only [List.append_assoc] using H

theorem eOne (L R : List Bool) :
    run0 table 1 ⟨4,true::L,R⟩ = some ⟨4,L,true::R⟩ := rfl

theorem finish (R : List Bool) :
    run0 table 1 ⟨4,[false],R⟩ = some (cfg 0 [false] R) := by
  cases R <;> rfl

theorem clear (R : List Bool) :
    run0 table 2 (cfg 0 [false] (true::R)) =
      some (cfg 0 [false] (false::R)) := rfl

theorem clearE (n : Nat) (R : List Bool) :
    Reaches ⟨4,bits true (n+1)++[false],R⟩
      (cfg 0 [false] (false::(bits true n++R))) := by
  have h := sweepL table 4 [] [] [true] [true] 1 eOne (n+1) [false] R
  simp only [List.nil_append,← bits] at h
  have h2 := join0 h (finish (bits true (n+1)++R))
  have h2' : run0 table (1*(n+1)+1) ⟨4,bits true (n+1)++[false],R⟩ =
      some (cfg 0 [false] (true::(bits true n++R))) := by
    simpa only [bits,rep,List.append_assoc] using h2
  exact reach (by omega) (join0 h2' (clear (bits true n++R)))

/-- B1 sweep, written with the current cell included in the right word. -/
theorem bOne (L R : List Bool) :
    run0 table 1 (cfg 1 L (true::R)) = some (cfg 1 (true::L) R) := by
  cases R <;> rfl

theorem bSweep (n : Nat) (L R : List Bool) :
    run0 table n (cfg 1 L (bits true n++R)) =
      some (cfg 1 (bits true n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have H := join0 (bOne L (bits true n++R)) (ih (true::L))
    have hcomm : bits true n++[true] = [true]++bits true n :=
      rep_snoc [true] n
    have hh : bits true n++true::L = true::(bits true n++L) := by
      calc
        _ = (bits true n++[true])++L := by simp only [List.append_assoc]; rfl
        _ = _ := by rw [hcomm]; rfl
    rw [show n+1=1+n by omega]
    simpa only [bits,rep,List.append_assoc,hh] using H

theorem aStart (R : List Bool) :
    run0 table 1 (cfg 0 [false] (false::R)) =
      some (cfg 1 [true,false] R) := by
  cases R <;> rfl

theorem bEnd (L R : List Bool) :
    run0 table 6 ⟨1,false::true::true::L,[true,true]++R⟩ =
      some ⟨4,true::L,[false,true,true,false]++R⟩ := rfl

theorem drain0 (R : List Bool) :
    Reaches (cfg 0 [false] ([false,false,true,true]++R))
      (cfg 0 [false] ([false,true,true,false]++R)) :=
  reach (t:=8) (by decide) (by rfl)

theorem drainOne (n : Nat) (R : List Bool) :
    Reaches (cfg 0 [false] (false::(bits true (n+1)++[false,true,true]++R)))
      (cfg 0 [false] (false::(bits true n++[false,true,true,false]++R))) := by
  have h1 := aStart (bits true (n+1)++[false,true,true]++R)
  have h2 := bSweep (n+1) [true,false] ([false,true,true]++R)
  have h12 := join0 h1 h2
  have hw : bits true (n+1)++[true,false] =
      true::true::(bits true n++[false]) := by
    have h := rep_snoc [true] n
    change [true]++bits true n++[true,false] = true::true::(bits true n++[false])
    calc
      _ = true::((bits true n++[true])++[false]) := by simp only [List.append_assoc]; rfl
      _ = _ := by rw [h]; rfl
  have h12' : run0 table (1+(n+1))
      (cfg 0 [false] (false::(bits true (n+1)++[false,true,true]++R))) =
      some ⟨1,false::true::true::(bits true n++[false]),[true,true]++R⟩ := by
    simpa only [cfg,hw,List.append_assoc] using h12
  have H := join0 h12' (bEnd (bits true n++[false]) R)
  have H' : Reaches (cfg 0 [false] (false::(bits true (n+1)++[false,true,true]++R)))
      ⟨4,bits true (n+1)++[false],[false,true,true,false]++R⟩ := by
    exact reach (by omega) (by simpa only [bits,rep,List.append_assoc] using H)
  exact chain H' (clearE n ([false,true,true,false]++R))

theorem drain (n : Nat) (R : List Bool) :
    Reaches (cfg 0 [false] (false::(bits true n++[false,true,true]++R)))
      (cfg 0 [false] ([false,true,true,false]++bits false n++R)) := by
  induction n generalizing R with
  | zero => exact drain0 R
  | succ n ih =>
    have h1 := drainOne n R
    have h2 := ih (false::R)
    have h1' : Reaches (cfg 0 [false] (false::(bits true (n+1)++[false,true,true]++R)))
        (cfg 0 [false] (false::(bits true n++[false,true,true]++false::R))) := by
      simpa only [List.append_assoc] using h1
    have H := chain h1' h2
    have hw : bits false (n+1) = bits false n++[false] :=
      (rep_snoc [false] n).symm
    simpa only [hw,List.append_assoc] using H

theorem carryZero (k : Nat) (R : List Bool) :
    Reaches (home (rep U k++false::R))
      (cfg 0 [false] (false::(bits true (3*k+1)++[false,true,true,true]++R))) := by
  cases k with
  | zero =>
    exact chain (reach (t:=9) (by decide) (stop0 R)) (clearE 1 ([false,true,true,true]++R))
  | succ n =>
    have h1 := setup ([false,false]++(rep U n++false::R))
    have h1' : run0 table 6 (home (rep U (n+1)++false::R)) =
        some ⟨0,false::(bits true 4++[false]),rep U (n+1)++false::R⟩ := by
      simpa only [rep,U,List.append_assoc] using h1
    have ha := advance n (bits true 4++[false]) ([false,false,false]++R)
    have hw : rep U (n+1)++false::R = rep U n++true::([false,false,false]++R) := by
      rw [show rep U (n+1)=rep U n++U from (rep_snoc U n).symm]
      simp only [U,List.append_assoc]
    rw [← hw] at ha
    have H := join0 (join0 h1' ha) (stop (bits true (3*n)++(bits true 4++[false])) R)
    have hbits : bits true (3*n+5) = true::(bits true (3*n)++bits true 4) := by
      rw [show 3*n+5=(3*n+4)+1 by omega]
      change true::bits true (3*n+4) = _
      rw [bits_add]
    have HH : Reaches (home (rep U (n+1)++false::R))
        ⟨4,bits true (3*(n+1)+1+1)++[false],[false,true,true,true]++R⟩ := by
      rw [show 3*(n+1)+1+1=3*n+5 by omega,hbits]
      exact reach (by omega) (by simpa only [List.append_assoc] using H)
    exact chain HH (clearE (3*(n+1)+1) ([false,true,true,true]++R))

theorem carryOverflow (k : Nat) :
    Reaches (home (rep U k++T1))
      (cfg 0 [false] (false::(bits true (3*k+5)++[false,true,true,true]))) := by
  have h1 : run0 table 6 (home (rep U k++T1)) =
      some ⟨0,false::(bits true 4++[false]),rep U k++T1⟩ := by
    cases k with
    | zero => exact setup [true]
    | succ n => simpa only [rep,U,List.append_assoc] using setup ([false,false]++(rep U n++T1))
  have ha := advance k (bits true 4++[false]) [true]
  have H := join0 (join0 h1 ha) (overflow (bits true (3*k)++(bits true 4++[false])))
  have hbits : bits true (3*k+5+1) = [true,true]++bits true (3*k)++bits true 4 := by
    rw [show 3*k+5+1=2+(3*k+4) by omega,bits_add,bits_add]
    rfl
  have HH : Reaches (home (rep U k++T1))
      ⟨4,bits true (3*k+5+1)++[false],[false,true,true,true]⟩ := by
    rw [hbits]
    exact reach (by omega) (by simpa only [List.append_assoc] using H)
  exact chain HH (clearE (3*k+5) [false,true,true,true])

theorem returnZero (k : Nat) (R : List Bool) :
    Reaches (home (rep U k++false::R)) (home (rep Z k++true::R)) := by
  have h1 := carryZero k R
  have h2 := drain (3*k+1) (true::R)
  have H := chain h1 h2
  have hw : bits false (3*k+1) = false::rep Z k := by
    rw [show 3*k+1=1+3*k by omega,bits_add,← bits_three]
    rfl
  simpa only [hw,home,P,List.append_assoc] using H

theorem returnOverflow (k : Nat) :
    Reaches (home (rep U k++T1)) (home (rep Z (k+1)++T0)) := by
  have H := chain (carryOverflow k) (drain (3*k+5) [true])
  have hw : bits false (3*k+5) = [false]++rep Z (k+1)++[false] := by
    rw [show 3*k+5=1+(3*(k+1)+1) by omega,bits_add,bits_add,← bits_three]
    rfl
  simpa only [hw,home,P,T0,List.append_assoc] using H

inductive Digits : List Bool → Prop where
  | t0 : Digits T0
  | t1 : Digits T1
  | z {R} : Digits R → Digits (Z++R)
  | u {R} : Digits R → Digits (U++R)

theorem nextAux (k : Nat) {R : List Bool} (hd : Digits R) :
    ∃ S, Digits S ∧ Reaches (home (rep U k++R)) (home (rep Z k++S)) := by
  induction hd generalizing k with
  | t0 => exact ⟨T1,Digits.t1,returnZero k [true]⟩
  | t1 =>
    refine ⟨Z++T0,Digits.z Digits.t0,?_⟩
    have H := returnOverflow k
    rw [show rep Z (k+1)=rep Z k++Z from (rep_snoc Z k).symm] at H
    simpa only [List.append_assoc] using H
  | @z R hr ih => exact ⟨U++R,Digits.u hr,returnZero k ([false,false]++R)⟩
  | @u R hr ih =>
    obtain ⟨S,hs,H⟩ := ih (k+1)
    refine ⟨Z++S,Digits.z hs,?_⟩
    rw [show rep Z (k+1)=rep Z k++Z from (rep_snoc Z k).symm,
        show rep U (k+1)=rep U k++U from (rep_snoc U k).symm] at H
    simpa only [List.append_assoc] using H

theorem live (k : Nat) :
    ∃ t R, k≤t ∧ Digits R ∧ run0 table t ⟨0,[],[]⟩ = some (home R) := by
  induction k with
  | zero => exact ⟨58,T0,by decide,Digits.t0,entry⟩
  | succ k ih =>
    obtain ⟨t,R,ht,hd,hr⟩ := ih
    obtain ⟨S,hs,u,hu,h2⟩ := nextAux 0 hd
    have h2' : run0 table u (home R) = some (home S) := by
      simpa only [rep,List.nil_append] using h2
    exact ⟨t+u,S,by omega,hs,join0 hr h2'⟩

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
end BB6.Agent19Raw40.E00RA1928
