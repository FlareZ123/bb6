import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55LF1LB2266
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact LF1LB open ID 2266, with F1 the only hole. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true  => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true  => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | _,_ => none

abbrev bits (b : Bool) (n : Nat) := rep [b] n
abbrev ones := bits true
abbrev zeros := bits false

theorem rep_add (P : List Bool) (a c : Nat) :
    rep P (a+c) = rep P a ++ rep P c := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,ih,List.append_assoc]

theorem rep_units (b : Bool) (m k : Nat) :
    rep (bits b m) k = bits b (m*k) := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    change bits b m ++ rep (bits b m) k = bits b (m*(k+1))
    rw [ih, show m*(k+1)=m+m*k by rw [Nat.mul_succ,Nat.add_comm]]
    exact (rep_add [b] m (m*k)).symm

/-- Scanned-inclusive right notation, translated to the exact source zipper. -/
def atR (q : Fin 6) (L R : List Bool) : Z0 :=
  ⟨q,R.headD false::L,R.tail⟩

def S : List Bool := [false,true,true,true]
def G : List Bool := [false,false,true,true]
def H : List Bool := [true,false,true,true]
def base : List Bool := [true,false,true,true,true]
def header : List Bool := [true,true,false,false,true,true,true,true,false,false,false]
def frame : List Bool := [true,false]
def mark : List Bool := [true,true,true,true,false]
def eBlock : List Bool := [true,true,false,false,false]
def oBlock : List Bool := [false,false,false,true,true]
def zBlock : List Bool := [false,false,false,false,false]

def left (n : Nat) : List Bool := [true,true,true] ++ rep S n
def counterFrame (n : Nat) (T : List Bool) : Z0 :=
  ⟨0,false::left n,zeros 10++T⟩

/-- A1 erases a known run of ones and leaves the next cell unqueried. -/
theorem erase (n : Nat) (L R : List Bool) :
    run0 table n ⟨0,ones n++L,R⟩ =
      some ⟨0,L,zeros n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 table n ⟨0,ones n++L,false::R⟩ =
      some ⟨0,L,zeros (n+1)++R⟩
    have h := ih (false::R)
    have he : zeros (n+1) = zeros n++[false] := (rep_snoc [false] n).symm
    rw [he,List.append_assoc]
    exact h

/-- The scan is in R for this generic framed rightward transfer. -/
theorem rightSweepAt (F I O : List Bool) (k : Nat)
    (one : ∀ L R, run0 table k (atR 0 (F++L) (I++R)) =
      some (atR 0 (F++O++L) R))
    (n : Nat) (L R : List Bool) :
    run0 table (k*n) (atR 0 (F++L) (rep I n++R)) =
      some (atR 0 (F++rep O n++L) R) := by
  induction n generalizing L with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h1 : run0 table k (atR 0 (F++L) (rep I (n+1)++R)) =
        some (atR 0 (F++(O++L)) (rep I n++R)) := by
      simpa only [rep,List.append_assoc] using one L (rep I n++R)
    have H := join0 h1 (ih (O++L))
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    have he : rep O n++(O++L) = rep O (n+1)++L := by
      rw [← List.append_assoc,rep_snoc]
      rfl
    simpa only [he,List.append_assoc] using H

theorem down (L R : List Bool) :
    run0 table 14 ⟨0,S++L,zeros 3++R⟩ =
      some ⟨0,L,zeros 3++G++R⟩ := by rfl

theorem downSweep (n : Nat) (R : List Bool) :
    run0 table (14*n) ⟨0,rep S n,zeros 3++R⟩ =
      some ⟨0,[],zeros 3++rep G n++R⟩ := by
  simpa only [List.nil_append,List.append_nil,List.append_assoc] using
    sweepL table 0 [] (zeros 3) S G 14 down n [] R

/-- This cap deliberately uses the implicit left blank, not extra stored zeros. -/
theorem bottom (R : List Bool) :
    run0 table 20 ⟨0,[],zeros 3++R⟩ =
      some (atR 0 base R) := by rfl

theorem upOne (L R : List Bool) :
    run0 table 4 (atR 0 L (G++R)) =
      some (atR 0 (H++L) R) := by rfl

theorem upSweep (n : Nat) (R : List Bool) :
    run0 table (4*n) (atR 0 base (rep G n++R)) =
      some (atR 0 (rep H n++base) R) := by
  simpa only [List.nil_append] using rightSweepAt [] G H 4 upOne n base R

theorem leftWord (n : Nat) :
    rep H n++base = base++rep S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change H++(rep H n++base) = base++(S++rep S n)
    rw [ih]
    rfl

theorem leftStage (n : Nat) (T : List Bool) :
    run0 table (100+36*n) (counterFrame n T) =
      some (atR 2 (left (n+1)) (header++T)) := by
  have h0 : run0 table 10 (counterFrame n T) =
      some ⟨0,ones 4++rep S n,[false,true,true]++zeros 7++T⟩ := by rfl
  have h1 : run0 table 4 ⟨0,ones 4++rep S n,[false,true,true]++zeros 7++T⟩ =
      some ⟨0,rep S n,zeros 3++G++zeros 7++T⟩ := by rfl
  have h2 := downSweep n (G++zeros 7++T)
  have h3 := bottom (rep G n++G++zeros 7++T)
  have h4 := upSweep n (G++zeros 7++T)
  rw [leftWord] at h4
  have h5 : run0 table 36 (atR 0 (base++rep S n) (G++zeros 7++T)) =
      some (atR 4 ([false,true]++left n) (header++T)) := by rfl
  have h6 : run0 table 8 (atR 4 ([false,true]++left n) (header++T)) =
      some ⟨0,rep S n,zeros 3++[false,false]++header++T⟩ := by rfl
  have h7 := downSweep n ([false,false]++header++T)
  have h8 := bottom (rep G n++[false,false]++header++T)
  have h9 := upSweep n ([false,false]++header++T)
  rw [leftWord] at h9
  have h10 : run0 table 2 (atR 0 (base++rep S n) ([false,false]++header++T)) =
      some (atR 2 (left (n+1)) (header++T)) := by rfl
  rw [show 100+36*n = (((((((((10+4)+14*n)+20)+4*n)+36)+8)+14*n)+20)+4*n)+2 by omega]
  simp only [List.append_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  exact join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0
    (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10

theorem rightEntry (L T : List Bool) :
    run0 table 37 (atR 2 L (header++T)) =
      some (atR 0 (frame++ones 8++false::L) T) := by rfl

theorem eCarry (L R : List Bool) :
    run0 table 31 (atR 0 (frame++L) (eBlock++R)) =
      some (atR 0 (frame++ones 5++L) R) := by rfl

theorem oCarry (L R : List Bool) :
    run0 table 9 (atR 0 (frame++L) (oBlock++R)) =
      some (atR 0 (frame++mark++L) R) := by rfl

theorem eStop (L Y : List Bool) :
    run0 table 22 (atR 0 (frame++L) (mark++Y)) =
      some ⟨0,ones 5++L,ones 2++Y⟩ := by rfl

theorem eStopLast (L : List Bool) :
    run0 table 22 (atR 0 (frame++L) (ones 4)) =
      some ⟨0,ones 5++L,ones 2⟩ := by rfl

theorem oStop (L Y : List Bool) :
    run0 table 21 (atR 0 (frame++L) (zeros 4++Y)) =
      some ⟨0,ones 2++L,ones 4++Y⟩ := by rfl

theorem oStopLast (L : List Bool) :
    run0 table 21 (atR 0 (frame++L) []) =
      some ⟨0,ones 2++L,ones 4⟩ := by rfl

theorem pop (L U : List Bool) :
    run0 table 10 ⟨0,false::L,zeros 6++U⟩ =
      some ⟨0,true::L,[false,true,true,false,false,false]++U⟩ := by rfl

/-- At the final marker, erase nine ones; otherwise erase five, then recur.
    The input has k further markers behind the scanned marker. -/
theorem popAll (k : Nat) (L U : List Bool) :
    run0 table (15*k+19)
      ⟨0,false::(rep mark k++ones 8++false::L),zeros 6++U⟩ =
    some ⟨0,false::L,zeros 10++rep eBlock (k+1)++U⟩ := by
  induction k generalizing U with
  | zero =>
    have J := join0 (pop (ones 8++false::L) U)
      (erase 9 (false::L) ([false,true,true,false,false,false]++U))
    exact J
  | succ k ih =>
    have h0 := pop (rep mark (k+1)++ones 8++false::L) U
    have h1 := erase 5 (false::(rep mark k++ones 8++false::L))
      ([false,true,true,false,false,false]++U)
    have h2 := ih (eBlock++U)
    have J := join0 (join0 h0 h1) h2
    have he : rep eBlock (k+1)++(eBlock++U) = rep eBlock (k+1+1)++U := by
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [show 15*(k+1)+19 = (10+5)+(15*k+19) by omega]
    simpa only [he,List.append_assoc] using J

theorem oddAfter (k : Nat) (L Y : List Bool) :
    run0 table (15*k+10)
      ⟨0,ones 2++rep mark k++ones 8++false::L,ones 4++Y⟩ =
    some ⟨0,false::L,zeros 10++rep eBlock k++ones 4++Y⟩ := by
  cases k with
  | zero => exact erase 10 (false::L) (ones 4++Y)
  | succ k =>
    have h0 := erase 6 (false::(rep mark k++ones 8++false::L)) (ones 4++Y)
    have h1 := popAll k L (ones 4++Y)
    rw [show 15*(k+1)+10 = 6+(15*k+19) by omega]
    have J := join0 h0 h1
    simpa only [List.append_assoc] using! J

theorem evenAfter (k : Nat) (L Y : List Bool) :
    run0 table (13+5*k)
      ⟨0,ones 5++rep (ones 5) k++ones 8++false::L,ones 2++Y⟩ =
    some ⟨0,false::L,zeros 10++rep zBlock k++oBlock++Y⟩ := by
  have h := erase (13+5*k) (false::L) (ones 2++Y)
  have hl : ones (13+5*k)++false::L =
      ones 5++rep (ones 5) k++ones 8++false::L := by
    rw [show 13+5*k=5+5*k+8 by omega]
    simp only [rep_units,rep_add,List.append_assoc]
  have hr : zeros (13+5*k)++(ones 2++Y) =
      zeros 10++rep zBlock k++oBlock++Y := by
    simp only [List.append_assoc]
    change zeros (13+5*k)++(ones 2++Y) =
      zeros 10++(rep (zeros 5) k++(zeros 3++(ones 2++Y)))
    rw [show 13+5*k=10+5*k+3 by omega]
    simp only [rep_units,rep_add,List.append_assoc]
  rw [hl,hr] at h
  exact h

theorem evenRun (n k : Nat) (T Y : List Bool)
    (stop : ∀ X, run0 table 22 (atR 0 (frame++X) T) =
      some ⟨0,ones 5++X,ones 2++Y⟩) :
    run0 table (172+36*n+36*k) (counterFrame n (rep eBlock k++T)) =
      some (counterFrame (n+1) (rep zBlock k++oBlock++Y)) := by
  let L := left (n+1)
  have h0 := leftStage n (rep eBlock k++T)
  have h1 := rightEntry L (rep eBlock k++T)
  have h2 := rightSweepAt frame eBlock (ones 5) 31 eCarry k (ones 8++false::L) T
  have h3 := stop (rep (ones 5) k++ones 8++false::L)
  have h4 := evenAfter k L Y
  rw [show 172+36*n+36*k = (((100+36*n)+37)+31*k)+22+(13+5*k) by omega]
  simp only [List.append_assoc] at h0 h1 h2 h3 h4 ⊢
  exact join0 (join0 (join0 (join0 h0 h1) h2) h3) h4

theorem oddRun (n k : Nat) (T Y : List Bool)
    (stop : ∀ X, run0 table 21 (atR 0 (frame++X) T) =
      some ⟨0,ones 2++X,ones 4++Y⟩) :
    run0 table (168+36*n+24*k) (counterFrame n (rep oBlock k++T)) =
      some (counterFrame (n+1) (rep eBlock k++ones 4++Y)) := by
  let L := left (n+1)
  have h0 := leftStage n (rep oBlock k++T)
  have h1 := rightEntry L (rep oBlock k++T)
  have h2 := rightSweepAt frame oBlock mark 9 oCarry k (ones 8++false::L) T
  have h3 := stop (rep mark k++ones 8++false::L)
  have h4 := oddAfter k L Y
  rw [show 168+36*n+24*k = (((100+36*n)+37)+9*k)+21+(15*k+10) by omega]
  simp only [List.append_assoc] at h0 h1 h2 h3 h4 ⊢
  exact join0 (join0 (join0 (join0 h0 h1) h2) h3) h4

inductive OWord : List Bool → Prop
  | single : OWord oBlock
  | zero {W} : OWord W → OWord (zBlock++W)
  | one {W} : OWord W → OWord (oBlock++W)

inductive EWord : List Bool → Prop
  | last (k : Nat) : EWord (rep eBlock k++ones 4)
  | more (k : Nat) {W} : OWord W → EWord (rep eBlock k++mark++W)

theorem oddPrefix (k : Nat) {W : List Bool} (h : OWord W) :
    OWord (rep zBlock k++W) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simpa only [rep,List.append_assoc] using OWord.zero ih

theorem oddSplit {T : List Bool} (h : OWord T) :
    (∃ k : Nat, T = rep oBlock (k+1)) ∨
    (∃ (k : Nat) (W : List Bool), OWord W ∧ T = rep oBlock k++zBlock++W) := by
  induction h with
  | single => exact Or.inl ⟨0,rfl⟩
  | @zero W h ih => exact Or.inr ⟨0,W,h,rfl⟩
  | @one W h ih =>
    rcases ih with ⟨k,hk⟩ | ⟨k,V,hV,hk⟩
    · exact Or.inl ⟨k+1,by rw [hk]; rfl⟩
    · exact Or.inr ⟨k+1,V,hV,by rw [hk]; simp only [rep,List.append_assoc]⟩

def Inv (z : Z0) : Prop :=
  ∃ (n : Nat) (T : List Bool), z = counterFrame n T ∧ (OWord T ∨ EWord T)

theorem closed (z : Z0) (hz : Inv z) :
    ∃ (t : Nat) (w : Z0), 0 < t ∧ run0 table t z = some w ∧ Inv w := by
  rcases hz with ⟨n,T,rfl,h⟩
  rcases h with ho | he
  · rcases oddSplit ho with ⟨k,rfl⟩ | ⟨k,W,hW,rfl⟩
    · have hrun := oddRun n (k+1) [] [] (by
        intro X
        simpa only [List.append_nil] using oStopLast X)
      refine ⟨168+36*n+24*(k+1), counterFrame (n+1) (rep eBlock (k+1)++ones 4),
        by omega, ?_, ?_⟩
      · simpa only [List.append_nil] using hrun
      · exact ⟨n+1,_,rfl,Or.inr (EWord.last (k+1))⟩
    · have hrun := oddRun n k (zBlock++W) (false::W) (by
        intro X
        exact oStop X (false::W))
      refine ⟨168+36*n+24*k,counterFrame (n+1) (rep eBlock k++mark++W),
        by omega, ?_, ⟨n+1,_,rfl,Or.inr (EWord.more k hW)⟩⟩
      simpa only [List.append_assoc] using! hrun
  · cases he with
    | last k =>
      have hrun := evenRun n k (ones 4) [] (by
        intro X
        simpa only [List.append_nil] using eStopLast X)
      refine ⟨172+36*n+36*k,counterFrame (n+1) (rep zBlock k++oBlock),
        by omega, ?_, ⟨n+1,_,rfl,Or.inl (oddPrefix k OWord.single)⟩⟩
      simpa only [List.append_nil] using hrun
    | @more k W hW =>
      refine ⟨172+36*n+36*k,counterFrame (n+1) (rep zBlock k++oBlock++W),
        by omega, ?_, ?_⟩
      · simpa only [List.append_assoc] using! evenRun n k (mark++W) W (fun X => eStop X W)
      · exact ⟨n+1,_,rfl,Or.inl (by simpa only [List.append_assoc] using! oddPrefix k (OWord.one hW))⟩

theorem entry : run0 table 132 ⟨0,[],[]⟩ = some (counterFrame 0 (ones 4)) := by rfl

theorem arbitrary (k : Nat) :
    ∃ (t : Nat) (z : Z0), k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Inv z := by
  induction k with
  | zero => exact ⟨132,counterFrame 0 (ones 4),by omega,entry,
      ⟨0,ones 4,rfl,Or.inr (EWord.last 0)⟩⟩
  | succ k ih =>
    obtain ⟨t,z,ht,hr,hz⟩ := ih
    obtain ⟨s,w,hs,hw,hi⟩ := closed z hz
    exact ⟨t+s,w,by omega,join0 hr hw,hi⟩

/-- All completions of the literal table are nonhalting in original semantics. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,hr,_⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some w :=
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
end BB6.Agent9Raw55LF1LB2266
