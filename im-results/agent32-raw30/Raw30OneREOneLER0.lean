import Raw30OneREOneLER0Low3
import Raw30OneREOneLER0Low5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREOneLER0
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none
def ones := rep [true]
def S (a : Bool) (n m : Nat) : Z0 :=
  ⟨4,(if a then [false] else []) ++ (ones n ++ (false::ones m)),[]⟩
theorem cat (n k : Nat) : ones (n+k) = ones n ++ ones k := by
  induction n with
  | zero => simp [ones,rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega,show ones (n+k+1)=true::ones (n+k) from rfl,ih]
    rfl
theorem ls (n : Nat) (L R : List Bool) :
    run0 table n ⟨0,ones n ++ L,R⟩ = some ⟨0,L,ones n ++ R⟩ := by
  simpa only [ones,Nat.one_mul,List.nil_append] using
    sweepL table 0 [] [] [true] [true] 1 (by intro L R; rfl) n L R
theorem rs (n : Nat) (L R : List Bool) :
    run0 table (3*n) ⟨2,false::L,ones n ++ R⟩ =
      some ⟨2,false::(ones n ++ L),R⟩ := by
  simpa only [ones,List.nil_append,List.cons_append] using
    sweepR table 2 [false] [] [true] [true] 3 (by intro L R; rfl) n L R

-- General n>=6 rules; all operations leave arbitrary X untouched.
theorem init0 (k : Nat) (X : List Bool) :
    run0 table 1 ⟨4,ones (k+6) ++ false::X,[]⟩ =
      some ⟨0,ones (k+5) ++ false::X,[false]⟩ := rfl
theorem init1 (k : Nat) (X : List Bool) :
    run0 table 2 ⟨4,false::(ones (k+6) ++ false::X),[]⟩ =
      some ⟨0,ones (k+5) ++ false::X,[false,true]⟩ := rfl
theorem middle (X Y : List Bool) :
    run0 table 17 ⟨0,false::X,[true,true,true,true,true] ++ Y⟩ =
      some ⟨2,[false,true,true,false,true,true] ++ X,Y⟩ := rfl
theorem finish0 (L : List Bool) :
    run0 table 4 ⟨2,false::L,[false]⟩ =
      some ⟨4,false::true::true::L,[]⟩ := rfl
theorem finish1 (L : List Bool) :
    run0 table 4 ⟨2,false::L,[false,true]⟩ =
      some ⟨4,true::true::true::L,[]⟩ := rfl
theorem high0 (k : Nat) (X : List Bool) :
    run0 table (4*k+27) ⟨4,ones (k+6) ++ false::X,[]⟩ =
      some ⟨4,false::(ones (k+4) ++ false::true::true::X),[]⟩ := by
  have H := join0 (join0 (join0 (join0 (init0 k X)
      (ls (k+5) (false::X) [false]))
      (middle X (ones k ++ [false])))
      (rs k ([true,true,false,true,true] ++ X) [false]))
      (finish0 (ones k ++ ([true,true,false,true,true] ++ X)))
  rw [show 4*k+27=1+(k+5)+17+3*k+4 by omega]
  have he : ones (k+4) ++ false::true::true::X =
      true::true::(ones k ++ ([true,true,false,true,true] ++ X)) := by
    change true::true::(ones (k+2) ++ false::true::true::X) = _
    rw [cat k 2]
    simp only [List.append_assoc]
    rfl
  rw [he]
  exact H
theorem high1 (k : Nat) (X : List Bool) :
    run0 table (4*k+28) ⟨4,false::(ones (k+6) ++ false::X),[]⟩ =
      some ⟨4,ones (k+5) ++ false::true::true::X,[]⟩ := by
  have H := join0 (join0 (join0 (join0 (init1 k X)
      (ls (k+5) (false::X) [false,true]))
      (middle X (ones k ++ [false,true])))
      (rs k ([true,true,false,true,true] ++ X) [false,true]))
      (finish1 (ones k ++ ([true,true,false,true,true] ++ X)))
  rw [show 4*k+28=2+(k+5)+17+3*k+4 by omega]
  have he : ones (k+5) ++ false::true::true::X =
      true::true::true::(ones k ++ ([true,true,false,true,true] ++ X)) := by
    change true::true::true::(ones (k+2) ++ false::true::true::X) = _
    rw [cat k 2]
    simp only [List.append_assoc]
    rfl
  rw [he]
  exact H
theorem small0 (m : Nat) :
    run0 table 12 (S false 5 m) = some (S true 3 (m+1)) := rfl
theorem small1 (m : Nat) :
    run0 table 18 (S true 4 m) = some (S true 5 (m+1)) := rfl
theorem highS0 (k m : Nat) :
    run0 table (4*k+27) (S false (k+6) m) = some (S true (k+4) (m+2)) := by
  exact high0 k (ones m)
theorem highS1 (k m : Nat) :
    run0 table (4*k+28) (S true (k+6) m) = some (S false (k+5) (m+2)) := by
  exact high1 k (ones m)
theorem low3 (m : Nat) :
    run0 table (16*m+142) (S true 3 (m+8)) = some (S false (m+5) 8) := by
  have h := BB6.Agent32Raw30OneREOneLER0Low3.advance m
  have hs : BB6.Agent32Raw30OneREOneLER0Low3.start.eval m = S true 3 (m+8) := by
    simp [BB6.Agent32Raw30OneREOneLER0Low3.start,Auto.PZ.eval,Auto.Word.eval,S,ones,rep]
  have he : BB6.Agent32Raw30OneREOneLER0Low3.finish.eval m = S false (m+5) 8 := by
    simp [BB6.Agent32Raw30OneREOneLER0Low3.finish,Auto.PZ.eval,Auto.Word.eval,S,ones,rep]
  rw [hs,he] at h
  exact h
theorem low5 (m : Nat) :
    run0 table (20*m+198) (S true 5 (m+8)) = some (S false (m+5) 10) := by
  have h := BB6.Agent32Raw30OneREOneLER0Low5.advance m
  have hs : BB6.Agent32Raw30OneREOneLER0Low5.start.eval m = S true 5 (m+8) := by
    simp [BB6.Agent32Raw30OneREOneLER0Low5.start,Auto.PZ.eval,Auto.Word.eval,S,ones,rep]
  have he : BB6.Agent32Raw30OneREOneLER0Low5.finish.eval m = S false (m+5) 10 := by
    simp [BB6.Agent32Raw30OneREOneLER0Low5.finish,Auto.PZ.eval,Auto.Word.eval,S,ones,rep]
  rw [hs,he] at h
  exact h

inductive Shape : Z0 → Prop
  | s0 (k m : Nat) : Shape (S false (k+5) (m+8))
  | s1 (k m : Nat) : Shape (S true (k+3) (m+8))

theorem next {z : Z0} (hz : Shape z) :
    ∃ t z', 0<t ∧ run0 table t z = some z' ∧ Shape z' := by
  cases hz with
  | s0 k m =>
    cases k with
    | zero => exact ⟨12,_,by decide,small0 (m+8),Shape.s1 0 (m+1)⟩
    | succ k => exact ⟨_,_,by omega,highS0 k (m+8),Shape.s1 (k+1) (m+2)⟩
  | s1 k m =>
    cases k with
    | zero => exact ⟨_,_,by omega,low3 m,Shape.s0 m 0⟩
    | succ k =>
      cases k with
      | zero => exact ⟨18,_,by decide,small1 (m+8),Shape.s1 2 (m+1)⟩
      | succ k =>
        cases k with
        | zero => exact ⟨_,_,by omega,low5 m,Shape.s0 m 2⟩
        | succ k => exact ⟨_,_,by omega,highS1 k (m+8),Shape.s0 k (m+2)⟩

def w (s : String) : List Bool := s.toList.map (· == '1')
theorem seed0 : run0 table 40 ⟨0,w "",w ""⟩ = some ⟨0,w "1011",w "1011"⟩ := rfl
theorem seed40 : run0 table 40 ⟨0,w "1011",w "1011"⟩ = some ⟨3,w "101111101",w "11"⟩ := rfl
theorem seed80 : run0 table 40 ⟨3,w "101111101",w "11"⟩ = some ⟨2,w "0110111",w "111101"⟩ := rfl
theorem seed120 : run0 table 40 ⟨2,w "0110111",w "111101"⟩ = some ⟨0,w "0011111",w "001110"⟩ := rfl
theorem seed160 : run0 table 40 ⟨0,w "0011111",w "001110"⟩ = some ⟨2,w "01101111111",w "101"⟩ := rfl
theorem seed200 : run0 table 40 ⟨2,w "01101111111",w "101"⟩ = some ⟨1,w "11111111111",w "1101"⟩ := rfl
theorem seed240 : run0 table 40 ⟨1,w "11111111111",w "1101"⟩ = some ⟨0,w "1111111",w "1111011111"⟩ := rfl
theorem seed280 : run0 table 40 ⟨0,w "1111111",w "1111011111"⟩ = some ⟨3,w "101111111011",w "011111"⟩ := rfl
theorem seed320 : run0 table 40 ⟨3,w "101111111011",w "011111"⟩ = some ⟨2,w "0111101111",w "11101111"⟩ := rfl
theorem seed360 : run0 table 40 ⟨2,w "0111101111",w "11101111"⟩ = some ⟨2,w "0110111111",w "11110111"⟩ := rfl
theorem seed400 : run0 table 40 ⟨2,w "0110111111",w "11110111"⟩ = some ⟨0,w "0011111111",w "00111011"⟩ := rfl
theorem seed440 : run0 table 40 ⟨0,w "0011111111",w "00111011"⟩ = some ⟨2,w "01101111111111",w "1101"⟩ := rfl
theorem seed480 : run0 table 10 ⟨2,w "01101111111111",w "1101"⟩ = some ⟨4,w "111111101111111111",w ""⟩ := rfl
theorem seed : run0 table 490 ⟨0,[],[]⟩ = some (S false 7 10) := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 seed0 seed40) seed80) seed120) seed160) seed200) seed240) seed280) seed320) seed360) seed400) seed440) seed480)
theorem prefixes (n : Nat) :
    ∃ t z, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Shape z := by
  induction n with
  | zero => exact ⟨490,_,by omega,seed,Shape.s0 2 2⟩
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
end BB6.Agent32Raw30OneREOneLER0
