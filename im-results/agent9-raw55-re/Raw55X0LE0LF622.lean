import SweepPumping
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X0LE622
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def w (s : String) : List Bool := s.toList.map (· == '1')
def P := w "10"
def Q := w "01001"
def S := w "01011"
def U := w "10100"
def V := w "01"
def PP := P++P
def QQ := Q++Q
def SS := S++S
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩

theorem rep_pair (W : List Bool) (m : Nat) :
    rep (W++W) m = rep W (2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega]
    simp only [rep,ih,List.append_assoc]

theorem evenBase (m : Nat) :
    w "0" ++ (rep PP m ++ w "101") = rep V (2*m+2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+2=(2*m+2)+2 by omega]
    change V ++ (V ++ (w "0" ++ (rep PP m ++ w "101"))) =
      V ++ (V ++ rep V (2*m+2))
    rw [ih]

theorem oddBase (m : Nat) :
    w "010" ++ (rep PP m ++ w "101") = rep V (2*m+3) := by
  change V ++ (w "0" ++ (rep PP m ++ w "101")) = V ++ rep V (2*m+2)
  rw [evenBase]

theorem prefixSweep (m : Nat) (R : List Bool) :
    run0 table (4+4*m) (A [] (rep PP (m+1) ++ R)) =
      some (A (w "00" ++ (rep PP m ++ w "101")) R) := by
  have h0 : run0 table 4 (A [] (rep PP (m+1) ++ R)) =
      some (A (w "00" ++ w "101") (rep PP m ++ R)) := by rfl
  have h1 := sweepR table 0 (w "00") [] PP PP 4
    (by intro L X; rfl) m (w "101") R
  have h1' : run0 table (4*m)
      (A (w "00" ++ w "101") (rep PP m ++ R)) =
      some (A (w "00" ++ (rep PP m ++ w "101")) R) := by
    simpa only [A,List.nil_append,List.append_assoc] using h1
  exact join0 h0 h1'

theorem bridgeEven (m : Nat) (L : List Bool) :
    run0 table 3 (A (w "00" ++ L) (V ++ rep QQ m)) =
      some (A (w "0011" ++ (w "0" ++ L)) (rep QQ m).tail) := by
  cases m <;> rfl

theorem bridgeOdd (m : Nat) (L : List Bool) :
    run0 table 14 (A (w "00" ++ L) (P ++ (V ++ (Q ++ rep QQ m)))) =
      some (A (w "0011" ++ (S ++ (w "010" ++ L))) (rep QQ m).tail) := by
  cases m <;> rfl

theorem pairStep (m : Nat) (L : List Bool) :
    run0 table 14 (A (w "0011" ++ L) (rep QQ (m+1)).tail) =
      some (A (w "0011" ++ (SS ++ L)) (rep QQ m).tail) := by
  cases m <;> rfl

theorem suffixSweep (m : Nat) (L : List Bool) :
    run0 table (14*m) (A (w "0011" ++ L) (rep QQ m).tail) =
      some (A (w "0011" ++ (rep SS m ++ L)) []) := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    have h := join0 (pairStep m L) (ih (SS++L))
    rw [show 14*(m+1)=14+14*m by omega]
    have hh : rep SS m ++ (SS ++ L) = rep SS (m+1) ++ L := by
      rw [← List.append_assoc,rep_snoc]
      rfl
    simpa only [hh] using h

theorem reverseCore (k : Nat) :
    run0 table (7*k+18)
      (A (w "0011" ++ (rep S k ++ rep V (k+2))) []) =
      some (A [] (rep P (k+3) ++ (V ++ rep Q (k+1)))) := by
  let L := rep V (k+2)
  have h0 : run0 table 6 (A (w "0011" ++ (rep S k ++ L)) []) =
      some (E (w "1" ++ (rep S (k+1) ++ L)) [true]) := by rfl
  have h1 := sweepL table 4 (w "1") [] S U 5
    (by intro X Y; rfl) (k+1) L [true]
  have h1' : run0 table (5*(k+1)) (E (w "1" ++ (rep S (k+1) ++ L)) [true]) =
      some (E (w "1" ++ L) (rep U (k+1) ++ [true])) := by
    simpa only [E,List.nil_append,List.append_assoc] using h1
  have h2 : run0 table 1 (E (w "1" ++ L) (rep U (k+1) ++ [true])) =
      some (E L ([false] ++ (rep U (k+1) ++ [true]))) := by rfl
  have h3 := sweepL table 4 [] [] V P 2 (by intro X Y; rfl)
    (k+2) [] ([false] ++ (rep U (k+1) ++ [true]))
  have h3' : run0 table (2*(k+2)) (E L ([false] ++ (rep U (k+1) ++ [true]))) =
      some (E [] (rep P (k+2) ++ ([false] ++ (rep U (k+1) ++ [true])))) := by
    simpa only [E,L,List.nil_append,List.append_nil,List.append_assoc] using h3
  have h4 : run0 table 2 (E [] (rep P (k+2) ++ ([false] ++ (rep U (k+1) ++ [true])))) =
      some (A [] (rep P (k+3) ++ ([false] ++ (rep U (k+1) ++ [true])))) := by rfl
  have h := join0 (join0 (join0 (join0 h0 h1') h2) h3') h4
  have hr : [true] ++ rep Q (k+1) = rep U (k+1) ++ [true] :=
    rotate true (w "0100") (k+1)
  have hv : V ++ rep Q (k+1) = [false] ++ (rep U (k+1) ++ [true]) := by
    rw [← hr]
    rfl
  rw [hv,show 7*k+18=6+5*(k+1)+1+2*(k+2)+2 by omega]
  exact h

def family (k : Nat) : Z0 := A [] (rep P (k+2) ++ (V ++ rep Q k))

theorem evenForward (m : Nat) :
    run0 table (18*m+7) (family (2*m)) =
      some (A (w "0011" ++ (rep S (2*m) ++ rep V (2*m+2))) []) := by
  let L := rep PP m ++ w "101"
  have h0 := prefixSweep m (V ++ rep QQ m)
  have h1 := bridgeEven m L
  have h2 := suffixSweep m (w "0" ++ L)
  have h := join0 (join0 h0 h1) h2
  have he : rep PP (m+1) = rep P (2*m+2) := by
    rw [PP,rep_pair,show 2*(m+1)=2*m+2 by omega]
  have hq : rep QQ m = rep Q (2*m) := rep_pair Q m
  have hs : rep SS m = rep S (2*m) := rep_pair S m
  have hb : w "0" ++ L = rep V (2*m+2) := evenBase m
  rw [show 18*m+7=4+4*m+3+14*m by omega]
  simpa only [family,he,hq,hs,hb] using h

theorem oddForward (m : Nat) :
    run0 table (18*m+18) (family (2*m+1)) =
      some (A (w "0011" ++ (rep S (2*m+1) ++ rep V (2*m+3))) []) := by
  let L := rep PP m ++ w "101"
  have h0 := prefixSweep m (P ++ (V ++ (Q ++ rep QQ m)))
  have h1 := bridgeOdd m L
  have h2 := suffixSweep m (S ++ (w "010" ++ L))
  have h := join0 (join0 h0 h1) h2
  have hp : rep PP (m+1) ++ P = rep P (2*m+3) := by
    rw [PP,rep_pair,rep_snoc]
    congr 1
    omega
  have hq : Q ++ rep QQ m = rep Q (2*m+1) := by
    rw [QQ,rep_pair]
    rfl
  have hs : rep SS m ++ S = rep S (2*m+1) := by
    rw [SS,rep_pair,rep_snoc]
    rfl
  have hb : w "010" ++ L = rep V (2*m+3) := oddBase m
  rw [show 18*m+18=4+4*m+14+14*m by omega]
  have h' := h
  simp only [← List.append_assoc, hp,hq,hs,hb] at h'
  simpa only [family,List.append_assoc] using h'

theorem evenStep (m : Nat) :
    run0 table (32*m+25) (family (2*m)) = some (family (2*m+1)) := by
  have h := join0 (evenForward m) (reverseCore (2*m))
  rw [show 32*m+25=18*m+7+(7*(2*m)+18) by omega]
  exact h

theorem oddStep (m : Nat) :
    run0 table (32*m+43) (family (2*m+1)) = some (family (2*m+2)) := by
  have h := join0 (oddForward m) (reverseCore (2*m+1))
  rw [show 32*m+43=18*m+18+(7*(2*m+1)+18) by omega]
  exact h

def cost (m : Nat) := 64*m+68
def epochs (m : Nat) := family (2*m)

theorem first : run0 table 11 ⟨0,[],[]⟩ = some (epochs 0) := by rfl

theorem growth (m : Nat) :
    run0 table (cost m) (epochs m) = some (epochs (m+1)) := by
  have h := join0 (evenStep m) (oddStep m)
  unfold cost epochs
  rw [show 2*(m+1)=2*m+2 by omega,
      show 64*m+68=(32*m+25)+(32*m+43) by omega]
  exact h

open BB6Coverage.FAR BB6.Agent13BlankDelay
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table epochs 11 cost first
    (by intro m; unfold cost; omega) growth m hm

#print axioms first
#print axioms reverseCore
#print axioms evenForward
#print axioms oddForward
#print axioms growth
#print axioms never
end BB6.Agent25Raw55X0LE622
