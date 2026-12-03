import Raw55OLF874Heterogeneous

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874FlagTurn
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating
open BB6.Agent9Raw55OLF874Heterogeneous

def S : List Bool := [false,true,true,false,false,true]
def TS : List Bool := [false,true,true,true,true,false]
def small2 : List Bool := [false,true,false,false,true,false,false,true]
def K : List Bool := [false,false,false,false,true,false,false,true,false,false,true]

theorem rotate_W (m : Nat) : alt ++ rep W m = rep S m ++ alt := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change alt ++ (W ++ rep W m) = (S ++ rep S m) ++ alt
    calc
      _ = S ++ (alt ++ rep W m) := by rfl
      _ = _ := by rw [ih]; simp only [List.append_assoc]

theorem join_W (m : Nat) :
    Y0 ++ rep W m ++ X = small2 ++ rep S (m+1) := by
  calc
    _ = small2 ++ (alt ++ rep W m) ++ X := by
      rw [show Y0 = small2 ++ alt from rfl]
      simp only [List.append_assoc]
    _ = _ := by
      rw [rotate_W]
      simp only [List.append_assoc,← List.append_assoc alt X]
      rw [show alt++X=S from rfl,rep_snoc S m]
      rfl

def c2 (k m : Nat) := evenRun k ++ rep alt (3*m+2) ++ zz
def r2 (k m : Nat) := small2 ++ rep S m ++ rep alt k ++ Z3

theorem left2 (k m : Nat) (L R : List Bool) :
    run0 table (2*k+67+60*m) (B ([true,false] ++ c2 k m ++ L) R) =
      some (B (true::L) (r2 k m ++ R)) := by
  have h1 := enter_reduced k (rep alt (3*m+2) ++ zz ++ L) R
  cases m with
  | zero =>
    have h2 := reduced_small2 L (rep alt k ++ Z3 ++ R)
    have h := join0 h1 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
    rw [show 2*k+7+60=2*k+67+60*0 by omega] at h
    simpa only [c2,r2,small2,rep,List.nil_append,List.append_assoc,List.cons_append] using h
  | succ m =>
    have h2 := reduced0 m L (rep alt k ++ Z3 ++ R)
    have hh : rep alt 5 ++ rep triple m = rep alt (3*(m+1)+2) := by
      rw [rep_triple,← rep_add]
      congr 1
      omega
    rw [List.append_assoc [true] (rep alt 5) (rep triple m),hh] at h2
    have h := join0 h1 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
    rw [show 2*k+7+(120+60*m)=2*k+67+60*(m+1) by omega] at h
    have he : Y0 ++ rep W m ++ X ++ (rep alt k ++ Z3 ++ R) = r2 k (m+1) ++ R := by
      rw [join_W]
      simp only [r2,List.append_assoc]
    simp only [List.append_assoc] at he
    simpa only [c2,List.append_assoc,he] using h

theorem flag35 (L R : List Bool) :
    run0 table 35 (B ([true,true,false] ++ L) (small2 ++ R)) =
      some (B L (K ++ R)) := by rfl

theorem K43 (L R : List Bool) :
    run0 table 43 (D (true::L) (K ++ R)) =
      some (D (true::([false] ++ nine ++ [false] ++ L)) R) := by rfl

theorem turn_even (s : Nat) (L R : List Bool) :
    run0 table (47+4*s) (B (rep pair (s+1) ++ [false] ++ L) (K ++ R)) =
      some (D (true::([false] ++ nine ++ rep alt s ++ [false,false,true] ++ L)) R) := by
  have h1 := left_pairs (s+1) (false::L) (K++R)
  have h2 : run0 table 2 (B (false::L) (alt ++ rep alt s ++ K ++ R)) =
      some (D (true::[false,true]++L) (rep alt s ++ K ++ R)) := by
    simp only [alt,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have h3 := right_pairs s ([false,true]++L) (K++R)
  have h4 := K43 (rep revAlt s ++ [false,true] ++ L) R
  have h12 := join0 h1 (by simpa only [rep,List.append_assoc] using h2)
  have h123 := join0 h12 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
  have h := join0 h123 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h4)
  rw [show 2*(s+1)+2+2*s+43=47+4*s by omega] at h
  have hh : [false] ++ nine ++ [false] ++ (rep revAlt s ++ [false,true] ++ L) =
      [false] ++ nine ++ rep alt s ++ [false,false,true] ++ L := by
    simp only [List.append_assoc]
    rw [← List.append_assoc [false] (rep revAlt s),rotate_alt]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hh
  simpa only [List.append_assoc,List.cons_append,List.nil_append,hh] using h

theorem turn_odd (s : Nat) (L R : List Bool) :
    run0 table (53+4*s) (B (rep pair (s+1) ++ [true,false,false] ++ L) (K ++ R)) =
      some (D (true::([false] ++ nine ++ rep alt s ++ [false,false,true,true,true] ++ L)) R) := by
  have h1 := left_pairs (s+1) ([true,false,false]++L) (K++R)
  have h2 : run0 table 8 (B ([true,false,false]++L) (alt ++ rep alt s ++ K ++ R)) =
      some (D (true::[false,true,true,true]++L) (rep alt s ++ K ++ R)) := by
    simp only [alt,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have h3 := right_pairs s ([false,true,true,true]++L) (K++R)
  have h4 := K43 (rep revAlt s ++ [false,true,true,true] ++ L) R
  have h12 := join0 h1 (by simpa only [rep,List.append_assoc] using h2)
  have h123 := join0 h12 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
  have h := join0 h123 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h4)
  rw [show 2*(s+1)+8+2*s+43=53+4*s by omega] at h
  have hh : [false] ++ nine ++ [false] ++ (rep revAlt s ++ [false,true,true,true] ++ L) =
      [false] ++ nine ++ rep alt s ++ [false,false,true,true,true] ++ L := by
    simp only [List.append_assoc]
    rw [← List.append_assoc [false] (rep revAlt s),rotate_alt]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hh
  simpa only [List.append_assoc,List.cons_append,List.nil_append,hh] using h

theorem right_S8 (L R : List Bool) :
    run0 table 8 (D (true::L) (S ++ R)) =
      some (D (true::(TS ++ L)) R) := by rfl

theorem finishS (k m : Nat) (L R : List Bool) :
    run0 table (8*m+2*k+7) (D (true::L) (rep S m ++ rep alt k ++ Z3 ++ R)) =
      some (B (false::([true,true,false] ++ rep revAlt k ++ rep TS m ++ L)) R) := by
  have h1 := sweepR table 3 [true] [] S TS 8
    (by intro L R; simpa only [D,List.nil_append,List.cons_append,List.nil_append] using right_S8 L R)
    m L (rep alt k ++ Z3 ++ R)
  have h2 := right_pairs k (rep TS m ++ L) (Z3++R)
  have h3 := right_finish (rep revAlt k ++ rep TS m ++ L) R
  have h12 := join0 h1 (by simpa only [D,List.nil_append,List.cons_append,List.append_assoc] using h2)
  have h := join0 h12 (by simpa only [D,Z3,List.append_assoc] using h3)
  simpa only [D,B,List.nil_append,List.cons_append,List.append_assoc] using h

def tailEven (s : Nat) := [false] ++ nine ++ rep alt s ++ [false,false,true]
def tailOdd (s : Nat) := [false] ++ nine ++ rep alt s ++ [false,false,true,true,true]
def flagInEven (s : Nat) := [true,false] ++ rep pair (s+1) ++ [false]
def flagInOdd (s : Nat) := [true,false] ++ rep pair (s+1) ++ [true,false,false]
def flagOut (k m : Nat) := [true,true,false] ++ rep revAlt k ++ rep TS m

theorem coreEven (k m s : Nat) (L R : List Bool) :
    run0 table (4*k+156+68*m+4*s) (B ([true,false] ++ c2 k m ++ flagInEven s ++ L) R) =
      some (B (false::(flagOut k m ++ tailEven s ++ L)) R) := by
  have h1 := left2 k m (flagInEven s ++ L) R
  have h2 := flag35 (rep pair (s+1) ++ [false] ++ L) (rep S m ++ rep alt k ++ Z3 ++ R)
  have h3 := turn_even s L (rep S m ++ rep alt k ++ Z3 ++ R)
  have h4 := finishS k m (tailEven s ++ L) R
  have h12 := join0 h1 (by simpa only [flagInEven,r2,List.append_assoc,List.cons_append,List.nil_append] using h2)
  have h123 := join0 h12 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
  have h := join0 h123 (by simpa only [tailEven,List.append_assoc,List.cons_append,List.nil_append] using h4)
  rw [show 2*k+67+60*m+35+(47+4*s)+(8*m+2*k+7)=4*k+156+68*m+4*s by omega] at h
  simpa only [flagOut,tailEven,List.append_assoc,List.cons_append,List.nil_append] using h

theorem coreOdd (k m s : Nat) (L R : List Bool) :
    run0 table (4*k+162+68*m+4*s) (B ([true,false] ++ c2 k m ++ flagInOdd s ++ L) R) =
      some (B (false::(flagOut k m ++ tailOdd s ++ L)) R) := by
  have h1 := left2 k m (flagInOdd s ++ L) R
  have h2 := flag35 (rep pair (s+1) ++ [true,false,false] ++ L) (rep S m ++ rep alt k ++ Z3 ++ R)
  have h3 := turn_odd s L (rep S m ++ rep alt k ++ Z3 ++ R)
  have h4 := finishS k m (tailOdd s ++ L) R
  have h12 := join0 h1 (by simpa only [flagInOdd,r2,List.append_assoc,List.cons_append,List.nil_append] using h2)
  have h123 := join0 h12 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
  have h := join0 h123 (by simpa only [tailOdd,List.append_assoc,List.cons_append,List.nil_append] using h4)
  rw [show 2*k+67+60*m+35+(53+4*s)+(8*m+2*k+7)=4*k+162+68*m+4*s by omega] at h
  simpa only [flagOut,tailOdd,List.append_assoc,List.cons_append,List.nil_append] using h

#print axioms left2
#print axioms coreEven
#print axioms coreOdd

end BB6.Agent9Raw55OLF874FlagTurn
