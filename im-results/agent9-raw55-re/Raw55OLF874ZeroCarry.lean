
import Raw55OLF874FlagTurn

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874ZeroCarry
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating
open BB6.Agent9Raw55OLF874Heterogeneous BB6.Agent9Raw55OLF874FlagTurn

def Y : List Bool := [false,true,false,true,false,false,true,false,false,true]
def K0 : List Bool := [false,false,true]

theorem rotateWX (n : Nat) :
    alt ++ rep W n ++ X = rep S (n+1) := by
  calc
    _ = (rep S n ++ alt) ++ X := by rw [rotate_W]
    _ = rep S n ++ S := by rw [List.append_assoc,show alt ++ X = S from rfl]
    _ = rep S (n+1) := rep_snoc S n

def c0 (k m : Nat) := evenRun k ++ rep alt (3*(m+1)) ++ zz
def r0 (k m : Nat) := Y ++ rep S m ++ rep alt k ++ Z3

/-- Positive residue-zero alternating clusters transfer into a one-bit
    left frame and a right carry. This is not the neutral `10` frame. -/
theorem left0 (k m : Nat) (L R : List Bool) :
    run0 table (2*k+75+60*m) (B ([true,false] ++ c0 k m ++ L) R) =
      some (B (true::L) (r0 k m ++ R)) := by
  have h1 := enter_reduced k (rep alt (3*(m+1)) ++ zz ++ L) R
  cases m with
  | zero =>
    have h2 := reduced_small3 L (rep alt k ++ Z3 ++ R)
    have h := join0 h1 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
    rw [show 2*k+7+68=2*k+75+60*0 by omega] at h
    simpa only [c0,r0,Y,rep,List.nil_append,List.append_assoc,List.cons_append] using h
  | succ m =>
    have h2 := reduced1 m L (rep alt k ++ Z3 ++ R)
    have hh : rep alt 5 ++ rep triple m ++ alt = rep alt (3*(m+1+1)) := by
      calc
        _ = rep alt 5 ++ rep alt (3*m) ++ rep alt 1 := by rw [rep_triple]; rfl
        _ = rep alt (5+3*m+1) := by rw [← rep_add,← rep_add]
        _ = _ := by congr 1; omega
    rw [List.append_assoc [true] (rep alt 5) (rep triple m),
      List.append_assoc [true] (rep alt 5 ++ rep triple m) alt, hh] at h2
    have h := join0 h1 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
    rw [show 2*k+7+(128+60*m)=2*k+75+60*(m+1) by omega] at h
    have he : Y1 ++ rep W m ++ X = Y ++ rep S (m+1) := by
      rw [show Y1 = Y ++ alt from rfl]
      simp only [List.append_assoc]
      rw [← List.append_assoc alt (rep W m),rotateWX]
    have he' : Y1 ++ rep W m ++ X ++ (rep alt k ++ Z3 ++ R) = r0 k (m+1) ++ R := by
      rw [he]
      simp only [r0,List.append_assoc]
    simp only [List.append_assoc] at he'
    simpa only [c0,List.append_assoc,he'] using h

/-- The B0 turn through a positive alternating right run followed by 001. -/
theorem bounce (n : Nat) (L R : List Bool) :
    run0 table (9+2*n) (B (false::L) (alt ++ rep alt n ++ K0 ++ R)) =
      some (B ([true,true,true,false] ++ rep revAlt n ++ [false,true] ++ L) R) := by
  have h1 : run0 table 2 (B (false::L) (alt ++ rep alt n ++ K0 ++ R)) =
      some (D (true::[false,true] ++ L) (rep alt n ++ K0 ++ R)) := by rfl
  have h2 := right_pairs n ([false,true]++L) (K0++R)
  have h3 : run0 table 7 (D (true::(rep revAlt n ++ [false,true] ++ L)) (K0++R)) =
      some (B ([true,true,true,false] ++ rep revAlt n ++ [false,true] ++ L) R) := by
    simp only [List.append_assoc]
    rfl
  have h12 := join0 h1 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
  have h := join0 h12 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
  rw [show 2+2*n+7=9+2*n by omega] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

def suffix (even : Bool) : List Bool :=
  if even then [false,false,true,true,true] else [false,false,true,false]

def inRun (even : Bool) (n : Nat) : List Bool :=
  rep pair (n+1) ++ (if even then [true,false,false] else [false,false])

def feedCost (even : Bool) (n : Nat) : Nat := 4*n + if even then 23 else 17

theorem splitY (n : Nat) (R : List Bool) :
    rep alt (n+1) ++ Y ++ R = alt ++ rep alt (n+2) ++ K0 ++ K0 ++ R := by
  rw [show Y = rep alt 2 ++ K0 ++ K0 from rfl]
  simp only [List.append_assoc]
  rw [← List.append_assoc (rep alt (n+1)) (rep alt 2),← rep_add]
  rw [show n+1+2=n+2+1 by omega,rep]
  simp only [List.append_assoc]

theorem feed (even : Bool) (n : Nat) (L R : List Bool) :
    run0 table (feedCost even n) (B (inRun even n ++ L) (Y ++ R)) =
      some (B ([true] ++ rep alt (n+2) ++ suffix even ++ L) (alt ++ K0 ++ R)) := by
  cases even
  · have h1 := left_pairs (n+1) ([false,false]++L) (Y++R)
    have h2 := bounce (n+2) (false::L) (K0++R)
    have h2' : run0 table (9+2*(n+2)) (B ([false,false]++L) (rep alt (n+1) ++ Y ++ R)) =
      some (B ([true,true,true,false] ++ rep revAlt (n+2) ++ [false,true,false] ++ L) (K0++R)) := by
      rw [splitY]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2
    have h3 : run0 table 2 (B ([true,true,true,false] ++ rep revAlt (n+2) ++ [false,true,false] ++ L) (K0++R)) =
      some (B ([true,false] ++ rep revAlt (n+2) ++ [false,true,false] ++ L) (alt++K0++R)) := by
      simp only [List.append_assoc]
      rfl
    have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2')) h3
    have he : [true,false] ++ rep revAlt (n+2) ++ [false,true,false] ++ L =
        [true] ++ rep alt (n+2) ++ suffix false ++ L := by
      calc
        _ = [true] ++ ([false] ++ rep revAlt (n+2)) ++ [false,true,false] ++ L := by
          simp only [List.append_assoc]; rfl
        _ = _ := by rw [rotate_alt]; simp only [suffix,List.append_assoc]; rfl
    rw [he,show 2*(n+1)+(9+2*(n+2))+2=feedCost false n by simp [feedCost]; omega] at h
    simpa [inRun,List.append_assoc] using h
  · have h1 := left_pairs (n+1) ([true,false,false]++L) (Y++R)
    have h2 : run0 table 6 (B ([true,false,false]++L) (rep alt (n+1) ++ Y ++ R)) =
      some (B ([false,true,true]++L) (rep alt (n+1) ++ Y ++ R)) := by rfl
    have h3 := bounce (n+2) ([true,true]++L) (K0++R)
    have h3' : run0 table (9+2*(n+2)) (B ([false,true,true]++L) (rep alt (n+1) ++ Y ++ R)) =
      some (B ([true,true,true,false] ++ rep revAlt (n+2) ++ [false,true,true,true] ++ L) (K0++R)) := by
      rw [splitY]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3
    have h4 : run0 table 2 (B ([true,true,true,false] ++ rep revAlt (n+2) ++ [false,true,true,true] ++ L) (K0++R)) =
      some (B ([true,false] ++ rep revAlt (n+2) ++ [false,true,true,true] ++ L) (alt++K0++R)) := by
      simp only [List.append_assoc]
      rfl
    have h := join0 (join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3') h4
    have he : [true,false] ++ rep revAlt (n+2) ++ [false,true,true,true] ++ L =
        [true] ++ rep alt (n+2) ++ suffix true ++ L := by
      calc
        _ = [true] ++ ([false] ++ rep revAlt (n+2)) ++ [false,true,true,true] ++ L := by
          simp only [List.append_assoc]; rfl
        _ = _ := by rw [rotate_alt]; simp only [suffix,List.append_assoc]; rfl
    rw [he,show 2*(n+1)+6+(9+2*(n+2))+2=feedCost true n by simp [feedCost]; omega] at h
    simpa [inRun,List.append_assoc] using h

inductive Phase where
  | p0 | p1 | p2
  deriving DecidableEq

def Phase.idx : Phase → Nat
  | .p0 => 0
  | .p1 => 1
  | .p2 => 2

def baseCost : Bool → Phase → Nat
  | false,.p0 => 95
  | false,.p1 => 147
  | false,.p2 => 81
  | true,.p0 => 64
  | true,.p1 => 72
  | true,.p2 => 72

def outState : Bool → Phase → Fin 6
  | false,.p2 => 5
  | _,_ => 1

def outPrefix : Bool → Phase → List Bool
  | false,.p0 => [false,false,false,false,true,false,false,true,false,false,true]
  | false,.p1 => [false,true,false,true,false,false,true,false,false,true,false,false,true]
  | false,.p2 => [true,false,true,false,false,true,false,false,false,false,false,true,false,false,true]
  | true,.p0 => [false,true,false,true,false,true,false,false,true,false,false,true]
  | true,.p1 => [false,true,false,true,false,true,false,true,false,false,true,false,false,true]
  | true,.p2 => [false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true]

theorem small (even : Bool) (d : Phase) (L R : List Bool) :
    run0 table (baseCost even d) (B ([true] ++ rep alt (2+d.idx) ++ suffix even ++ L) (alt++K0++R)) =
      some ⟨outState even d,L,outPrefix even d ++ K0 ++ R⟩ := by
  cases even <;> cases d <;> rfl

theorem finish (even : Bool) (d : Phase) (L R : List Bool) :
    run0 table (baseCost even d - 5) (B (pair ++ rep alt d.idx ++ suffix even ++ L) (U++R)) =
      some ⟨outState even d,L,outPrefix even d ++ alt ++ R⟩ := by
  cases even <;> cases d <;> rfl

theorem follower (even : Bool) (d : Phase) (t : Nat) (L R : List Bool) :
    run0 table (baseCost even d+60*t)
      (B ([true] ++ rep alt (2+3*t+d.idx) ++ suffix even ++ L) (alt++K0++R)) =
      some ⟨outState even d,L,outPrefix even d ++ rep S t ++ K0 ++ R⟩ := by
  cases t with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,rep,List.nil_append,List.append_assoc] using small even d L R
  | succ t =>
    have h1 := start65 (rep triple t ++ rep alt d.idx ++ suffix even ++ L) (K0++R)
    have h2 := pump t (rep alt d.idx ++ suffix even ++ L) (X++K0++R)
    have h3 := finish even d L (rep W t ++ X ++ K0 ++ R)
    have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2))
      (by simpa only [List.append_assoc] using h3)
    have he : rep alt 5 ++ rep triple t ++ rep alt d.idx = rep alt (2+3*(t+1)+d.idx) := by
      rw [rep_triple,← rep_add,← rep_add]
      congr 1
      omega
    have hcost : 65+60*t+(baseCost even d-5)=baseCost even d+60*(t+1) := by
      cases even <;> cases d <;> simp [baseCost] <;> omega
    have hleft : [true] ++ rep alt 5 ++ (rep triple t ++ rep alt d.idx ++ suffix even ++ L) =
        [true] ++ rep alt (2+3*(t+1)+d.idx) ++ suffix even ++ L := by
      rw [← he]
      simp only [List.append_assoc]
    have hright : outPrefix even d ++ alt ++ (rep W t ++ X ++ K0 ++ R) =
        outPrefix even d ++ rep S (t+1) ++ K0 ++ R := by
      rw [← rotateWX]
      simp only [List.append_assoc]
    simp only [List.append_assoc] at hright
    rw [hcost,hleft,hright] at h
    simpa only [List.append_assoc] using h

/-- `1 C(a,0)` with a = 6t+2d+1 (odd) or 6t+2d+2 (even)
    is consumed into a finite carry prefix, followed by S^t and 001.
    The suffix L and the right suffix R are both arbitrary. -/
theorem consume (even : Bool) (d : Phase) (t : Nat) (L R : List Bool) :
    run0 table (feedCost even d.idx+baseCost even d+72*t)
      (B (inRun even (3*t+d.idx) ++ L) (Y++R)) =
      some ⟨outState even d,L,outPrefix even d ++ rep S t ++ K0 ++ R⟩ := by
  have h1 := feed even (3*t+d.idx) L R
  have h2 := follower even d t L R
  have h := join0 h1 (by simpa only [Nat.add_comm (3*t+d.idx) 2,Nat.add_assoc] using h2)
  have hc : feedCost even (3*t+d.idx)+(baseCost even d+60*t) =
      feedCost even d.idx+baseCost even d+72*t := by
    simp only [feedCost]
    omega
  rw [hc] at h
  exact h

/-- Compose the residue-zero transfer with the next zero-tail cluster.
    This carries an unbounded previous packet stream through all six cases. -/
theorem cascade (k m t : Nat) (even : Bool) (d : Phase) (L R : List Bool) :
    run0 table (2*k+75+60*m+feedCost even d.idx+baseCost even d+72*t)
      (B ([true,false] ++ c0 k m ++ (inRun even (3*t+d.idx)).tail ++ L) R) =
      some ⟨outState even d,L,outPrefix even d ++ rep S t ++ K0 ++ rep S m ++ rep alt k ++ Z3 ++ R⟩ := by
  have h1 := left0 k m ((inRun even (3*t+d.idx)).tail ++ L) R
  have h2 := consume even d t L (rep S m ++ rep alt k ++ Z3 ++ R)
  have he : true::(inRun even (3*t+d.idx)).tail = inRun even (3*t+d.idx) := by
    rfl
  have hh : true::((inRun even (3*t+d.idx)).tail ++ L) = inRun even (3*t+d.idx) ++ L := by
    rw [← List.cons_append,he]
  rw [hh] at h1
  have h1' : run0 table (2*k+75+60*m) (B ([true,false] ++ c0 k m ++ (inRun even (3*t+d.idx)).tail ++ L) R) =
      some (B (inRun even (3*t+d.idx) ++ L) (Y ++ (rep S m ++ rep alt k ++ Z3 ++ R))) := by
    simpa only [r0,List.append_assoc] using h1
  have h := join0 h1' h2
  rw [show 2*k+75+60*m+(feedCost even d.idx+baseCost even d+72*t)=
    2*k+75+60*m+feedCost even d.idx+baseCost even d+72*t by omega] at h
  simpa only [List.append_assoc] using h

#print axioms left0
#print axioms consume
#print axioms cascade

end BB6.Agent9Raw55OLF874ZeroCarry
