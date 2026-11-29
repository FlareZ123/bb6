import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LB25761
open BB6Coverage BB6Coverage.Agent31Pump

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none

open Lean
macro "w" s:str : term => do
  let bs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else if c == '0' then `(false) else Macro.throwError "expected binary word"
  let bs := bs.toArray
  `([$bs,*])

abbrev U := w "011"
abbrev W (b : Nat) := rep (w "1111") b

theorem rep_pair (P : List Bool) (b : Nat) :
    rep P (2*b+2) = P ++ (P ++ rep (P++P) b) := by
  induction b with
  | zero => simp [rep]
  | succ b ih =>
    rw [show 2*(b+1)+2=(2*b+2)+1+1 by omega]
    rw [rep,rep,ih,rep]
    simp only [List.append_assoc]

theorem rep_commute (P Q : List Bool) (h : P ++ Q = Q ++ P) (n : Nat) :
    rep P n ++ Q = Q ++ rep P n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep, List.append_assoc, ih]
    rw [← List.append_assoc P Q (rep P n), h, List.append_assoc]

theorem W1 (b : Nat) : W b ++ w "1" = w "1" ++ W b :=
  rep_commute _ _ (by rfl) b

theorem W5 (b : Nat) : W b ++ w "11111" = w "11111" ++ W b :=
  rep_commute _ _ (by rfl) b

theorem rightFrame (b : Nat) :
    w "1111" ++ (W b ++ w "1") = w "1" ++ rep (w "11") (2*b+2) := by
  rw [W1,rep_pair]
  rfl

theorem leftFrame (b : Nat) (L : List Bool) :
    w "00" ++ (rep (w "10") (2*b+2) ++ (w "11" ++ L)) =
    w "001010" ++ (rep (w "1010") b ++ (w "11" ++ L)) := by
  rw [rep_pair]
  rfl

theorem turn (b : Nat) (L : List Bool) :
    run0 p 25 ⟨4,w "00" ++ (rep (w "10") (2*b+2) ++ (w "11" ++ L)),w "1"⟩ =
      some ⟨4,w "11" ++ (rep (w "0101") b ++ (w "011" ++ L)),w "1111111"⟩ := by
  rw [leftFrame]
  have h : run0 p 25 ⟨4,w "001010" ++ (rep (w "1010") b ++ (w "11" ++ L)),w "1"⟩ =
      some ⟨4,w "110" ++ (rep (w "1010") b ++ (w "11" ++ L)),w "1111111"⟩ := by rfl
  have hr : w "110" ++ (rep (w "1010") b ++ (w "11" ++ L)) =
      w "11" ++ (rep (w "0101") b ++ (w "011" ++ L)) := by
    have H := rotate false (w "101") b
    change w "0" ++ rep (w "1010") b = rep (w "0101") b ++ w "0" at H
    change w "11" ++ (w "0" ++ (rep (w "1010") b ++ (w "11" ++ L))) = _
    rw [← List.append_assoc (w "0") (rep (w "1010") b) (w "11" ++ L),H]
    simp only [List.append_assoc]
    rfl
  rw [hr] at h
  exact h

theorem half (a b : Nat) (X : List Bool) :
    run0 p (26*a+30*b+48)
      ⟨4,w "01" ++ X,w "111111" ++ (rep U a ++ (W b ++ w "1"))⟩ =
      some ⟨4,w "11" ++ X,w "11" ++ (rep U (a+1) ++ (W b ++ w "11111"))⟩ := by
  have h0 : run0 p (21*a) ⟨4,w "01" ++ X,w "111111" ++ (rep U a ++ (W b ++ w "1"))⟩ =
      some ⟨4,w "01" ++ (rep U a ++ X),w "111111" ++ (W b ++ w "1")⟩ := by
    simpa only [List.append_assoc] using sweepR p 4 (w "01") (w "111111") U U 21
      (by intro L R; rfl) a X (W b ++ w "1")
  have h1 : run0 p 6 ⟨4,w "01" ++ (rep U a ++ X),w "111111" ++ (W b ++ w "1")⟩ =
      some ⟨4,w "00" ++ (w "11" ++ (rep U a ++ X)),w "1" ++ rep (w "11") (2*b+2)⟩ := by
    rw [← rightFrame]
    rfl
  have h2 : run0 p (6*(2*b+2)) ⟨4,w "00" ++ (w "11" ++ (rep U a ++ X)),w "1" ++ rep (w "11") (2*b+2)⟩ =
      some ⟨4,w "00" ++ (rep (w "10") (2*b+2) ++ (w "11" ++ (rep U a ++ X))),w "1"⟩ := by
    simpa only [List.append_assoc,List.append_nil] using sweepR p 4 (w "00") (w "1") (w "11") (w "10") 6
      (by intro L R; rfl) (2*b+2) (w "11" ++ (rep U a ++ X)) []
  have h3 := turn b (rep U a ++ X)
  have h3' : run0 p 25 ⟨4,w "00" ++ (rep (w "10") (2*b+2) ++ (w "11" ++ (rep U a ++ X))),w "1"⟩ =
      some ⟨4,w "11" ++ (rep (w "0101") b ++ (rep U (a+1) ++ X)),w "1111111"⟩ := by
    simpa only [rep,List.append_assoc] using h3
  have h4 : run0 p (18*b) ⟨4,w "11" ++ (rep (w "0101") b ++ (rep U (a+1) ++ X)),w "1111111"⟩ =
      some ⟨4,w "11" ++ (rep U (a+1) ++ X),w "11" ++ (W b ++ w "11111")⟩ := by
    rw [W5]
    change _ = some (⟨4,w "11" ++ (rep U (a+1) ++ X),w "1111111" ++ W b⟩ : Z0)
    simpa only [List.append_assoc,List.append_nil] using sweepL p 4 (w "11") (w "1111111") (w "0101") (w "1111") 18
      (by intro L R; rfl) b (rep U (a+1) ++ X) []
  have h5 : run0 p (5*(a+1)) ⟨4,w "11" ++ (rep U (a+1) ++ X),w "11" ++ (W b ++ w "11111")⟩ =
      some ⟨4,w "11" ++ X,w "11" ++ (rep U (a+1) ++ (W b ++ w "11111"))⟩ := by
    simpa only [List.append_assoc] using sweepL p 4 (w "11") (w "11") U U 5
      (by intro L R; rfl) (a+1) X (W b ++ w "11111")
  have h := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3') h4) h5
  rw [show 21*a+6+6*(2*b+2)+25+18*b+5*(a+1)=26*a+30*b+48 by omega] at h
  exact h

def cfg (n : Nat) : Z0 := ⟨4,w "1",w "111111" ++ (rep U (n+1) ++ (W (2*n+1) ++ w "1"))⟩

theorem entry : run0 p 129 ⟨0,[],[]⟩ = some (cfg 0) := by decide

theorem growth (n : Nat) : run0 p (172*n+295) (cfg n) = some (cfg (n+1)) := by
  have h0 : run0 p 4 (cfg n) =
      some ⟨4,w "01",w "111111" ++ (rep U (n+1) ++ (W (2*n+1) ++ w "1"))⟩ := by rfl
  have h1 := half (n+1) (2*n+1) []
  simp only [List.append_nil] at h1
  have h2 : run0 p 35 ⟨4,w "11",w "11" ++ (rep U (n+1+1) ++ (W (2*n+1) ++ w "11111"))⟩ =
      some ⟨4,w "01" ++ w "01",w "111111" ++ (rep U (n+1) ++ (W (2*n+2) ++ w "1"))⟩ := by
    have h : W (2*n+1) ++ w "11111" = W (2*n+2) ++ w "1" := by
      rw [show 2*n+2=(2*n+1)+1 by omega]
      change W (2*n+1) ++ (w "1111" ++ w "1") = _
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [← h]
    simp only [rep,List.append_assoc]
    rfl
  have h3 := half (n+1) (2*n+2) (w "01")
  have h4 : run0 p 18 ⟨4,w "11" ++ w "01",w "11" ++ (rep U (n+1+1) ++ (W (2*n+2) ++ w "11111"))⟩ =
      some (cfg (n+1)) := by
    have h : W (2*n+2) ++ w "11111" = W (2*n+3) ++ w "1" := by
      rw [show 2*n+3=(2*n+2)+1 by omega]
      change W (2*n+2) ++ (w "1111" ++ w "1") = _
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [h]
    unfold cfg
    rw [show 2*(n+1)+1=2*n+3 by omega]
    rfl
  have h := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  rw [show 4+(26*(n+1)+30*(2*n+1)+48)+35+(26*(n+1)+30*(2*n+2)+48)+18=172*n+295 by omega] at h
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p cfg 129 (fun n => 172*n+295) entry (by intro; omega) growth m hm

#print axioms half
#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent11Raw56.LB25761
