import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREOneLAPeriodThree
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def w (s : String) : List Bool := s.toList.map (· == '1')
def P := w "001"
def Q := w "110"
def W := w "111010"
def T1 := w "11101"
def T2 := w "1110111"
def A (pre : String) (k : Nat) (R : List Bool) : Z0 := ⟨0,w pre ++ rep P k,R⟩
def S := A "01"
def A2 (k : Nat) := A "011" k [true]
def A4 (k : Nat) := A "01111" k [true]
def B (k : Nat) (R : List Bool) : Z0 := ⟨1,true::rep P k,R⟩
def C (k : Nat) (R : List Bool) : Z0 := ⟨1,false::rep P k,R⟩

def Reach (a b : Z0) : Prop := ∃ k, run0 table k a = some b
def Positive (a b : Z0) : Prop := ∃ k, 0 < k ∧ run0 table k a = some b
theorem reach {a b k} (h : run0 table k a = some b) : Reach a b := ⟨k,h⟩
theorem pos {a b k} (h : run0 table k a = some b) (hk : 0 < k) : Positive a b := ⟨k,hk,h⟩
theorem join {a b c} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨n+m,join0 hn hm⟩
theorem pj {a b c} (h : Positive a b) (g : Reach b c) : Positive a c := by
  obtain ⟨n,hn,hr⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨n+m,by omega,join0 hr hm⟩
theorem refl (a : Z0) : Reach a a := reach (k:=0) rfl

theorem pushRep (V : List Bool) (n : Nat) (L : List Bool) :
    rep V n ++ (V ++ L) = rep V (n+1) ++ L := by
  rw [← List.append_assoc,rep_snoc]
  rfl

theorem bounce (k : Nat) (R : List Bool) : Reach (B k R) (C (k+1) R) := by
  have h1 := sweepL table 1 [true] [] P Q 3 (by intro L R; rfl) k [] R
  simp only [List.append_nil] at h1
  have h2 : run0 table 3 ⟨1,[true],rep Q k++R⟩ =
      some ⟨1,[],Q++(rep Q k++R)⟩ := rfl
  have h3 : run0 table 3 ⟨1,[],Q++(rep Q k++R)⟩ =
      some ⟨1,false::P,rep Q k++R⟩ := rfl
  have h4 := sweepR table 1 [false] [] Q P 3 (by intro L R; rfl) k P R
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have hp : rep P k ++ P = rep P (k+1) := by rw [rep_snoc]; rfl
  simp only [List.append_assoc] at H
  rw [hp] at H
  exact reach H

theorem turn111 (k : Nat) (R : List Bool) : Reach (C k (w "111"++R)) (B (k+1) R) := reach (k:=3) rfl
theorem turn110 (k : Nat) (R : List Bool) : Reach (C k (w "110"++R)) (C (k+1) R) := reach (k:=3) rfl
theorem turn11 (k : Nat) : Reach (C k (w "11")) (C (k+1) []) := reach (k:=3) rfl
theorem out01 (k : Nat) (R : List Bool) : Reach (C k (w "01"++R)) (S k (false::R)) := reach (k:=3) rfl
theorem out10 (k : Nat) (R : List Bool) : Reach (C k (w "10"++R)) (S k (true::R)) := reach (k:=3) rfl
theorem out1 (k : Nat) : Reach (C k [true]) (S k [true]) := reach (k:=3) rfl
theorem end0 (k : Nat) : Reach (C k []) (A2 k) := reach (k:=6) rfl
theorem sStart (k : Nat) (R : List Bool) : Reach (S k (true::R)) (B k (w "11"++R)) := reach (k:=5) rfl
theorem sStartOdd (k : Nat) (R : List Bool) : Reach (S k (w "01111"++R)) (B k (w "111101"++R)) := reach (k:=11) rfl
theorem specialStart (k : Nat) (R : List Bool) : Reach (A "010011111" k (true::R)) (B k (w "111111011"++R)) := reach (k:=16) rfl
theorem a3Start (k : Nat) : Reach (A "0111" k [true]) (B k (w "1111")) := reach (k:=9) rfl
theorem a3T2Start (k : Nat) : Reach (A "0111" k (w "0110111")) (B k (w "1111110110")) := reach (k:=21) rfl
theorem outS0 (k : Nat) : Reach (S k [false]) (A4 k) := reach (k:=7) rfl
theorem outS01 (k : Nat) : Reach (S k (w "01")) (A "0111" k [true]) := reach (k:=4) rfl
theorem outS010 (k : Nat) : Reach (S k (w "010")) (A "0111" k [true]) := reach (k:=4) rfl
theorem oddW (k : Nat) (R : List Bool) : Reach (S k (w "00"++(W++R))) (A "010011111" k (true::R)) := reach (k:=11) rfl
theorem oddT1 (k : Nat) : Reach (S k (w "00"++T1)) (A "010011111" k [true]) := reach (k:=11) rfl
theorem oddT2 (k : Nat) : Reach (S k (w "00"++T2)) (A "0111" k (w "0110111")) := reach (k:=4) rfl
theorem enter2 (k : Nat) : Reach (A2 (k+2)) (A "01101" k T1) := reach (k:=22) rfl
theorem enter4 (k : Nat) : Reach (A4 (k+2)) (A "01101" k T2) := reach (k:=26) rfl
theorem leftEndOdd (R : List Bool) (hr : R.headD false = true) : Reach (A "01101" 1 R) (A "011" 0 (W++R)) := by
  cases R with
  | nil => contradiction
  | cons b R => cases b <;> first | contradiction | exact reach (k:=32) rfl
theorem boundaryEven (R : List Bool) (hr : R.headD false = true) : Reach (A "01101" 0 R) (S 2 (true::R)) := by
  cases R with
  | nil => contradiction
  | cons b R => cases b <;> first | contradiction | exact reach (k:=37) rfl
theorem boundaryOdd (R : List Bool) : Reach (A "011" 0 (W++R)) (S 4 (w "00"++R)) := reach (k:=54) rfl

theorem startsW (j : Nat) (R : List Bool) (hr : R.headD false = true) :
    (rep W j++R).headD false = true := by
  cases j with
  | zero => simpa only [rep,List.nil_append] using hr
  | succ j => rfl

theorem leftSweep (j k : Nat) (R : List Bool) (hr : R.headD false = true) :
    Reach (A "01101" (2*j+k) R) (A "01101" k (rep W j++R)) := by
  induction j generalizing R with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,rep,List.nil_append] using refl (A "01101" k R)
  | succ j ih =>
    have h : run0 table 32 (A "01101" (2*j+k+2) R) =
        some (A "01101" (2*j+k) (W++R)) := by
      cases R with
      | nil => contradiction
      | cons b R => cases b <;> first | contradiction | rfl
    have H := join (reach h) (ih (W++R) rfl)
    rw [pushRep] at H
    simpa only [show 2*(j+1)+k=2*j+k+2 by omega] using H

theorem evenW (k : Nat) (R : List Bool) :
    Reach (S k (true::(W++R))) (S (k+4) (true::R)) := by
  have h1 := sStart k (W++R)
  have h2 := bounce k (w "11111010"++R)
  have h3 := turn111 (k+1) (w "11010"++R)
  have h4 := bounce (k+2) (w "11010"++R)
  have h5 := turn110 (k+3) (w "10"++R)
  have h6 := out10 (k+4) R
  exact join (join (join (join (join h1 h2) h3) h4) h5) h6

theorem evenSweep (j k : Nat) (R : List Bool) :
    Reach (S k (true::(rep W j++R))) (S (k+4*j) (true::R)) := by
  induction j generalizing k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,rep,List.nil_append] using refl (S k (true::R))
  | succ j ih =>
    have H := join (evenW k (rep W j++R)) (ih (k+4))
    simpa only [show k+4+4*j=k+4*(j+1) by omega,rep,List.append_assoc] using H

theorem s1 (k : Nat) : Reach (S k [true]) (A2 (k+2)) := by
  have h1 := sStart k []
  have h2 := bounce k (w "11")
  have h3 := turn11 (k+1)
  exact join (join (join h1 h2) h3) (end0 (k+2))

theorem evenT1 (k : Nat) : Reach (S k (true::T1)) (A2 (k+6)) := by
  have h1 := sStart k T1
  have h2 := bounce k (w "1111101")
  have h3 := turn111 (k+1) (w "1101")
  have h4 := bounce (k+2) (w "1101")
  have h5 := turn110 (k+3) [true]
  have h6 := out1 (k+4)
  exact join (join (join (join (join (join h1 h2) h3) h4) h5) h6) (s1 (k+4))

theorem evenT2 (k : Nat) : Reach (S k (true::T2)) (A2 (k+6)) := by
  have h1 := sStart k T2
  have h2 := bounce k (w "111110111")
  have h3 := turn111 (k+1) (w "110111")
  have h4 := bounce (k+2) (w "110111")
  have h5 := turn110 (k+3) (w "111")
  have h6 := turn111 (k+4) []
  have h7 := bounce (k+5) []
  exact join (join (join (join (join (join (join h1 h2) h3) h4) h5) h6) h7) (end0 (k+6))

theorem special (k : Nat) (R : List Bool) :
    Reach (A "010011111" k (true::R)) (S (k+5) (w "01"++R)) := by
  have h1 := specialStart k R
  have h2 := bounce k (w "111111011"++R)
  have h3 := turn111 (k+1) (w "111011"++R)
  have h4 := bounce (k+2) (w "111011"++R)
  have h5 := turn111 (k+3) (w "011"++R)
  have h6 := bounce (k+4) (w "011"++R)
  exact join (join (join (join (join (join h1 h2) h3) h4) h5) h6) (out01 (k+5) (true::R))

theorem a3 (k : Nat) : Reach (A "0111" k [true]) (S (k+3) [true]) := by
  have h1 := a3Start k
  have h2 := bounce k (w "1111")
  have h3 := turn111 (k+1) [true]
  have h4 := bounce (k+2) [true]
  exact join (join (join (join h1 h2) h3) h4) (out1 (k+3))

theorem a3T2 (k : Nat) : Reach (A "0111" k (w "0110111")) (S (k+5) (w "010")) := by
  have h1 := a3T2Start k
  have h2 := bounce k (w "1111110110")
  have h3 := turn111 (k+1) (w "1110110")
  have h4 := bounce (k+2) (w "1110110")
  have h5 := turn111 (k+3) (w "0110")
  have h6 := bounce (k+4) (w "0110")
  exact join (join (join (join (join (join h1 h2) h3) h4) h5) h6) (out01 (k+5) (w "10"))

theorem oddForward (k : Nat) (R : List Bool) :
    Reach (S k (w "01111"++R)) (S (k+3) (w "11"++R)) := by
  have h1 := sStartOdd k R
  have h2 := bounce k (w "111101"++R)
  have h3 := turn111 (k+1) (w "101"++R)
  have h4 := bounce (k+2) (w "101"++R)
  exact join (join (join (join h1 h2) h3) h4) (out10 (k+3) (true::R))

theorem oddBack (k : Nat) (R : List Bool) :
    Reach (S k (w "1101"++R)) (S (k+3) (false::R)) := by
  have h1 := sStart k (w "101"++R)
  have h2 := bounce k (w "11101"++R)
  have h3 := turn111 (k+1) (w "01"++R)
  have h4 := bounce (k+2) (w "01"++R)
  exact join (join (join (join h1 h2) h3) h4) (out01 (k+3) R)

theorem oddPair (k : Nat) (R : List Bool) :
    Reach (S k (w "00"++(W++(W++R)))) (S (k+11) (w "00"++R)) := by
  have h1 := oddW k (W++R)
  have h2 := special k (W++R)
  have h3 := oddForward (k+5) (w "010"++R)
  have h4 := oddBack (k+8) (false::R)
  exact join (join (join h1 h2) h3) h4

theorem oddSweep (j k : Nat) (R : List Bool) :
    Reach (S k (w "00"++(rep W (2*j)++R))) (S (k+11*j) (w "00"++R)) := by
  induction j generalizing k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,rep,List.nil_append] using refl (S k (w "00"++R))
  | succ j ih =>
    have H := join (oddPair k (rep W (2*j)++R)) (ih (k+11))
    simpa only [show 2*(j+1)=2*j+2 by omega,show k+11+11*j=k+11*(j+1) by omega,rep,List.append_assoc] using H

theorem oddEnd1 (k : Nat) : Reach (S k (w "00"++T1)) (A2 (k+10)) := by
  exact join (join (join (join (oddT1 k) (special k [])) (outS01 (k+5))) (a3 (k+5))) (s1 (k+8))

theorem oddEnd2 (k : Nat) : Reach (S k (w "00"++T2)) (A2 (k+10)) := by
  exact join (join (join (join (oddT2 k) (a3T2 k)) (outS010 (k+5))) (a3 (k+5))) (s1 (k+8))

theorem oddEnd4 (k : Nat) : Reach (S k (w "00"++(W++T1))) (A4 (k+11)) := by
  have h1 := oddW k T1
  have h2 := special k T1
  have h3 := oddForward (k+5) (w "01")
  have h4 := oddBack (k+8) []
  exact join (join (join (join h1 h2) h3) h4) (outS0 (k+11))

/-- The nonterminal even left register always returns with twice its size plus four. -/
theorem growEven (j : Nat) :
    Positive (A2 (2*j+2)) (A2 (4*j+8)) := by
  have h0 : run0 table 22 (A2 (2*j+2)) = some (A "01101" (2*j) T1) := rfl
  have h1 := leftSweep j 0 T1 rfl
  have h2 := boundaryEven (rep W j++T1) (startsW j T1 rfl)
  have h3 := evenSweep j 2 T1
  have h4 := evenT1 (2+4*j)
  have H := pj (pj (pj (pj (pos h0 (by decide)) h1) h2) h3) h4
  simpa only [show 2+4*j+6=4*j+8 by omega] using H

theorem growEven4 (j : Nat) : Reach (A4 (2*j+2)) (A2 (4*j+8)) := by
  have h1 := enter4 (2*j)
  have h2 := leftSweep j 0 T2 rfl
  have h3 := boundaryEven (rep W j++T2) (startsW j T2 rfl)
  have h4 := evenSweep j 2 T2
  have H := join (join (join (join h1 h2) h3) h4) (evenT2 (2+4*j))
  simpa only [show 2+4*j+6=4*j+8 by omega] using H

theorem oddEntry (j : Nat) (T : List Bool) (ht : T.headD false = true) :
    Reach (A "01101" (2*j+1) T) (S 4 (w "00"++(rep W j++T))) := by
  exact join (join (leftSweep j 1 T ht) (leftEndOdd (rep W j++T) (startsW j T ht))) (boundaryOdd (rep W j++T))

theorem growOdd2 (j : Nat) : Reach (A2 (4*j+3)) (A2 (11*j+14)) := by
  have h1 := enter2 (4*j+1)
  have h2 := oddEntry (2*j) T1 rfl
  rw [show 2*(2*j)+1=4*j+1 by omega] at h2
  have h3 := oddSweep j 4 T1
  have H := join (join h1 h2) (join h3 (oddEnd1 (4+11*j)))
  simpa only [show 4+11*j+10=11*j+14 by omega] using H

theorem growOdd4 (j : Nat) : Reach (A4 (4*j+3)) (A2 (11*j+14)) := by
  have h1 := enter4 (4*j+1)
  have h2 := oddEntry (2*j) T2 rfl
  rw [show 2*(2*j)+1=4*j+1 by omega] at h2
  have h3 := oddSweep j 4 T2
  have H := join (join h1 h2) (join h3 (oddEnd2 (4+11*j)))
  simpa only [show 4+11*j+10=11*j+14 by omega] using H

theorem growOddTo4 (j : Nat) : Reach (A2 (4*j+5)) (A4 (11*j+15)) := by
  have h1 := enter2 (4*j+3)
  have h2 := oddEntry (2*j+1) T1 rfl
  rw [show 2*(2*j+1)+1=4*j+3 by omega] at h2
  have h3 := oddSweep j 4 (W++T1)
  have h2' : Reach (A "01101" (4*j+3) T1)
      (S 4 (w "00"++(rep W (2*j)++(W++T1)))) := by
    rw [pushRep]
    exact h2
  have H := join (join h1 h2') (join h3 (oddEnd4 (4+11*j)))
  simpa only [show 4+11*j+11=11*j+15 by omega] using H

theorem seed : Reach ⟨0,[],[]⟩ (A2 2080) := by
  have h0 : Reach ⟨0,[],[]⟩ (A2 5) := reach (k:=84) rfl
  have h1 : Reach (A2 5) (A4 15) := growOddTo4 0
  have h2 : Reach (A4 15) (A2 47) := growOdd4 3
  have h3 : Reach (A2 47) (A2 135) := growOdd2 11
  have h4 : Reach (A2 135) (A2 377) := growOdd2 33
  have h5 : Reach (A2 377) (A4 1038) := growOddTo4 93
  have h6 : Reach (A4 1038) (A2 2080) := growEven4 518
  exact join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ n : Nat, ∃ t j, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (A2 (2*j+2)) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t,ht⟩ := seed
      exact ⟨t,1039,by omega,ht⟩
    | succ n ih =>
      obtain ⟨t,j,ht,hr⟩ := ih
      obtain ⟨k,hk,hs⟩ := growEven j
      refine ⟨t+k,2*j+3,by omega,?_⟩
      rw [show 2*(2*j+3)+2=4*j+8 by omega]
      exact join0 hr hs
  intro n
  obtain ⟨t,j,ht,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project =
      some (A2 (2*j+2)) := (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
end BB6.Agent32Raw30ZeroREOneLAPeriodThree
