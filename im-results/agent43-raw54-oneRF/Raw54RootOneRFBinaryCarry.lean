import PaddedMacroCounter
import FARCheck
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54RootOneRF.BinaryCarry
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6Coverage.Agent50Zipper

def p : PartialMachine := FAR.fromCodes [7,12,11,2,13,17,14,16,3,23,1,24]
def bits (s : String) : List Bool := s.toList.map (· == '1')
abbrev A0 (L R : List Bool) : Z0 := ⟨0,false::L,R⟩
abbrev I : List Bool := [true]
abbrev Zb : List Bool := [false]
abbrev U : List Bool := bits "0001"
abbrev V : List Bool := bits "0111"
abbrev Q : List Bool := bits "1110"
abbrev H : List Bool := bits "01"
abbrev G1 : List Bool := bits "01"
abbrev G2 : List Bool := bits "001"
abbrev G6 : List Bool := bits "0000001"
abbrev G8 : List Bool := bits "000000001"
abbrev zeros (n : Nat) : List Bool := List.replicate n false

inductive Code where
  | b0
  | b1
  | b2
  | b3
  | b4
  | b5
  | b6
  | b7
  | b8
  | b9
  | z (s : Code)
  | o (s : Code)
deriving Repr

def word : Code → List Bool
  | .b0 => bits "1001001"
  | .b1 => bits "0101001"
  | .b2 => bits "0000000001"
  | .b3 => bits "100001"
  | .b4 => bits "010100001"
  | .b5 => bits "000000101"
  | .b6 => bits "10101"
  | .b7 => bits "1"
  | .b8 => bits "010101"
  | .b9 => bits "00000001001"
  | .z s => bits "0100" ++ word s
  | .o s => bits "0001" ++ word s

def inc : Code → Code
  | .b0 => .b1
  | .b1 => .b2
  | .b2 => .z .b3
  | .b3 => .b4
  | .b4 => .b5
  | .b5 => .z .b6
  | .b6 => .z .b7
  | .b7 => .b8
  | .b8 => .b9
  | .b9 => .z .b0
  | .z s => .o s
  | .o s => .z (inc s)

def cost : Code → Nat
  | .b0 => 33
  | .b1 => 79
  | .b2 => 43
  | .b3 => 71
  | .b4 => 59
  | .b5 => 43
  | .b6 => 31
  | .b7 => 51
  | .b8 => 85
  | .b9 => 43
  | .z _ => 39
  | .o s => cost s + 26

def pad : Code → Nat
  | .b0 => 0
  | .b1 => 3
  | .b2 => 0
  | .b3 => 3
  | .b4 => 0
  | .b5 => 0
  | .b6 => 0
  | .b7 => 5
  | .b8 => 5
  | .b9 => 0
  | .z _ => 0
  | .o s => pad s

theorem setup (L R : List Bool) : run0 p 5 (A0 (bits "10"++L) (I++R)) = some (A0 (I++L) (H++R)) := by rfl
theorem scan3 (L R : List Bool) : run0 p 4 (A0 (I++L) (H++U++R)) = some (A0 (I++V++L) (H++R)) := by rfl
theorem pop3 (L R : List Bool) : run0 p 22 (A0 (I++Q++L) (I++R)) = some (A0 (I++L) (I++U++R)) := by rfl
theorem turn6 (L R : List Bool) : run0 p 21 (A0 (I++L) (H++G6++R)) = some (A0 (bits "1111"++L) (I++G2++G1++R)) := by rfl
theorem turn8 (L R : List Bool) : run0 p 21 (A0 (I++L) (H++G8++R)) = some (A0 (bits "1111"++L) (I++G2++U++R)) := by rfl
theorem turn21 (L R : List Bool) : run0 p 63 (A0 (bits "10"++L) (H++G2++G1++zeros 2++R)) = some (A0 (I++L) (I++G8++R)) := by rfl
theorem turn23 (L R : List Bool) : run0 p 13 (A0 (I++L) (H++G2++U++R)) = some (A0 (bits "10111111"++L) (H++R)) := by rfl
theorem pop6 (L R : List Bool) : run0 p 37 (A0 (bits "11111110"++L) (I++R)) = some (A0 (I++L) (I++G6++R)) := by rfl
theorem carry0 (L R : List Bool) : run0 p 39 (A0 (bits "10"++L) (bits "010100"++R)) = some (A0 (I++L) (bits "1000001"++R)) := by rfl

theorem carry (s : Code) (L R : List Bool) :
    run0 p (cost s) (A0 (bits "10"++L) (H++word s++zeros (pad s)++R)) =
      some (A0 (I++L) (bits "100"++word (inc s)++R)) := by
  induction s generalizing L R with
  | b0 => rfl
  | b1 => rfl
  | b2 => rfl
  | b3 => rfl
  | b4 => rfl
  | b5 => rfl
  | b6 => rfl
  | b7 => rfl
  | b8 => rfl
  | b9 => rfl
  | z s =>
    simp only [word,inc,cost,pad,List.replicate_zero,List.nil_append,List.append_assoc]
    have h1 : H++(bits "0100"++(word s++R)) = bits "010100"++(word s++R) := by rfl
    have h2 : bits "100"++(bits "0001"++(word s++R)) = bits "1000001"++(word s++R) := by rfl
    rw [h1,h2]
    exact carry0 L (word s++R)
  | o s ih =>
    have a := scan3 (Zb++L) (word s++zeros (pad s)++R)
    have b := ih (Q++L) R
    have ab := join0 a (by exact b)
    have g := join0 ab (pop3 L (zeros 2++word (inc s)++R))
    rw [show cost (.o s)=4+cost s+22 by simp [cost]; omega]
    exact g

theorem scans (n : Nat) (L R : List Bool) :
    run0 p (4*n) (A0 (I++L) (H++rep U n++R)) = some (A0 (I++rep V n++L) (H++R)) := by
  exact sweepR p 0 (false::I) H U V 4 scan3 n L R

theorem pops (n : Nat) (L R : List Bool) :
    run0 p (22*n) (A0 (I++rep Q n++L) (I++R)) = some (A0 (I++L) (I++rep U n++R)) := by
  exact sweepL p 0 (false::I) I Q U 22 pop3 n L R

theorem rotateV (n : Nat) (L : List Bool) : rep V n++(Zb++L) = Zb++(rep Q n++L) := by
  have e : rep V n++Zb = Zb++rep Q n := (rotate false (bits "111") n).symm
  rw [← List.append_assoc,e,List.append_assoc]

theorem zeros_add (a b : Nat) : zeros (a+b) = zeros a++zeros b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [List.replicate_succ,List.cons_append,ih]

theorem zeros_join (a b : Nat) (R : List Bool) : zeros a++(zeros b++R) = zeros (a+b)++R := by
  rw [zeros_add,List.append_assoc]

abbrev sect (n : Nat) (L R : List Bool) : Z0 := A0 (I++L) (I++rep U n++R)

theorem front (n : Nat) (L R : List Bool) :
    run0 p (5+4*n) (sect n (zeros 2++L) R) = some (A0 (I++Zb++rep Q n++L) (H++R)) := by
  have a := setup (Zb++L) (rep U n++R)
  have b := scans n (Zb++L) R
  have h := join0 a b
  simp only [List.append_assoc,rotateV] at h
  have e : bits "10"++(Zb++L) = I++(zeros 2++L) := by rfl
  rw [e] at h
  exact h

theorem phase1 (n : Nat) (L R : List Bool) :
    run0 p (48+26*n) (sect n (zeros 2++L) (G6++R)) = some (sect (n+1) L (G2++G1++R)) := by
  have a := front n L (G6++R)
  have b := turn6 (Zb++rep Q n++L) R
  have ab := join0 a (by exact b)
  have c := pops (n+1) L (G2++G1++R)
  have h := join0 ab (by exact c)
  rw [show 48+26*n=(5+4*n)+21+22*(n+1) by omega]
  exact h

theorem phase2 (n : Nat) (L R : List Bool) :
    run0 p (68+26*n) (sect n (zeros 2++L) (G2++G1++zeros 2++R)) = some (sect n L (G8++R)) := by
  have a := front n L (G2++G1++zeros 2++R)
  have b := turn21 (rep Q n++L) R
  have ab := join0 a (by exact b)
  have c := pops n L (G8++R)
  have h := join0 ab c
  rw [show 68+26*n=(5+4*n)+63+22*n by omega]
  exact h

theorem phase3 (n : Nat) (L R : List Bool) :
    run0 p (48+26*n) (sect n (zeros 2++L) (G8++R)) = some (sect (n+1) L (G2++U++R)) := by
  have a := front n L (G8++R)
  have b := turn8 (Zb++rep Q n++L) R
  have ab := join0 a (by exact b)
  have c := pops (n+1) L (G2++U++R)
  have h := join0 ab (by exact c)
  rw [show 48+26*n=(5+4*n)+21+22*(n+1) by omega]
  exact h

theorem phase4 (n : Nat) (s : Code) (L R : List Bool) :
    run0 p (55+26*n+cost s) (sect n (zeros 2++L) (G2++U++word s++zeros (pad s)++R)) =
      some (sect n L (G6++zeros 2++word (inc s)++R)) := by
  have a := front n L (G2++U++word s++zeros (pad s)++R)
  have b := turn23 (Zb++rep Q n++L) (word s++zeros (pad s)++R)
  have ab := join0 a (by exact b)
  have c := carry s (bits "1111110"++rep Q n++L) R
  have abc := join0 ab (by exact c)
  have d := pop6 (rep Q n++L) (zeros 2++word (inc s)++R)
  have abcd := join0 abc (by exact d)
  have e := pops n L (G6++zeros 2++word (inc s)++R)
  have h := join0 abcd e
  rw [show 55+26*n+cost s=(5+4*n)+13+cost s+37+22*n by omega]
  exact h

abbrev frontier (n : Nat) (s : Code) (L R : List Bool) := sect n L (G6++zeros 2++word s++R)

theorem epoch (n : Nat) (s : Code) (L R : List Bool) :
    run0 p (323+104*n+cost s) (frontier n s (zeros 8++L) (zeros (pad s)++R)) =
      some (frontier (n+2) (inc s) L R) := by
  have a := phase1 n (zeros 6++L) (zeros 2++word s++zeros (pad s)++R)
  have b := phase2 (n+1) (zeros 4++L) (word s++zeros (pad s)++R)
  have ab := join0 a (by exact b)
  have c := phase3 (n+1) (zeros 2++L) (word s++zeros (pad s)++R)
  have abc := join0 ab (by exact c)
  have d := phase4 (n+2) s L R
  have h := join0 abc (by exact d)
  rw [show 323+104*n+cost s=(48+26*n)+(68+26*(n+1))+(48+26*(n+1))+(55+26*(n+2)+cost s) by omega]
  simpa only [frontier,zeros_join,List.append_assoc] using h

theorem seed_0 (L R : List Bool) : run0 p 100 ⟨0,bits "0000000000000000"++L,bits "000000000000000"++R⟩ = some ⟨0,bits "10100000000000"++L,bits "00100110000000000"++R⟩ := by rfl
theorem seed_1 (L R : List Bool) : run0 p 100 ⟨0,bits "10100000000000"++L,bits "00100110000000000"++R⟩ = some ⟨5,bits "011000000000"++L,bits "1010000001010100000"++R⟩ := by rfl
theorem seed_2 (L R : List Bool) : run0 p 100 ⟨5,bits "011000000000"++L,bits "1010000001010100000"++R⟩ = some ⟨4,bits "001110111011100000"++L,bits "0101010100000"++R⟩ := by rfl
theorem seed_3 (L R : List Bool) : run0 p 100 ⟨4,bits "001110111011100000"++L,bits "0101010100000"++R⟩ = some ⟨4,bits "10111011100000"++L,bits "01000000000001001"++R⟩ := by rfl
theorem seed_4 (L R : List Bool) : run0 p 100 ⟨4,bits "10111011100000"++L,bits "01000000000001001"++R⟩ = some ⟨4,bits "101110111000"++L,bits "0100100100000001001"++R⟩ := by rfl
theorem seed_5 (L R : List Bool) : run0 p 100 ⟨4,bits "101110111000"++L,bits "0100100100000001001"++R⟩ = some ⟨3,bits "11111110111011101110"++L,bits "01001001001"++R⟩ := by rfl
theorem seed_6 (L R : List Bool) : run0 p 100 ⟨3,bits "11111110111011101110"++L,bits "01001001001"++R⟩ = some ⟨0,bits "01"++L,bits "10001000100010000001001001001"++R⟩ := by rfl
theorem seed (L R : List Bool) : run0 p 700 ⟨0,zeros 16++L,zeros 15++R⟩ = some (frontier 3 .b0 L R) := by
  have h0 := seed_0 L R
  have h1 := join0 h0 (seed_1 L R)
  have h2 := join0 h1 (seed_2 L R)
  have h3 := join0 h2 (seed_3 L R)
  have h4 := join0 h3 (seed_4 L R)
  have h5 := join0 h4 (seed_5 L R)
  have h6 := join0 h5 (seed_6 L R)
  exact h6

def totalPad : Nat → Code → Nat
  | 0, _ => 0
  | j+1, s => pad s + totalPad j (inc s)

theorem grow (j n : Nat) (s : Code) : ∃ k u v, j ≤ k ∧
    run0 p k (frontier n s (zeros (8*j)) (zeros (totalPad j s))) = some (frontier u v [] []) := by
  induction j generalizing n s with
  | zero => exact ⟨0,n,s,by omega,rfl⟩
  | succ j ih =>
    have a := epoch n s (zeros (8*j)) (zeros (totalPad j (inc s)))
    obtain ⟨k,u,v,hk,b⟩ := ih (n+2) (inc s)
    refine ⟨323+104*n+cost s+k,u,v,by omega,?_⟩
    have h := join0 a b
    rw [show 8*(j+1)=8+8*j by omega,totalPad,zeros_add,zeros_add]
    exact h

theorem blank_prefix (j : Nat) : ∃ k u v, j≤k ∧
    run0 p k ⟨0,zeros (16+8*j),zeros (15+totalPad j .b0)⟩ = some (frontier u v [] []) := by
  have a : run0 p 700 ⟨0,zeros (16+8*j),zeros (15+totalPad j .b0)⟩ = some (frontier 3 .b0 (zeros (8*j)) (zeros (totalPad j .b0))) := by
    simpa only [zeros_add] using seed (zeros (8*j)) (zeros (totalPad j .b0))
  obtain ⟨k,u,v,hk,b⟩ := grow j 3 .b0
  exact ⟨700+k,u,v,by omega,join0 a b⟩

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,u,v,ht,hs⟩ := blank_prefix n
  let z : Z := ⟨0,0,zeros (16+8*n),zeros (15+totalPad n .b0)⟩
  have hz := (run_project p t z).trans hs
  cases h : zrun p t z with
  | none => simp [h] at hz
  | some w =>
    have hrun := zrun_sound p m hm t z w h
    have hb : embed z = blank := BB6.Agent43.PaddedMacroCounter.padded_blank _ _ (by simp) (by simp)
    rw [hb,show t=n+(t-n) by omega,run_append] at hrun
    cases hn : run m n blank with
    | none =>
      change (run m n blank).bind (run m (t-n)) = some (embed w) at hrun
      rw [hn] at hrun
      contradiction
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end BB6.Agent43.Raw54RootOneRF.BinaryCarry
