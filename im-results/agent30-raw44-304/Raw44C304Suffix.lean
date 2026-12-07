import Raw44C304Macros
import Raw44Cross304Pump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent30Raw44C304
open BB6Coverage Agent31Pump Agent35.CrossingHistory Agent16.Cross304Pump

def word (s : String) : Bits := s.toList.map (· == '1')
def pairs : List Char → History
  | a::b::cs => (Fin.ofNat 6 (a.toNat-65),Fin.ofNat 6 (b.toNat-65)) :: pairs cs
  | _ => []
def hist (s : String) : History := pairs s.toList

def P := word "0111111"
def W := word "1111011"
def V := word "01110000111011"
def K := word "011"
def U := hist "FBDD"

theorem prefix2 : Block table [(1,1)] (P++P) U V := by
  apply check_valid (hs := [hist "CB",hist "EBCD",hist "FBDD",hist "AB",hist "FB",hist "AB",hist "FB",hist "CBCB",hist "EBCDEBCD",hist "FBDDFBDD",hist "ABAB",hist "FBBB",hist "ABCD",hist "FBDD"])
  decide +kernel

theorem prefixLoop : Block table U P U W := by
  apply check_valid (hs := [hist "CBCB",hist "EBCDEBCD",hist "FBDDFBDD",hist "ABAB",hist "FBBB",hist "ABCD",hist "FBDD"])
  decide +kernel

theorem blockSound {p : PartialMachine} {l r : History} {u v : Bits}
    (hb : Block p l u r v) {S O : Bits} (h : HistRun p r S O) :
    HistRun p l (u++S) (v++O) := by
  induction hb with
  | nil => exact h
  | cons hc hb ih => exact cell_sound hc (ih h)

theorem pumpBlock (n : Nat) : Block table U (pow P n) U (pow W n) := by
  induction n with
  | zero => exact Block.nil _
  | succ n ih => exact spatial prefixLoop ih

theorem rotatePrefix (n : Nat) : K ++ pow W n = pow P n ++ K := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K ++ (W ++ pow W n) = (P ++ pow P n) ++ K
    rw [← List.append_assoc, show K++W=P++K by rfl, List.append_assoc, ih, ← List.append_assoc]

def BRoot (S : Bits) : Z0 := ⟨1,[],word "1111110111111" ++ S⟩

theorem rootEntry : run0 table 372 ⟨0,[],[]⟩ =
    some (BRoot (word "0011100000111001111")) := by decide +kernel

theorem reset (O : Bits) : run0 table 28 ⟨1,[],V++O⟩ =
    some (BRoot (K++O)) := rfl

theorem suffixStep {S O : Bits} (h : HistRun table U S O) :
    ∃ n, 0 < n ∧ run0 table n (BRoot S) = some (BRoot (K++O)) := by
  have H := blockSound prefix2 h
  cases H with
  | cons he hr =>
    cases hr
    obtain ⟨n,hn,hs⟩ := he.2 [] []
    change run0 table n ⟨1,[false],word "1111110111111" ++ S ++ []⟩ =
      some ⟨1,[],(V++O)++[]⟩ at hs
    simp only [List.append_nil] at hs
    have eq : run0 table n (BRoot S) =
        run0 table n ⟨1,[false],word "1111110111111" ++ S⟩ := by
      cases n with
      | zero => omega
      | succ n => rfl
    have hs' := eq.trans hs
    exact ⟨n+28,by omega,join0 hs' (reset O)⟩

theorem suffixPump (n : Nat) {S O : Bits} (h : HistRun table U S O) :
    ∃ t, 0 < t ∧ run0 table t (BRoot (pow P n ++ S)) =
      some (BRoot (pow P n ++ (K++O))) := by
  obtain ⟨t,ht,hr⟩ := suffixStep (blockSound (pumpBlock n) h)
  rw [← List.append_assoc,rotatePrefix,List.append_assoc] at hr
  exact ⟨t,ht,hr⟩

theorem dZero (O : Bits) : Excursion table 3 3 (false::O) (true::O) := by
  refine ⟨by simp,?_⟩
  intro L R
  exact ⟨1,by decide,rfl⟩

/-- U = FB DD. It suffices to find one F-to-B excursion leaving its first cell zero. -/
theorem oneExcursion {S O : Bits} (h : Excursion table 5 1 S (false::O)) :
    HistRun table U S (true::O) :=
  HistRun.cons h (HistRun.cons (dZero O) (HistRun.nil _))

#print axioms rootEntry
#print axioms suffixStep
#print axioms suffixPump
#print axioms oneExcursion
end BB6.Agent30Raw44C304
