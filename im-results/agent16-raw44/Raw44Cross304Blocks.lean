import Raw44Cross304Pump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6Coverage.Agent16.Cross304Pump
open BB6Coverage Agent35.CrossingHistory

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def word (s : String) : Bits := s.toList.map (· == '1')
def pairs : List Char → History
  | a::b::cs => (Fin.ofNat 6 (a.toNat-65),Fin.ofNat 6 (b.toNat-65)) :: pairs cs
  | _ => []
def hist (s : String) : History := pairs s.toList

theorem prefixBlock : Block table (hist "BB") (word "011111101111110111111") (hist "FBDD") (word "011100001110111111011") := by
  apply check_valid (hs := [hist "CB", hist "EBCD", hist "FBDD", hist "AB", hist "FB", hist "AB", hist "FB", hist "CBCB", hist "EBCDEBCD", hist "FBDDFBDD", hist "ABAB", hist "FBBB", hist "ABCD", hist "FBDD", hist "CBCB", hist "EBCDEBCD", hist "FBDDFBDD", hist "ABAB", hist "FBBB", hist "ABCD", hist "FBDD"])
  decide +kernel

theorem growFirst : Block table (hist "FBDD") (word "00110111111") (hist "FBDDFBDDFBDD") (word "10111000011") := by
  apply check_valid (hs := [hist "CBCB", hist "DBCBDBCB", hist "EBCDEBCD", hist "FBDDFBDD", hist "CBCBAB", hist "EBCDEBCDFB", hist "FBDDFBDDAB", hist "ABABFB", hist "FBBBCBCB", hist "ABCDEBCDEBCD", hist "FBDDFBDDFBDD"])
  decide +kernel

theorem growBase : Block table (hist "FBDDFBDDFBDD") (word "00110111111") (hist "FBDDFBDDFBDDFBDDFBDD") (word "10001110011") := by
  apply check_valid (hs := [hist "CBCBABAB", hist "DBCBDBCBBBBB", hist "EBCDEBCDCB", hist "FBDDFBDDEBCB", hist "CBCBABFDEBCD", hist "EBCDEBCDFBCDFBDD", hist "FBDDFBDDABDDAB", hist "ABABFBFB", hist "FBBBCBCBCBCB", hist "ABCDEBCDEBCDEBCDEBCD", hist "FBDDFBDDFBDDFBDDFBDD"])
  decide +kernel

theorem growLoop : Block table (hist "FBDDFBDD") (word "10001110011") (hist "FBDDFBDD") (word "10001110011") := by
  apply check_valid (hs := [hist "ABAB", hist "BBBB", hist "CBCB", hist "DBCBDBCB", hist "EBCDEBCD", hist "FBDDFBDD", hist "ABAB", hist "BBBB", hist "CBCB", hist "EBCDEBCD", hist "FBDDFBDD"])
  decide +kernel

theorem decrBase : Block table (hist "FBDDFBDDFBDD") (word "10000") (hist "FBDD") (word "10011") := by
  apply check_valid (hs := [hist "ABABAB", hist "BBBBBB", hist "CDCB", hist "DDEBCD", hist "FBDD"])
  decide +kernel

theorem decrLoop : Block table (hist "FBDDFBDD") (word "10011") (hist "FBDDFBDD") (word "10011") := by
  apply check_valid (hs := [hist "ABAB", hist "BBBB", hist "CBCB", hist "EBCDEBCD", hist "FBDDFBDD"])
  decide +kernel

theorem tail : Block table (hist "FBDD") (word "001110000") (hist "") (word "101110011") := by
  apply check_valid (hs := [hist "CBCB", hist "DBCBDBCB", hist "EBCDEBCD", hist "FBDDFBDD", hist "ABAB", hist "BBBB", hist "CD", hist "DD", hist ""])
  decide +kernel

abbrev U := hist "FBDD"
abbrev Q := word "00110111111"
abbrev V := word "10001110011"
abbrev R := word "10000"
abbrev W := word "10011"

theorem pow_succ_right {α : Type} (h : List α) (n : Nat) :
    pow h (n+1) = pow h n ++ h := by
  rw [pow_add]
  simp [pow]

theorem pow_mul {α : Type} (h : List α) (m n : Nat) :
    pow (pow h m) n = pow h (m*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow,ih,Nat.mul_succ,Nat.add_comm (m*n) m,pow_add]

/-- The eleven-cell block increases an odd boundary exponent by two. -/
theorem grow (n : Nat) : Block table (pow U (3+2*n)) Q (pow U (5+2*n)) V := by
  have b : Block table (pow U 3) Q (pow U 5) V := growBase
  have c : Block table (pow U 2) V (pow U 2) V := growLoop
  have h := temporal b (repeatTime c n)
  simp only [pow_mul] at h
  simp only [pow_add]
  exact h

/-- The five-cell block decreases an odd boundary exponent by two. -/
theorem decr (n : Nat) : Block table (pow U (3+2*n)) R (pow U (1+2*n)) W := by
  have b : Block table (pow U 3) R (pow U 1) W := decrBase
  have c : Block table (pow U 2) W (pow U 2) W := decrLoop
  have h := temporal b (repeatTime c n)
  simp only [pow_mul] at h
  simp only [pow_add]
  exact h

theorem growMany (n : Nat) : Block table (pow U 3) (pow Q n) (pow U (3+2*n)) (pow V n) := by
  induction n with
  | zero => exact Block.nil _
  | succ n ih =>
    rw [pow_succ_right Q n,pow_succ_right V n]
    rw [show 3+2*(n+1) = 5+2*n by omega]
    exact spatial ih (grow n)

theorem decrMany (n : Nat) : Block table (pow U (1+2*n)) (pow R n) U (pow W n) := by
  induction n with
  | zero => exact Block.nil _
  | succ n ih =>
    rw [show 1+2*(n+1) = 3+2*n by omega]
    exact spatial (decr n) ih

def preInput (n : Nat) := (word "011111101111110111111" ++ Q) ++ pow Q n
def preOutput (n : Nat) := (word "011100001110111111011" ++ word "10111000011") ++ pow V n
def postInput (n : Nat) := pow R (n+1) ++ word "001110000"
def postOutput (n : Nat) := pow W (n+1) ++ word "101110011"

/-- The internal boundary grows to 2n+3 copies of FBDD. -/
theorem prefixGrowth (n : Nat) : Block table [(1,1)] (preInput n) (pow U (3+2*n)) (preOutput n) := by
  exact spatial (spatial prefixBlock growFirst) (growMany n)

theorem suffixDecr (n : Nat) : Block table (pow U (3+2*n)) (postInput n) [] (postOutput n) := by
  have h := spatial (decrMany (n+1)) tail
  rw [show 1+2*(n+1) = 3+2*n by omega] at h
  exact h

/-- A complete exact returning sweep for every natural parameter. This is
    a prepared family, not a claim about reachability from the blank tape. -/
theorem preparedChain (n : Nat) : Chain table [(1,1)]
    (preInput n ++ postInput n) (preOutput n ++ postOutput n) :=
  close (spatial (prefixGrowth n) (suffixDecr n))

#print axioms grow
#print axioms decr
#print axioms preparedChain
end BB6Coverage.Agent16.Cross304Pump
