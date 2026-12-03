import Raw55OLF874Macro

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874Packets
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro

def B (l r : List Bool) : Z0 := ⟨1,l,r⟩
def D (l r : List Bool) : Z0 := ⟨3,l,r⟩
def pair : List Bool := [true,true]
def alt : List Bool := [false,true]
def revAlt : List Bool := [true,false]

def leftPacket (k : Nat) : List Bool :=
  [true] ++ rep pair k ++ [true,false,true,false,false]
def rightPacket (k : Nat) : List Bool :=
  [false,true,false] ++ rep alt k ++ [false,false,false]
def restored (j : Nat) : List Bool :=
  [true,true,false] ++ rep revAlt j ++ [false,true,true,true,true]

theorem left_pairs (k : Nat) (L R : List Bool) :
    run0 table (2*k) (B (rep pair k ++ L) R) =
      some (B L (rep alt k ++ R)) := by
  simpa only [B,List.nil_append] using
    sweepL table 1 [] [] pair alt 2 (by intro L R; rfl) k L R

theorem right_pairs (k : Nat) (L R : List Bool) :
    run0 table (2*k) (D (true::L) (rep alt k ++ R)) =
      some (D (true::(rep revAlt k ++ L)) R) := by
  simpa only [D,List.nil_append,List.cons_append,List.nil_append] using
    sweepR table 3 [true] [] alt revAlt 2 (by intro L R; rfl) k L R

theorem left_finish (L R : List Bool) :
    run0 table 15 (B ([true,false,true,false,false] ++ L) R) =
      some (B ([true,false] ++ L) ([false,true,false] ++ R)) := by rfl

theorem left_packet (k : Nat) (L R : List Bool) :
    run0 table (2*k+20) (B ([true,false] ++ leftPacket k ++ L) R) =
      some (B ([true,false] ++ L) (rightPacket k ++ R)) := by
  have h1 : run0 table 5 (B ([true,false] ++ leftPacket k ++ L) R) =
      some (B (rep pair k ++ ([true,false,true,false,false] ++ L))
        ([false,false,false] ++ R)) := by
    simp only [leftPacket,List.append_assoc]
    rfl
  have h2 := left_pairs k ([true,false,true,false,false] ++ L) ([false,false,false] ++ R)
  have h3 := left_finish L (rep alt k ++ ([false,false,false] ++ R))
  have h := join0 (join0 h1 h2) h3
  rw [show 5+2*k+15=2*k+20 by omega] at h
  simpa only [rightPacket,List.append_assoc] using h

theorem right_start (L R : List Bool) :
    run0 table 19 (B (false::L) ([false,true,false,false,true] ++ R)) =
      some (D (true::[false,true,true,true,true] ++ L) R) := by rfl

theorem right_finish (L R : List Bool) :
    run0 table 7 (D (true::L) ([false,false,false] ++ R)) =
      some (B ([false,true,true,false] ++ L) R) := by rfl

theorem right_packet (j : Nat) (L R : List Bool) :
    run0 table (2*j+26) (B (false::L) (rightPacket (j+1) ++ R)) =
      some (B (false::(restored j ++ L)) R) := by
  have h1 := right_start L (rep alt j ++ ([false,false,false] ++ R))
  have h2 := right_pairs j ([false,true,true,true,true] ++ L) ([false,false,false] ++ R)
  have h3 := right_finish (rep revAlt j ++ ([false,true,true,true,true] ++ L)) R
  have h := join0 (join0 h1 h2) h3
  rw [show 19+2*j+7=2*j+26 by omega] at h
  simpa only [rightPacket,restored,rep,alt,List.append_assoc,List.cons_append,List.nil_append] using h

def H : List Bool := [false,true,true,false,true,false,false]
def P : List Bool := leftPacket 2
def Q : List Bool := rightPacket 2
def V : List Bool := restored 1

theorem entry_packet (L R : List Bool) :
    run0 table 27 (B (H ++ L) ([false,false,false,false,false] ++ R)) =
      some (B ([true,false] ++ L) (Q ++ R)) := by rfl

theorem left_P (n : Nat) (L R : List Bool) :
    run0 table (24*n) (B ([true,false] ++ rep P n ++ L) R) =
      some (B ([true,false] ++ L) (rep Q n ++ R)) := by
  simpa only [B,List.nil_append] using
    sweepL table 1 [true,false] [] P Q 24 (by intro L R; exact left_packet 2 L R) n L R

theorem right_Q (n : Nat) (L R : List Bool) :
    run0 table (28*n) (B (false::L) (rep Q n ++ R)) =
      some (B (false::(rep V n ++ L)) R) := by
  simpa only [B,List.nil_append,List.cons_append,List.nil_append] using
    sweepR table 1 [false] [] Q V 28 (by intro L R; exact right_packet 1 L R) n L R

#print axioms left_packet
#print axioms right_packet
#print axioms entry_packet
#print axioms left_P
#print axioms right_Q

def four : List Bool := [true,true,true,true]
def htail : List Bool := [true,true,false,true,false,false]
def fiveZeros : List Bool := [false,false,false,false,false]

theorem rotate_V (n : Nat) :
    four ++ rep V n = rep P n ++ four := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change four ++ (V ++ rep V n) = (P ++ rep P n) ++ four
    calc
      _ = P ++ (four ++ rep V n) := by
        rw [show V = htail ++ four from rfl, show P = four ++ htail from rfl]
        simp only [List.append_assoc]
      _ = _ := by rw [ih]; simp only [List.append_assoc]

theorem restore_frame (n : Nat) (L : List Bool) :
    false::(rep V (n+1) ++ L) = H ++ rep P n ++ four ++ L := by
  calc
    _ = H ++ (four ++ rep V n) ++ L := by
      change false::((V ++ rep V n) ++ L) = H ++ (four ++ rep V n) ++ L
      rw [show V = htail ++ four from rfl, show H = false::htail from rfl]
      simp only [List.cons_append,List.append_assoc]
    _ = _ := by rw [rotate_V]; simp only [List.append_assoc]

theorem section_sweep (n : Nat) (L R : List Bool) :
    run0 table (27+24*n) (B (H ++ rep P n ++ L) (fiveZeros ++ R)) =
      some (B ([true,false] ++ L) (rep Q (n+1) ++ R)) := by
  have h1 := entry_packet (rep P n ++ L) R
  have h2 := left_P n L (Q ++ R)
  have h := join0 h1 (by simpa only [List.append_assoc] using h2)
  simpa only [fiveZeros,List.append_assoc,← List.append_assoc (rep Q n) Q R,rep_snoc Q n,rep] using h

/-- All configurations in the fixed-prefix packet section can be swept to the
    first nonpacket left tail, with no bound on the number of packets. -/
theorem section_of_turn (n c : Nat) (L T R : List Bool)
    (turn : run0 table c (B ([true,false] ++ L) (rep Q (n+1) ++ R)) =
      some (B (false::T) (rep Q (n+1) ++ R))) :
    run0 table (52*n+c+55) (B (H ++ rep P n ++ L) (fiveZeros ++ R)) =
      some (B (H ++ rep P n ++ four ++ T) R) := by
  have h := join0 (join0 (section_sweep n L R) turn) (right_Q (n+1) T R)
  rw [restore_frame] at h
  rw [show 27+24*n+c+28*(n+1)=52*n+c+55 by omega] at h
  exact h

def ones (k : Nat) : List Bool := List.replicate k true

/-- Tail of an odd run: 2k+3 ones followed by zero. -/
def oddRun (k : Nat) : List Bool := [true] ++ rep pair (k+1)
def evenRun (k : Nat) : List Bool := [true] ++ rep pair (k+1) ++ [true]

theorem odd_turn (k : Nat) (L R : List Bool) :
    run0 table (4*k+16) (B ([true,false] ++ oddRun k ++ [false] ++ L) R) =
      some (B ([false,true,true,false] ++ rep revAlt k ++ [false,true] ++ L) R) := by
  have h1 : run0 table 5 (B ([true,false] ++ oddRun k ++ [false] ++ L) R) =
      some (B (rep pair (k+1) ++ ([false] ++ L)) ([false,false,false] ++ R)) := by
    simp only [oddRun,List.append_assoc]
    rfl
  have h2 := left_pairs (k+1) ([false] ++ L) ([false,false,false] ++ R)
  have h3 : run0 table 2
      (B (false::L) ([false,true] ++ rep alt k ++ [false,false,false] ++ R)) =
      some (D (true::[false,true] ++ L) (rep alt k ++ [false,false,false] ++ R)) := by
    simp only [List.append_assoc]
    rfl
  have h12 := join0 h1 h2
  have h123 := join0 h12 (by simpa only [rep,alt,List.append_assoc,List.cons_append,List.nil_append] using h3)
  have h4 := right_pairs k ([false,true] ++ L) ([false,false,false] ++ R)
  have h5 := right_finish (rep revAlt k ++ ([false,true] ++ L)) R
  have h := join0 (join0 h123 (by simpa only [alt,List.append_assoc,List.cons_append,List.nil_append] using h4)) h5
  rw [show 5+2*(k+1)+2+2*k+7=4*k+16 by omega] at h
  simpa only [List.append_assoc] using h

theorem even_turn (k : Nat) (L R : List Bool) :
    run0 table (4*k+22) (B ([true,false] ++ evenRun k ++ [false,false] ++ L) R) =
      some (B ([false,true,true,false] ++ rep revAlt k ++ [false,true,true,true] ++ L) R) := by
  have h1 : run0 table 5 (B ([true,false] ++ evenRun k ++ [false,false] ++ L) R) =
      some (B (rep pair (k+1) ++ ([true,false,false] ++ L)) ([false,false,false] ++ R)) := by
    simp only [evenRun,List.append_assoc]
    rfl
  have h2 := left_pairs (k+1) ([true,false,false] ++ L) ([false,false,false] ++ R)
  have h3 : run0 table 8
      (B ([true,false,false] ++ L) ([false,true] ++ rep alt k ++ [false,false,false] ++ R)) =
      some (D (true::[false,true,true,true] ++ L) (rep alt k ++ [false,false,false] ++ R)) := by
    simp only [List.append_assoc]
    rfl
  have h12 := join0 h1 h2
  have h123 := join0 h12 (by simpa only [rep,alt,List.append_assoc,List.cons_append,List.nil_append] using h3)
  have h4 := right_pairs k ([false,true,true,true] ++ L) ([false,false,false] ++ R)
  have h5 := right_finish (rep revAlt k ++ ([false,true,true,true] ++ L)) R
  have h := join0 (join0 h123 (by simpa only [alt,List.append_assoc,List.cons_append,List.nil_append] using h4)) h5
  rw [show 5+2*(k+1)+8+2*k+7=4*k+22 by omega] at h
  simpa only [List.append_assoc] using h

theorem small_zero (L R : List Bool) :
    run0 table 6 (B ([true,false,false] ++ L) R) =
      some (B ([false,true,true] ++ L) R) := by rfl

theorem small_one (L R : List Bool) :
    run0 table 38 (B ([true,false,true,false,false,false] ++ L) (Q ++ R)) =
      some (B ([false,true,true,true,true,true] ++ L) (Q ++ R)) := by rfl

theorem small_two (L R : List Bool) :
    run0 table 90 (B ([true,false,true,true,false,false,false,false,false] ++ L) (Q ++ R)) =
      some (B ([false,true,true,true,true,true,false,false,true] ++ L) (Q ++ R)) := by rfl

#print axioms section_sweep
#print axioms section_of_turn
#print axioms odd_turn
#print axioms even_turn
#print axioms small_zero
#print axioms small_one
#print axioms small_two

def six : List Bool := [true,true,true,true,true,true]
def nine : List Bool := [true,true,true,true,true,true,true,true,true]
def cluster6 (k : Nat) : List Bool := six ++ rep alt k ++ [false,false]

theorem rotate_alt (k : Nat) :
    [false] ++ rep revAlt k = rep alt k ++ [false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      _ = alt ++ ([false] ++ rep revAlt k) := by
        change [false] ++ (revAlt ++ rep revAlt k) = _
        rw [show revAlt = [true,false] from rfl, show alt = [false,true] from rfl]
        rfl
      _ = _ := by rw [ih]; simp only [rep,List.append_assoc]

theorem section_odd (n k : Nat) (L R : List Bool) :
    run0 table (52*n+4*k+71)
      (B (H ++ rep P n ++ oddRun k ++ [false] ++ L) (fiveZeros ++ R)) =
      some (B (H ++ rep P n ++ cluster6 k ++ [true] ++ L) R) := by
  have turn := odd_turn k L (rep Q (n+1) ++ R)
  have h := section_of_turn n (4*k+16) (oddRun k ++ [false] ++ L)
    ([true,true,false] ++ rep revAlt k ++ [false,true] ++ L) R
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using turn)
  rw [show 52*n+(4*k+16)+55=52*n+4*k+71 by omega] at h
  have hh : four ++ ([true,true,false] ++ rep revAlt k ++ [false,true] ++ L) =
      cluster6 k ++ [true] ++ L := by
    calc
      _ = six ++ ([false] ++ rep revAlt k) ++ [false,true] ++ L := by
        simp only [four,six,List.append_assoc,List.cons_append,List.nil_append]
      _ = _ := by rw [rotate_alt]; simp only [cluster6,List.append_assoc,List.cons_append,List.nil_append]
  simp only [List.append_assoc] at hh
  simpa only [List.append_assoc,hh] using h

theorem section_even (n k : Nat) (L R : List Bool) :
    run0 table (52*n+4*k+77)
      (B (H ++ rep P n ++ evenRun k ++ [false,false] ++ L) (fiveZeros ++ R)) =
      some (B (H ++ rep P n ++ cluster6 k ++ [true,true,true] ++ L) R) := by
  have turn := even_turn k L (rep Q (n+1) ++ R)
  have h := section_of_turn n (4*k+22) (evenRun k ++ [false,false] ++ L)
    ([true,true,false] ++ rep revAlt k ++ [false,true,true,true] ++ L) R
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using turn)
  rw [show 52*n+(4*k+22)+55=52*n+4*k+77 by omega] at h
  have hh : four ++ ([true,true,false] ++ rep revAlt k ++ [false,true,true,true] ++ L) =
      cluster6 k ++ [true,true,true] ++ L := by
    calc
      _ = six ++ ([false] ++ rep revAlt k) ++ [false,true,true,true] ++ L := by
        simp only [four,six,List.append_assoc,List.cons_append,List.nil_append]
      _ = _ := by rw [rotate_alt]; simp only [cluster6,List.append_assoc,List.cons_append,List.nil_append]
  simp only [List.append_assoc] at hh
  simpa only [List.append_assoc,hh] using h

theorem section_zero (n : Nat) (L R : List Bool) :
    run0 table (52*n+61)
      (B (H ++ rep P n ++ [false] ++ L) (fiveZeros ++ R)) =
      some (B (H ++ rep P n ++ six ++ L) R) := by
  have h := section_of_turn n 6 ([false] ++ L) ([true,true] ++ L) R
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using small_zero L (rep Q (n+1) ++ R))
  rw [show 52*n+6+55=52*n+61 by omega] at h
  simpa only [four,six,List.append_assoc,List.cons_append,List.nil_append] using h

theorem section_one (n : Nat) (L R : List Bool) :
    run0 table (52*n+93)
      (B (H ++ rep P n ++ [true,false,false,false] ++ L) (fiveZeros ++ R)) =
      some (B (H ++ rep P n ++ nine ++ L) R) := by
  have h := section_of_turn n 38 ([true,false,false,false] ++ L)
    ([true,true,true,true,true] ++ L) R
    (by simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using small_one L (rep Q n ++ R))
  rw [show 52*n+38+55=52*n+93 by omega] at h
  simpa only [four,nine,List.append_assoc,List.cons_append,List.nil_append] using h

theorem section_two (n : Nat) (L R : List Bool) :
    run0 table (52*n+145)
      (B (H ++ rep P n ++ [true,true,false,false,false,false,false] ++ L) (fiveZeros ++ R)) =
      some (B (H ++ rep P n ++ nine ++ [false,false,true] ++ L) R) := by
  have h := section_of_turn n 90 ([true,true,false,false,false,false,false] ++ L)
    ([true,true,true,true,true,false,false,true] ++ L) R
    (by simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using small_two L (rep Q n ++ R))
  rw [show 52*n+90+55=52*n+145 by omega] at h
  simpa only [four,nine,List.append_assoc,List.cons_append,List.nil_append] using h

#print axioms section_odd
#print axioms section_even
#print axioms section_zero
#print axioms section_one
#print axioms section_two

end BB6.Agent9Raw55OLF874Packets
