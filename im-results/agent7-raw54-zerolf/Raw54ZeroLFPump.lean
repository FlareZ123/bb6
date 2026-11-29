import Std

namespace Raw54ZeroLFPump

abbrev z : Bool := false
abbrev o : Bool := true
structure O where
  q : Nat
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

-- 1RB0RC_1RC---_0RD1RA_1LD0LE_0LF0LA_1RA0LC.
def codes : List Nat := [7,9,11,24,13,3,14,16,20,0,3,8]

def trans : Nat → Bool → Option (Nat × Bool × Bool)
  | 0,false => some (1,true,true)
  | 0,true => some (2,false,true)
  | 1,false => some (2,true,true)
  | 1,true => none
  | 2,false => some (3,false,true)
  | 2,true => some (0,true,true)
  | 3,false => some (3,true,false)
  | 3,true => some (4,false,false)
  | 4,false => some (5,false,false)
  | 4,true => some (0,false,false)
  | 5,false => some (0,true,true)
  | 5,true => some (2,false,false)
  | _,_ => none

def step (c : O) : Option O :=
  match trans c.q (c.r.headD z) with
  | none => none
  | some (q,w,d) =>
    if d then some ⟨q,w::c.l,c.r.tail⟩
    else some ⟨q,c.l.tail,c.l.headD z::w::c.r.tail⟩

def run : Nat → O → Option O
  | 0,c => some c
  | n+1,c => (step c).bind (run n)

theorem join {n m : Nat} {a b c : O}
    (h : run n a = some b) (j : run m b = some c) :
    run (n+m) a = some c := by
  induction n generalizing a with
  | zero => simp [run] at h; subst b; simpa using j
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega,run]
    cases e : step a with
    | none => simp [run,e] at h
    | some a' => simp [run,e] at h ⊢; exact ih h

def A (L R : List Bool) : O := ⟨0,L,R⟩
def block (n : Nat) : List Bool := [z,z] ++ List.replicate n o
def F : List Bool := [o,z,o,z,o,o,o]
def xmarker : List Bool := [o,z,z]
def pmarker : List Bool := [z,z,o,o,o]
def rep (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ rep w n

theorem rep_end (w : List Bool) (k : Nat) : rep w k ++ w = rep w (k+1) := by
  induction k with
  | zero => simp [rep]
  | succ k ih => simp only [rep,List.append_assoc]; rw [ih]; rfl

def P (k : Nat) : List Bool := rep (block 5) k
def Ls (k : Nat) : List Bool := rep F k ++ [o]

theorem Ls_head (k : Nat) : ∃ L, Ls k = o::L := by
  cases k <;> exact ⟨_,rfl⟩

-- A two-zero five-one block can be swept into a single left frame.
theorem sweep_one (L R : List Bool) :
    run 7 (A L (block 5++R)) = some (A (F++L) R) := by rfl

theorem sweep (k : Nat) (L R : List Bool) :
    run (7*k) (A L (P k++R)) = some (A (rep F k++L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have hh := join (sweep_one L (P k++R)) (ih (F++L))
    rw [show 7+7*k=7*(k+1) by omega] at hh
    simpa only [P,rep,List.append_assoc,←List.append_assoc (rep F k) F L,rep_end] using hh

-- A left frame is removed in 13 moves; the next X marker sees the
-- restored two-one block and three ones on its right.
theorem unwind_one (L R : List Bool) :
    run 13 (A (F++L) (xmarker++R)) =
      some (A L (xmarker++[o,o,z,z,o,o,o]++R)) := by rfl

theorem unwind_base (R : List Bool) :
    run 8 (A [o] (xmarker++R)) = some (A [o] (pmarker++R)) := by rfl

theorem unwind (k : Nat) (R : List Bool) :
    run (13*k+8) (A (Ls k) (xmarker++R)) =
      some (A [o] (P k++pmarker++R)) := by
  induction k generalizing R with
  | zero => simpa [Ls,P,rep] using unwind_base R
  | succ k ih =>
    have h1 : run 13 (A (Ls (k+1)) (xmarker++R)) =
      some (A (Ls k) (xmarker++([o,o,z,z,o,o,o]++R))) := by
      simpa [Ls,rep,List.append_assoc] using unwind_one (Ls k) R
    have hh := join h1 (ih ([o,o,z,z,o,o,o]++R))
    rw [show 13+(13*k+8)=13*(k+1)+8 by omega] at hh
    have hcat : pmarker++[o,o,z,z,o,o,o] = block 5++pmarker := by rfl
    have h' : P k++pmarker++([o,o,z,z,o,o,o]++R) = P (k+1)++pmarker++R := by
      calc
        _ = P k ++ (pmarker++[o,o,z,z,o,o,o]) ++ R := by simp only [List.append_assoc]
        _ = P k ++ (block 5++pmarker) ++ R := by rw [hcat]
        _ = (P k++block 5) ++ pmarker ++ R := by simp only [List.append_assoc]
        _ = _ := by rw [show P k++block 5=P (k+1) from rep_end _ _]
    rw [h'] at hh
    exact hh

-- Every local P-to-X trace can be lifted through k left frames and
-- returned to the global P section without looking at the right tail.
theorem liftRound (k n : Nat) (p x R : List Bool)
    (h : ∀ L R, run n (A (o::L) (p++R)) =
      some (A (o::L) (xmarker++x++R))) :
    run (20*k+n+8) (A [o] (P k++p++R)) =
      some (A [o] (P k++(pmarker++x)++R)) := by
  have hs : run (7*k) (A [o] (P k++p++R)) = some (A (Ls k) (p++R)) := by
    simpa [Ls,List.append_assoc] using sweep k [o] (p++R)
  obtain ⟨L,hL⟩ := Ls_head k
  have hloc : run n (A (Ls k) (p++R)) = some (A (Ls k) (xmarker++(x++R))) := by
    rw [hL]; simpa [List.append_assoc] using h L R
  have hu := unwind k (x++R)
  have hh := join (join hs hloc) hu
  rw [show 7*k+n+(13*k+8)=20*k+n+8 by omega] at hh
  simpa [List.append_assoc] using hh

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def p0 : List Bool := block 49 ++ block 2 ++ block 2

def x0 : List Bool := [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 8 o

def p1 : List Bool := pmarker ++ x0

theorem local0 (L R : List Bool) :
    run 140 (A (o::L) (p0++R)) = some (A (o::L) (xmarker++x0++R)) := by rfl

def x1 : List Bool := [o, o] ++ [z, z] ++ List.replicate 8 o ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 8 o

def p2 : List Bool := pmarker ++ x1

theorem local1 (L R : List Bool) :
    run 30 (A (o::L) (p1++R)) = some (A (o::L) (xmarker++x1++R)) := by rfl

def x2 : List Bool := [o, o] ++ [z, z] ++ List.replicate 8 o ++ [z] ++ List.replicate 5 o ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 8 o

def p3 : List Bool := pmarker ++ x2

theorem local2 (L R : List Bool) :
    run 72 (A (o::L) (p2++R)) = some (A (o::L) (xmarker++x2++R)) := by rfl

def x3 : List Bool := [o, o] ++ [z, z] ++ List.replicate 28 o ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 8 o

def p4 : List Bool := pmarker ++ x3

theorem local3 (L R : List Bool) :
    run 582 (A (o::L) (p3++R)) = some (A (o::L) (xmarker++x3++R)) := by rfl

def x4 : List Bool := [o, o] ++ [z, z] ++ List.replicate 8 o ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 5 o ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 8 o

def p5 : List Bool := pmarker ++ x4

theorem local4 (L R : List Bool) :
    run 122 (A (o::L) (p4++R)) = some (A (o::L) (xmarker++x4++R)) := by rfl

def x5 : List Bool := [o, o] ++ [z, z] ++ List.replicate 26 o ++ [z] ++ [o, o] ++ [z, z] ++ List.replicate 5 o ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 8 o

def p6 : List Bool := pmarker ++ x5

theorem local5 (L R : List Bool) :
    run 502 (A (o::L) (p5++R)) = some (A (o::L) (xmarker++x5++R)) := by rfl

def x6 : List Bool := [o, o] ++ [z, z] ++ List.replicate 8 o ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 26 o ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 8 o

def p7 : List Bool := pmarker ++ x6

theorem local6 (L R : List Bool) :
    run 566 (A (o::L) (p6++R)) = some (A (o::L) (xmarker++x6++R)) := by rfl

def x7 : List Bool := [o, o] ++ [z, z] ++ List.replicate 52 o ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 8 o

def p8 : List Bool := pmarker ++ x7

theorem local7 (L R : List Bool) :
    run 726 (A (o::L) (p7++R)) = some (A (o::L) (xmarker++x7++R)) := by rfl

def x8 : List Bool := [o, o] ++ [z, z] ++ List.replicate 8 o ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 5 o ++ [z, z] ++ List.replicate 8 o

def p9 : List Bool := pmarker ++ x8

theorem local8 (L R : List Bool) :
    run 182 (A (o::L) (p8++R)) = some (A (o::L) (xmarker++x8++R)) := by rfl

def x9 : List Bool := [o, o] ++ [z, z] ++ List.replicate 26 o ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 5 o ++ [z, z] ++ List.replicate 8 o

def p10 : List Bool := pmarker ++ x9

theorem local9 (L R : List Bool) :
    run 502 (A (o::L) (p9++R)) = some (A (o::L) (xmarker++x9++R)) := by rfl

def x10 : List Bool := [o, o] ++ [z, z] ++ List.replicate 8 o ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 23 o ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 5 o ++ [z, z] ++ List.replicate 8 o

def p11 : List Bool := pmarker ++ x10

theorem local10 (L R : List Bool) :
    run 574 (A (o::L) (p10++R)) = some (A (o::L) (xmarker++x10++R)) := by rfl

def x11 : List Bool := [o, o] ++ [z, z] ++ List.replicate 49 o ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 5 o ++ [z, z] ++ List.replicate 8 o

def p12 : List Bool := pmarker ++ x11

theorem local11 (L R : List Bool) :
    run 698 (A (o::L) (p11++R)) = some (A (o::L) (xmarker++x11++R)) := by rfl

def pair : List Bool := block 5 ++ block 8
def terminal : List Bool := block 6
def C (k : Nat) : O := A [o] (P k ++ p0 ++ rep pair k ++ terminal)

theorem p12_eq : p12 = block 5 ++ p0 ++ pair := by rfl

theorem growth (k : Nat) : run (4792+240*k) (C k) = some (C (k+1)) := by
  let R := rep pair k ++ terminal

  have h0 := liftRound k 140 p0 x0 R local0

  have h1 := liftRound k 30 p1 x1 R local1

  have h2 := liftRound k 72 p2 x2 R local2

  have h3 := liftRound k 582 p3 x3 R local3

  have h4 := liftRound k 122 p4 x4 R local4

  have h5 := liftRound k 502 p5 x5 R local5

  have h6 := liftRound k 566 p6 x6 R local6

  have h7 := liftRound k 726 p7 x7 R local7

  have h8 := liftRound k 182 p8 x8 R local8

  have h9 := liftRound k 502 p9 x9 R local9

  have h10 := liftRound k 574 p10 x10 R local10

  have h11 := liftRound k 698 p11 x11 R local11

  have hh := join (join (join (join (join (join (join (join (join (join (join (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

  have htime : (20*k+140+8)+(20*k+30+8)+(20*k+72+8)+(20*k+582+8)+(20*k+122+8)+(20*k+502+8)+(20*k+566+8)+(20*k+726+8)+(20*k+182+8)+(20*k+502+8)+(20*k+574+8)+(20*k+698+8) = 4792+240*k := by omega
  rw [htime] at hh

  change run (4792+240*k) (A [o] (P k++p0++R)) = some (A [o] (P k++p12++R)) at hh
  rw [p12_eq] at hh
  have hr : pair ++ rep pair k = rep pair (k+1) := rfl
  have hp : P k ++ block 5 = P (k+1) := rep_end _ _
  have he : P k ++ (block 5++p0++pair) ++ R = P (k+1)++p0++rep pair (k+1)++terminal := by
    dsimp [R]
    simp only [List.append_assoc]
    rw [←List.append_assoc pair (rep pair k) terminal,hr]
    rw [←List.append_assoc (P k) (block 5) (p0 ++ (rep pair (k+1) ++ terminal)),hp]
  rw [he] at hh
  simpa [C,R,List.append_assoc] using hh


def seed0 : O := A [] []

def seed1 : O := ⟨2, [o, o, o] ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o, o]⟩

theorem seed_step0 : run 300 seed0 = some seed1 := by rfl

def seed2 : O := ⟨3, [z, z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [z] ++ [o, o, o]⟩

theorem seed_step1 : run 300 seed1 = some seed2 := by rfl

def seed3 : O := ⟨2, [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ List.replicate 5 o ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, []⟩

theorem seed_step2 : run 300 seed2 = some seed3 := by rfl

def seed4 : O := ⟨2, List.replicate 7 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [o] ++ [z, z, z] ++ List.replicate 13 o⟩

theorem seed_step3 : run 300 seed3 = some seed4 := by rfl

def seed5 : O := ⟨5, List.replicate 23 o ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [o] ++ [z, z] ++ [o]⟩

theorem seed_step4 : run 300 seed4 = some seed5 := by rfl

def seed6 : O := ⟨3, List.replicate 14 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [z] ++ List.replicate 19 o⟩

theorem seed_step5 : run 300 seed5 = some seed6 := by rfl

def seed7 : O := ⟨3, [z] ++ List.replicate 17 o ++ [z] ++ List.replicate 4 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [z] ++ List.replicate 18 o⟩

theorem seed_step6 : run 300 seed6 = some seed7 := by rfl

def seed8 : O := ⟨3, [z, z] ++ List.replicate 35 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [z] ++ List.replicate 5 o⟩

theorem seed_step7 : run 300 seed7 = some seed8 := by rfl

def seed9 : O := ⟨1, List.replicate 33 o ++ [z] ++ List.replicate 4 o, [z, z] ++ List.replicate 10 o⟩

theorem seed_step8 : run 300 seed8 = some seed9 := by rfl

def seed10 : O := ⟨0, List.replicate 22 o, [z, z, z] ++ List.replicate 26 o⟩

theorem seed_step9 : run 300 seed9 = some seed10 := by rfl

def seed11 : O := ⟨4, [], [o] ++ [z] ++ List.replicate 50 o⟩

theorem seed_step10 : run 300 seed10 = some seed11 := by rfl

def seed12 : O := ⟨5, List.replicate 43 o, [o] ++ [z, z] ++ List.replicate 7 o⟩

theorem seed_step11 : run 300 seed11 = some seed12 := by rfl

def seed13 : O := ⟨3, [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [o, o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 6 o⟩

theorem seed_step12 : run 300 seed12 = some seed13 := by rfl

def seed14 : O := ⟨5, List.replicate 14 o ++ [z] ++ List.replicate 4 o, [o] ++ [z, z] ++ [o] ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 6 o⟩

theorem seed_step13 : run 300 seed13 = some seed14 := by rfl

def seed15 : O := ⟨0, [o, o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [o] ++ [z, z] ++ List.replicate 8 o ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 6 o⟩

theorem seed_step14 : run 300 seed14 = some seed15 := by rfl

def seed16 : O := ⟨2, List.replicate 6 o ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [o] ++ [z, z, z] ++ List.replicate 13 o ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 6 o⟩

theorem seed_step15 : run 300 seed15 = some seed16 := by rfl

def seed17 : O := ⟨0, List.replicate 8 o ++ [z] ++ [o] ++ [z] ++ List.replicate 4 o, [z, z, z] ++ List.replicate 4 o ++ [z, z] ++ List.replicate 23 o ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 6 o⟩

theorem seed_step16 : run 300 seed16 = some seed17 := by rfl

def seed18 : O := ⟨2, List.replicate 17 o, [o] ++ [z, z, z] ++ List.replicate 26 o ++ [z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ [o, o] ++ [z, z] ++ List.replicate 6 o⟩

theorem seed_step17 : run 300 seed17 = some seed18 := by rfl

def seed19 : O := C 0

theorem seed_step18 : run 296 seed18 = some seed19 := by rfl

theorem seed : run 5696 (A [] []) = some (C 0) := by exact join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (seed_step0) seed_step1) seed_step2) seed_step3) seed_step4) seed_step5) seed_step6) seed_step7) seed_step8) seed_step9) seed_step10) seed_step11) seed_step12) seed_step13) seed_step14) seed_step15) seed_step16) seed_step17) seed_step18


-- Every finite prefix of a live run is live.
theorem prefix_live (a b : O) (n : Nat) (h : run n a=some b) (k : Nat) (hk : k≤n) : ∃ c, run k a=some c := by
  induction k generalizing n a with
  | zero => exact ⟨a,rfl⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases e : step a with
      | none => simp [run,e] at h
      | some a' =>
        have h' : run n a'=some b := by simpa [run,e] using h
        obtain ⟨c,hc⟩ := ih a' n h' (by omega)
        exact ⟨c,by simpa [run,e] using hc⟩

theorem reached (k : Nat) : ∃ t, k≤t ∧ run t (A [] [])=some (C k) := by
  induction k with
  | zero => exact ⟨5696,by omega,seed⟩
  | succ k ih =>
    obtain ⟨t,ht,h⟩ := ih
    exact ⟨t+(4792+240*k),by omega,join h (growth k)⟩

theorem never (k : Nat) : ∃ c, run k (A [] [])=some c := by
  obtain ⟨t,ht,h⟩ := reached k
  exact prefix_live _ _ t h k ht

#print axioms growth
#print axioms seed
#print axioms never
end Raw54ZeroLFPump
