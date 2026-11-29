import Std

namespace Raw54OneRACarry

inductive V | a | b deriving DecidableEq
abbrev z : Bool := false
abbrev o : Bool := true
abbrev zeros (n : Nat) : List Bool := List.replicate n z
abbrev ones (n : Nat) : List Bool := List.replicate n o
structure O where
  q : Nat
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

-- Exact original transition tables; 24 denotes the undefined F0 entry.
def codes : V → List Nat
  | .a => [7,0,11,17,13,21,14,16,3,0,24,3]
  | .b => [7,0,11,17,13,23,14,16,3,0,24,4]

def trans (v : V) : Nat → Bool → Option (Nat × Bool × Bool)
  | 0,false => some (1,true,true)
  | 0,true => some (0,false,false)
  | 1,false => some (2,true,true)
  | 1,true => some (4,false,true)
  | 2,false => some (3,false,true)
  | 2,true => some (5,match v with | .a => false | .b => true,true)
  | 3,false => some (3,true,false)
  | 3,true => some (4,false,false)
  | 4,false => some (0,true,true)
  | 4,true => some (0,false,false)
  | 5,false => none
  | 5,true => match v with | .a => some (0,true,true) | .b => some (1,false,false)
  | _,_ => none

def step (v : V) (c : O) : Option O :=
  match trans v c.q (c.r.headD z) with
  | none => none
  | some (q,w,d) =>
    if d then some ⟨q,w::c.l,c.r.tail⟩
    else some ⟨q,c.l.tail,c.l.headD z::w::c.r.tail⟩

def run (v : V) : Nat → O → Option O
  | 0,c => some c
  | n+1,c => (step v c).bind (run v n)

theorem join {v : V} {n m : Nat} {a b c : O}
    (h : run v n a = some b) (j : run v m b = some c) :
    run v (n+m) a = some c := by
  induction n generalizing a with
  | zero => simp [run] at h; subst b; simpa using j
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega,run]
    cases e : step v a with
    | none => simp [run,e] at h
    | some a' => simp [run,e] at h ⊢; exact ih h

def carryStep : V → Nat | .a => 14 | .b => 16

def A (L R : List Bool) : O := ⟨0,L,R⟩
def B (L R : List Bool) : O := ⟨1,L,R⟩

theorem d_pre (v : V) (L R : List Bool) :
    run v 2 ⟨3,[z,o,o,o,o,o,z]++L,o::R⟩ =
      some (A ([o,o,o,o,o,o,z]++L) (z::R)) := by cases v <;> rfl

theorem c_zero (v : V) (L R : List Bool) :
    run v 7 (A (o::L) ([z,z,z,z]++R)) = some (A L ([o,z,z,o,o]++R)) := by cases v <;> rfl

theorem c_zero_end (v : V) (L : List Bool) :
    run v 7 (A (o::L) [z,z]) = some (A L [o,z,z,o,o]) := by cases v <;> rfl

theorem c_one (v : V) (L R : List Bool) :
    run v (carryStep v+5) (A (o::L) ([z,z,o,o,z,z,z,z]++R)) =
      some (A (o::o::L) ([o,z,z,o,o,o,o]++R)) := by cases v <;> rfl

theorem c_one_end (v : V) (L : List Bool) :
    run v (carryStep v+5) (A (o::L) [z,z,o,o]) =
      some (A (o::o::L) [o,z,z,o,o,o,o]) := by cases v <;> rfl

theorem c_three (v : V) (L R : List Bool) :
    run v (carryStep v) (A L ([z,z,o,o,o,o,o,o]++R)) =
      some (A ([o,o,o,o,o,o]++L) ([z,z]++R)) := by cases v <;> rfl

theorem erase_step (v : V) (L R : List Bool) :
    run v 1 (A (o::L) (o::R)) = some (A L (o::z::R)) := by cases v <;> rfl

theorem erase_last (v : V) (L R : List Bool) :
    run v 1 (A (z::L) (o::R)) = some (A L (z::z::R)) := by cases v <;> rfl

theorem rep_add (b : Bool) (n m : Nat) :
    List.replicate (n+m) b = List.replicate n b ++ List.replicate m b := by
  exact List.replicate_append_replicate.symm

theorem erase (v : V) (n : Nat) (L R : List Bool) :
    run v (n+1) (A (ones n ++ z::L) (o::R)) =
      some (A L (z::zeros (n+1) ++ R)) := by
  induction n generalizing R with
  | zero => exact erase_last v L R
  | succ n ih =>
    have h := erase_step v (ones n ++ z::L) R
    have j := ih (z::R)
    have h' := join h j
    rw [show 1+(n+1)=n+1+1 by omega] at h'
    have eq : zeros (n+1+1) = zeros (n+1) ++ [z] := List.replicate_succ'
    rw [eq]
    simpa only [List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append] using h'

theorem finish (v : V) (L R : List Bool) :
    run v 11 (A ([o,o,o,z]++L) (zeros 9 ++ R)) =
      some (B (o::L) (zeros 5 ++ [o,o] ++ zeros 5 ++ R)) := by cases v <;> rfl

-- A gap g represents 0^g 11.  W is the binary-tape code of the
-- base-four counter, with no trailing padding except implicit blank tape.
def W (n : Nat) : List Bool :=
  if n=0 then [] else
    let q := n/4
    let t := W q
    match n%4 with
    | 0 => zeros 6 ++ t
    | 1 => [z,o,o] ++ (if q=0 then [] else zeros 3 ++ t)
    | 2 => [z,z,z,o,o,o,o] ++ t.tail
    | _ => [z,o,o,o,o,o,o] ++ t.tail
termination_by n
decreasing_by all_goals omega

theorem W0 : W 0 = [] := by rw [W]; simp

theorem W4 (q : Nat) (h : 0<q) : W (4*q) = zeros 6 ++ W q := by
  rw [W]; have h0 : 4*q ≠ 0 := by omega
  simp [h0, show 4*q/4=q by omega, show 4*q%4=0 by omega]

theorem W41 (q : Nat) : W (4*q+1) = [z,o,o] ++ (if q=0 then [] else zeros 3 ++ W q) := by
  rw [W]; simp [ show (4*q+1)/4=q by omega, show (4*q+1)%4=1 by omega]

theorem W42 (q : Nat) : W (4*q+2) = [z,z,z,o,o,o,o] ++ (W q).tail := by
  rw [W]; simp [ show (4*q+2)/4=q by omega, show (4*q+2)%4=2 by omega]

theorem W43 (q : Nat) : W (4*q+3) = [z,o,o,o,o,o,o] ++ (W q).tail := by
  rw [W]; simp [ show (4*q+3)/4=q by omega, show (4*q+3)%4=3 by omega]

theorem W_head (n : Nat) (h : 0<n) : ∃ R, W n = z::R := by
  let q := n/4
  have hn : n=4*q+n%4 := by dsimp [q]; omega
  have hr : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hr with hr|hr|hr|hr
  · rw [hr,Nat.add_zero] at hn
    have hq : 0<q := by omega
    rw [hn,W4 q hq]; exact ⟨_,rfl⟩
  · rw [hr] at hn; rw [hn,W41]; exact ⟨_,rfl⟩
  · rw [hr] at hn; rw [hn,W42]; exact ⟨_,rfl⟩
  · rw [hr] at hn; rw [hn,W43]; exact ⟨_,rfl⟩

-- After the local carry terminates, the left unary stack erases into
-- a right zero run, and the fixed turn emits a leading pair.
theorem tail_finish (v : V) (k : Nat) (L R : List Bool) :
    run v (k+17) (A (ones (k+5) ++ [z,o,o,o,z] ++ L) ([o,z,z]++R)) =
      some (B (o::L) (zeros 5 ++ [o,o] ++ zeros (k+5) ++ R)) := by
  have h := erase v (k+5) ([o,o,o,z]++L) ([z,z]++R)
  have eq : z::zeros (k+5+1) ++ ([z,z]++R) = zeros 9 ++ zeros k ++ R := by
    have a : zeros (k+5+1) ++ [z,z] = zeros (k+8) := by
      change zeros (k+5+1) ++ zeros 2 = zeros (k+8)
      rw [← rep_add]
    have b : z::zeros (k+8) = zeros 9 ++ zeros k := by
      change zeros (k+8+1) = zeros 9 ++ zeros k
      rw [← rep_add]; congr 1 <;> omega
    simpa only [List.append_assoc, List.cons_append] using congrArg (fun w => w++R) (show z::zeros (k+5+1) ++ [z,z] = zeros 9 ++ zeros k by rw [List.cons_append, a]; exact b)
  rw [eq] at h
  have j := finish v L (zeros k++R)
  have h' := join h (by simpa only [List.append_assoc] using j)
  have hh : k+5+1+11=k+17 := by omega
  rw [hh] at h'
  simpa [List.append_assoc, List.replicate_succ] using h'

def carryCost (v : V) (n : Nat) : Nat :=
  if n%4=3 then carryStep v+6+carryCost v (n/4)
  else if n%4=1 then carryStep v else 0
termination_by n
decreasing_by omega

theorem cc0 (v : V) (q : Nat) : carryCost v (4*q)=0 := by
  rw [carryCost]; simp [show (4*q)%4=0 by omega]

theorem cc1 (v : V) (q : Nat) : carryCost v (4*q+1)=carryStep v := by
  rw [carryCost]; simp [show (4*q+1)%4=1 by omega]
theorem cc2 (v : V) (q : Nat) : carryCost v (4*q+2)=0 := by
  rw [carryCost]; simp [show (4*q+2)%4=2 by omega]
theorem cc3 (v : V) (q : Nat) : carryCost v (4*q+3)=carryStep v+6+carryCost v q := by
  rw [carryCost]; simp [show (4*q+3)%4=3 by omega, show (4*q+3)/4=q by omega]

theorem zero_comm (k : Nat) (R : List Bool) : List.replicate k z ++ z::R = z::List.replicate k z ++ R := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.cons_append]; rw [ih]; rfl

theorem W1 : W 1 = [z,o,o] := by simpa using W41 0
theorem W2 : W 2 = [z,z,z,o,o,o,o] := by simpa [W0] using W42 0

def carryIn (n : Nat) : List Bool := if n=0 then [z,z] else z::W n

def carryA (n k : Nat) (L : List Bool) :=
  A (ones (k+6) ++ [z,o,o,o,z] ++ L) (carryIn n)

def carryB (n k : Nat) (L : List Bool) :=
  B (o::L) (zeros 5 ++ [o,o] ++ zeros (k+4) ++ W (n+1))

theorem carry_zero (v : V) (k : Nat) (L : List Bool) :
    run v (k+24+carryCost v 0) (carryA 0 k L) = some (carryB 0 k L) := by
  have h := c_zero_end v (ones (k+5) ++ [z,o,o,o,z] ++ L)
  have j := tail_finish v k L [o,o]
  have h' := join h j
  have e : 7+(k+17)=k+24 := by omega
  rw [e] at h'
  have hc : carryCost v 0 = 0 := cc0 v 0
  rw [hc,Nat.add_zero]
  simpa [carryA,carryB,carryIn,W1,W0,List.replicate_succ,List.append_assoc,zero_comm] using h'

theorem carry_mod0 (v : V) (q k : Nat) (L : List Bool) (hq : 0<q) :
    run v (k+24+carryCost v (4*q)) (carryA (4*q) k L) = some (carryB (4*q) k L) := by
  have h := c_zero v (ones (k+5) ++ [z,o,o,o,z] ++ L) (zeros 3 ++ W q)
  have j := tail_finish v k L ([o,o] ++ zeros 3 ++ W q)
  have h' := join h (by simpa [List.append_assoc] using j)
  have e : 7+(k+17)=k+24 := by omega
  rw [e] at h'
  rw [cc0,Nat.add_zero]
  simpa [carryA,carryB,carryIn,show 4*q≠0 by omega,W4 q hq,W41,show q≠0 by omega,List.replicate_succ,List.append_assoc,zero_comm] using h'

theorem carry_mod1_zero (v : V) (k : Nat) (L : List Bool) :
    run v (k+24+carryCost v 1) (carryA 1 k L) = some (carryB 1 k L) := by
  have h := c_one_end v (ones (k+5) ++ [z,o,o,o,z] ++ L)
  have j := tail_finish v (k+2) L [o,o,o,o]
  have h' := join h (by simpa [List.replicate_succ,List.append_assoc] using j)
  have e : carryStep v+5+(k+2+17)=k+24+carryStep v := by omega
  rw [e] at h'
  have hc : carryCost v 1 = carryStep v := cc1 v 0
  rw [hc]
  simpa [carryA,carryB,carryIn,W1,W2,W0,List.replicate_succ,List.append_assoc,zero_comm] using h'

theorem carry_mod1 (v : V) (q k : Nat) (L : List Bool) (hq : 0<q) :
    run v (k+24+carryCost v (4*q+1)) (carryA (4*q+1) k L) = some (carryB (4*q+1) k L) := by
  obtain ⟨R,hR⟩ := W_head q hq
  have h := c_one v (ones (k+5) ++ [z,o,o,o,z] ++ L) R
  have j := tail_finish v (k+2) L ([o,o,o,o]++R)
  have h' := join h (by simpa [List.replicate_succ,List.append_assoc] using j)
  have e : carryStep v+5+(k+2+17)=k+24+carryStep v := by omega
  rw [e] at h'
  rw [cc1]
  have eq : 4*q+1+1=4*q+2 := by omega
  simpa [carryA,carryB,carryIn,show 4*q+1≠0 by omega,W41,W42,eq,show q≠0 by omega,hR,List.replicate_succ,List.append_assoc,zero_comm] using h'

theorem carry_mod2 (v : V) (q k : Nat) (L : List Bool) :
    run v (k+24+carryCost v (4*q+2)) (carryA (4*q+2) k L) = some (carryB (4*q+2) k L) := by
  have h := c_zero v (ones (k+5) ++ [z,o,o,o,z] ++ L) ([o,o,o,o]++(W q).tail)
  have j := tail_finish v k L ([o,o,o,o,o,o]++(W q).tail)
  have h' := join h (by simpa [List.append_assoc] using j)
  have e : 7+(k+17)=k+24 := by omega
  rw [e] at h'
  rw [cc2,Nat.add_zero]
  have eq : 4*q+2+1=4*q+3 := by omega
  simpa [carryA,carryB,carryIn,show 4*q+2≠0 by omega,W42,W43,eq,List.replicate_succ,List.append_assoc,zero_comm] using h'

theorem carry_mod3_prefix (v : V) (q k : Nat) (L : List Bool) :
    run v (carryStep v) (carryA (4*q+3) k L) = some (carryA q (k+6) L) := by
  have h := c_three v (ones (k+6) ++ [z,o,o,o,z] ++ L) (W q).tail
  have e : [z,z]++(W q).tail=carryIn q := by
    by_cases hq : q=0
    · simp [hq,W0,carryIn]
    · obtain ⟨R,hR⟩ := W_head q (by omega)
      simp [carryIn,hq,hR]
  rw [e] at h
  simpa [carryA,carryIn,show 4*q+3≠0 by omega,W43,List.replicate_succ,List.append_assoc,zero_comm] using h

theorem carry_mod3 (v : V) (q k : Nat) (L : List Bool)
    (ih : run v (k+6+24+carryCost v q) (carryA q (k+6) L) = some (carryB q (k+6) L)) :
    run v (k+24+carryCost v (4*q+3)) (carryA (4*q+3) k L) = some (carryB (4*q+3) k L) := by
  have h := join (carry_mod3_prefix v q k L) ih
  rw [cc3]
  have e : carryStep v+(k+6+24+carryCost v q)=k+24+(carryStep v+6+carryCost v q) := by omega
  rw [e] at h
  have eq : 4*q+3+1=4*(q+1) := by omega
  simpa [carryB,eq,W4 (q+1) (by omega),List.replicate_succ,List.append_assoc,zero_comm] using h

-- All base-four digits, arbitrary left continuation, arbitrary carry depth.
theorem carry_all (v : V) (n k : Nat) (L : List Bool) :
    run v (k+24+carryCost v n) (carryA n k L) = some (carryB n k L) := by
  let q := n/4
  have hn : n=4*q+n%4 := by dsimp [q]; omega
  have hr : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hr with hr|hr|hr|hr
  · rw [hr,Nat.add_zero] at hn
    by_cases hq : q=0
    · have h0 : n=0 := by omega
      rw [h0]; exact carry_zero v k L
    · rw [hn]; exact carry_mod0 v q k L (by omega)
  · rw [hr] at hn
    by_cases hq : q=0
    · have h1 : n=1 := by omega
      rw [h1]; exact carry_mod1_zero v k L
    · rw [hn]; exact carry_mod1 v q k L (by omega)
  · rw [hr] at hn; rw [hn]; exact carry_mod2 v q k L
  · rw [hr] at hn
    have hq : q<n := by omega
    have ih := carry_all v q (k+6) L
    rw [hn]; exact carry_mod3 v q k L ih
termination_by n
decreasing_by exact hq

-- Linear sweeps and global induction.
def rep (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ rep w n

theorem rep_snoc (w : List Bool) (n : Nat) : rep w n ++ w = w ++ rep w n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep,List.append_assoc,ih]

theorem rep_tail (w : List Bool) (n : Nat) (R : List Bool) : rep w n ++ (w++R) = w++(rep w n++R) := by rw [← List.append_assoc,rep_snoc,List.append_assoc]

theorem sweepL (v : V) (q : Nat) (lp rp I O : List Bool) (k : Nat)
    (one : ∀ L R, run v k ⟨q,lp++I++L,rp++R⟩ = some ⟨q,lp++L,rp++O++R⟩)
    (n : Nat) (L R : List Bool) :
    run v (k*n) ⟨q,lp++rep I n++L,rp++R⟩ = some ⟨q,lp++L,rp++rep O n++R⟩ := by
  induction n generalizing R with
  | zero => simp [rep,run]
  | succ n ih =>
    have h := one (rep I n++L) R
    have h' : run v k ⟨q,lp++rep I (n+1)++L,rp++R⟩ = some ⟨q,lp++rep I n++L,rp++(O++R)⟩ := by
      simpa [rep,List.append_assoc] using h
    have j := join h' (ih (O++R))
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    simpa [rep,List.append_assoc,rep_tail] using j

theorem sweepR (v : V) (q : Nat) (lp rp I O : List Bool) (k : Nat)
    (one : ∀ L R, run v k ⟨q,lp++L,rp++I++R⟩ = some ⟨q,lp++O++L,rp++R⟩)
    (n : Nat) (L R : List Bool) :
    run v (k*n) ⟨q,lp++L,rp++rep I n++R⟩ = some ⟨q,lp++rep O n++L,rp++R⟩ := by
  induction n generalizing L with
  | zero => simp [rep,run]
  | succ n ih =>
    have h := one L (rep I n++R)
    have h' : run v k ⟨q,lp++L,rp++rep I (n+1)++R⟩ = some ⟨q,lp++(O++L),rp++rep I n++R⟩ := by
      simpa [rep,List.append_assoc] using h
    have j := join h' (ih (O++L))
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    simpa [rep,List.append_assoc,rep_tail] using j

abbrev u : List Bool := [z,z,o,o]
abbrev b : List Bool := [o,o,o,z]
abbrev g : List Bool := [z,z,z,o,o,z,z,z,o,o]
abbrev h : List Bool := [z,z,z,z,z,z,z,o,o]

def P (n : Nat) : O := A [] (g ++ rep u n ++ [o,o] ++ W n)
def I (n : Nat) : O := A [] (h ++ rep u n ++ zeros 4 ++ W (n+1))
def Q (n : Nat) : O := A [] (g ++ rep u n ++ zeros 4 ++ W (n+1))
def J (n : Nat) : O := A [] (h ++ rep u (n+1) ++ [o,o] ++ W (n+1))
def D (n : Nat) : O := ⟨3,[z,o,o,o,o,o,z] ++ rep b n ++ [o,o,o,o],o::W n⟩
def C (n : Nat) : O := B (ones 4 ++ rep [z,o,o,o] (n-1) ++ [o]) (zeros 5 ++ [o,o] ++ zeros 4 ++ W (n+1))

def scanCost : V → Nat | .a => 4 | .b => 6

theorem q_prefix (v : V) (R : List Bool) :
    run v 8 (A [] (g++R)) = some (A [o,z,o,o,o,o] ([z,z,o,o]++R)) := by cases v <;> rfl

theorem q_block (v : V) (L R : List Bool) :
    run v (scanCost v) (A ([o,z]++L) (u++u++R)) =
      some (A ([o,z]++b++L) (u++R)) := by cases v <;> rfl

theorem q_last (v : V) (L R : List Bool) :
    run v (scanCost v) (A ([o,z]++L) (u++zeros 5++R)) =
      some (A ([o,z]++b++L) (zeros 5++R)) := by cases v <;> rfl

-- The turn leaves the top left symbol as the new current cell.
-- Specialize the left prefix to 1, which every accumulated block has.
theorem q_turn (v : V) (L R : List Bool) :
    run v 15 (A ([o,z,o]++L) (zeros 5++R)) =
      some (A L ([o,z,z,o,o,o,o,z]++R)) := by cases v <;> rfl

theorem q_back (v : V) (L R : List Bool) :
    run v 10 (A ([o,o,z,o]++L) ([o,z,z,o,o]++R)) =
      some (A L ([o,z,z,o,o,z,z,o,o]++R)) := by cases v <;> rfl

theorem q_end (v : V) (R : List Bool) :
    run v 4 (A [o,o,o] ([o,z,z,o,o]++R)) = some (A [] (h++R)) := by cases v <;> rfl

theorem prefix_return (v : V) (R : List Bool) :
    run v 7 (A [] (h++R)) = some (A [] (g++R)) := by cases v <;> rfl

-- Represent the left block sequence with the head on its first 1.
theorem left_rotate (n : Nat) : rep b n ++ [o,o,o,o] = o::(rep [o,o,z,o] n ++ [o,o,o]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rep,b,ih]

theorem q_to_j (v : V) (n : Nat) : run v ((scanCost v+10)*n+scanCost v+37) (Q n) = some (J n) := by
  obtain ⟨R,hR⟩ := W_head (n+1) (by omega)
  let T := zeros 5 ++ R
  have hp := q_prefix v (rep u n++T)
  have hp' : run v 8 (Q n) = some (A ([o,z]++[o,o,o,o]) (u++rep u n++T)) := by
    simpa [Q,T,hR,List.append_assoc,zero_comm,List.replicate_succ] using hp
  have hs := sweepR v 0 [o,z] u u b (scanCost v) (q_block v) n [o,o,o,o] T
  have hs' : run v (scanCost v*n) (A ([o,z]++[o,o,o,o]) (u++rep u n++T)) =
      some (A ([o,z]++rep b n++[o,o,o,o]) (u++T)) := by simpa [A,List.append_assoc] using hs
  have hl := q_last v (rep b n++[o,o,o,o]) R
  have hl' : run v (scanCost v) (A ([o,z]++rep b n++[o,o,o,o]) (u++T)) =
      some (A ([o,z]++b++rep b n++[o,o,o,o]) T) := by simpa [T,List.append_assoc] using hl
  have ht := q_turn v (rep [o,o,z,o] (n+1) ++ [o,o,o]) R
  have ht' : run v 15 (A ([o,z]++b++rep b n++[o,o,o,o]) T) =
      some (A (rep [o,o,z,o] (n+1) ++ [o,o,o]) ([o]++u++[o,o,z]++R)) := by
    have rot : b++rep b n++[o,o,o,o] = o::(rep [o,o,z,o] (n+1) ++ [o,o,o]) := by simpa [rep,List.append_assoc] using left_rotate (n+1)
    have eL : [o,z]++b++rep b n++[o,o,o,o] = [o,z,o]++(rep [o,o,z,o] (n+1) ++ [o,o,o]) := by
      simpa [List.append_assoc] using congrArg (fun x => [o,z]++x) rot
    rw [eL]
    simpa [T,List.append_assoc] using ht
  have hb := sweepL v 0 [] ([o]++u) [o,o,z,o] u 10 (by intro L R; simpa [A,List.append_assoc] using q_back v L R) (n+1) [o,o,o] ([o,o,z]++R)
  have hb' : run v (10*(n+1)) (A (rep [o,o,z,o] (n+1) ++ [o,o,o]) ([o]++u++[o,o,z]++R)) =
      some (A [o,o,o] ([o]++u++rep u (n+1)++[o,o,z]++R)) := by simpa [A,List.append_assoc] using hb
  have he := q_end v (rep u (n+1)++[o,o,z]++R)
  have he' : run v 4 (A [o,o,o] ([o]++u++rep u (n+1)++[o,o,z]++R)) = some (J n) := by
    simpa [J,hR,List.append_assoc] using he
  have hh := join (join (join (join (join hp' hs') hl') ht') hb') he'
  have e : 8+scanCost v*n+scanCost v+15+10*(n+1)+4=(scanCost v+10)*n+scanCost v+37 := by rw [Nat.add_mul]; omega
  rw [e] at hh; exact hh

theorem i_to_q (v : V) (n : Nat) : run v 7 (I n) = some (Q n) := by
  simpa [I,Q,List.append_assoc] using prefix_return v (rep u n++zeros 4++W (n+1))

theorem j_to_p (v : V) (n : Nat) : run v 7 (J n) = some (P (n+1)) := by
  simpa [J,P,List.append_assoc] using prefix_return v (rep u (n+1)++[o,o]++W (n+1))

-- Entry to the counter and return to the gap family.
theorem p_prefix_a (R : List Bool) : run .a 14 (A [] (g++u++R)) =
    some ⟨2,b++b++[o,o,o,o],[o,o]++R⟩ := by rfl
theorem p_prefix_b (R : List Bool) : run .b 14 (A [] (g++u++R)) =
    some (A ([o,z]++b++[o,o,o,o]) (u++R)) := by rfl
theorem p_block_a (L R : List Bool) : run .a 4 ⟨2,L,[o,o]++u++R⟩ =
    some ⟨2,b++L,[o,o]++R⟩ := by rfl
theorem p_suffix_a (L R : List Bool) : run .a 7 ⟨2,b++L,[o,o,o,o]++R⟩ =
    some ⟨3,[z,o,o,o,o,o,z]++L,o::R⟩ := by rfl
theorem p_suffix_b (L R : List Bool) : run .b 11 (A ([o,z]++L) (u++[o,o]++R)) =
    some ⟨3,[z,o,o,o,o,o,z]++L,o::R⟩ := by rfl

theorem p_to_d_a (n : Nat) : run .a (4*n+21) (P (n+1)) = some (D (n+1)) := by
  have hp := p_prefix_a (rep u n++[o,o]++W (n+1))
  have hp' : run .a 14 (P (n+1)) = some ⟨2,b++b++[o,o,o,o],[o,o]++rep u n++[o,o]++W (n+1)⟩ := by
    simpa [P,rep,List.append_assoc] using hp
  have hs := sweepR .a 2 [] [o,o] u b 4 (by intro L R; simpa using p_block_a L R) n (b++b++[o,o,o,o]) ([o,o]++W (n+1))
  have hs' : run .a (4*n) ⟨2,b++b++[o,o,o,o],[o,o]++rep u n++[o,o]++W (n+1)⟩ =
      some ⟨2,b++rep b n++b++[o,o,o,o],[o,o]++[o,o]++W (n+1)⟩ := by
    simpa only [List.nil_append,List.append_assoc,rep_tail] using hs
  have hf := p_suffix_a (rep b n++b++[o,o,o,o]) (W (n+1))
  have hf' : run .a 7 ⟨2,b++rep b n++b++[o,o,o,o],[o,o]++[o,o]++W (n+1)⟩ = some (D (n+1)) := by
    have hh := hf
    simp only [D,rep,List.append_assoc,rep_tail] at hh ⊢
    exact hh
  have hh := join (join hp' hs') hf'
  rw [show 14+4*n+7=4*n+21 by omega] at hh; exact hh

theorem p_to_d_b (n : Nat) : run .b (6*n+25) (P (n+1)) = some (D (n+1)) := by
  have hp := p_prefix_b (rep u n++[o,o]++W (n+1))
  have hp' : run .b 14 (P (n+1)) = some (A ([o,z]++b++[o,o,o,o]) (u++rep u n++[o,o]++W (n+1))) := by
    simpa [P,rep,List.append_assoc] using hp
  have hs := sweepR .b 0 [o,z] u u b 6 (q_block .b) n (b++[o,o,o,o]) ([o,o]++W (n+1))
  have hs' : run .b (6*n) (A ([o,z]++b++[o,o,o,o]) (u++rep u n++[o,o]++W (n+1))) =
      some (A ([o,z]++rep b n++b++[o,o,o,o]) (u++[o,o]++W (n+1))) := by
    simpa [A,List.append_assoc] using hs
  have hf := p_suffix_b (rep b n++b++[o,o,o,o]) (W (n+1))
  have hf' : run .b 11 (A ([o,z]++rep b n++b++[o,o,o,o]) (u++[o,o]++W (n+1))) = some (D (n+1)) := by
    simpa only [D,rep,List.append_assoc,rep_tail] using hf
  have hh := join (join hp' hs') hf'
  rw [show 14+6*n+11=6*n+25 by omega] at hh; exact hh

theorem p_to_d (v : V) (n : Nat) : run v (scanCost v*(n+1)+scanCost v+13) (P (n+1)) = some (D (n+1)) := by
  cases v with
  | a => simpa [scanCost, Nat.mul_add, Nat.add_assoc] using p_to_d_a n
  | b => simpa [scanCost, Nat.mul_add, Nat.add_assoc] using p_to_d_b n

theorem c_rotate (n : Nat) : o::(rep b n ++ [o,o,o,o]) = ones 4 ++ rep [z,o,o,o] n ++ [o] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : rep b n++[o,o,o,o] = [o,o,o]++rep [z,o,o,o] n++[o] := by
      injection ih
    simp only [rep,List.append_assoc,List.cons_append]
    rw [hh]
    rfl

theorem d_to_c (v : V) (n : Nat) : run v (26+carryCost v (n+1)) (D (n+1)) = some (C (n+1)) := by
  have hp := d_pre v (rep b (n+1)++[o,o,o,o]) (W (n+1))
  have hp' : run v 2 (D (n+1)) = some (carryA (n+1) 0 (rep b n++[o,o,o,o])) := by
    simpa [D,carryA,carryIn,rep,List.append_assoc,List.replicate_succ] using hp
  have hc := carry_all v (n+1) 0 (rep b n++[o,o,o,o])
  have hc' : run v (24+carryCost v (n+1)) (carryA (n+1) 0 (rep b n++[o,o,o,o])) = some (C (n+1)) := by
    simpa [carryB,C,c_rotate,List.append_assoc] using hc
  have hh := join hp' hc'
  rw [show 2+(24+carryCost v (n+1))=26+carryCost v (n+1) by omega] at hh; exact hh

theorem c_block (v : V) (L R : List Bool) : run v 10 (B (ones 4++[z,o,o,o]++L) (zeros 5++[o,o]++R)) =
    some (B (ones 4++L) (zeros 5++[o,o]++u++R)) := by cases v <;> rfl
theorem c_base (v : V) (R : List Bool) : run v 10 (B (ones 5) (zeros 5++[o,o]++R)) =
    some (A [] (h++u++R)) := by cases v <;> rfl

theorem c_to_i (v : V) (n : Nat) : run v (10*(n+1)) (C (n+1)) = some (I (n+1)) := by
  have hs := sweepL v 1 (ones 4) (zeros 5++[o,o]) [z,o,o,o] u 10 (by intro L R; simpa [B,List.append_assoc] using c_block v L R) n [o] (zeros 4++W (n+2))
  have hs' : run v (10*n) (C (n+1)) = some (B (ones 5) (zeros 5++[o,o]++rep u n++zeros 4++W (n+2))) := by
    simpa [C,B,List.append_assoc,List.replicate_succ] using hs
  have hb := c_base v (rep u n++zeros 4++W (n+2))
  have hb' : run v 10 (B (ones 5) (zeros 5++[o,o]++rep u n++zeros 4++W (n+2))) = some (I (n+1)) := by
    simpa [I,rep,List.append_assoc] using hb
  have hh := join hs' hb'
  rw [show 10*n+10=10*(n+1) by omega] at hh; exact hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem seed (v : V) : run v 41 (A [] []) = some (P 0) := by cases v <;> rw [P,W0] <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem p0 (v : V) : run v (scanCost v+39) (P 0) = some (I 0) := by cases v <;> rw [P,I,W0,W1] <;> rfl

def growthCost (v : V) (n : Nat) : Nat := (2*scanCost v+20)*n+2*scanCost v+90+carryCost v n

theorem growth (v : V) (n : Nat) : run v (growthCost v n) (P n) = some (P (n+1)) := by
  have hi := i_to_q v n
  have hq := q_to_j v n
  have hj := j_to_p v n
  cases n with
  | zero =>
    have hh := join (join (join (p0 v) hi) hq) hj
    have hc : carryCost v 0=0 := cc0 v 0
    have e : scanCost v+39+7+((scanCost v+10)*0+scanCost v+37)+7 = growthCost v 0 := by unfold growthCost; rw [hc]; simp; omega
    rw [e] at hh; exact hh
  | succ n =>
    have hh := join (join (join (join (join (p_to_d v n) (d_to_c v n)) (c_to_i v n)) hi) hq) hj
    have e : scanCost v*(n+1)+scanCost v+13+(26+carryCost v (n+1))+10*(n+1)+7+((scanCost v+10)*(n+1)+scanCost v+37)+7 = growthCost v (n+1) := by
      unfold growthCost; cases v <;> simp [scanCost] <;> omega
    rw [e] at hh; exact hh

-- Any finite prefix of a live run is live.
theorem prefix_live (v : V) (a b : O) (n : Nat) (h : run v n a=some b) (k : Nat) (hk : k≤n) : ∃ c, run v k a=some c := by
  induction k generalizing n a with
  | zero => exact ⟨a,rfl⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases e : step v a with
      | none => simp [run,e] at h
      | some a' =>
        have h' : run v n a'=some b := by simpa [run,e] using h
        obtain ⟨c,hc⟩ := ih a' n h' (by omega)
        exact ⟨c,by simpa [run,e] using hc⟩

theorem reached (v : V) (n : Nat) : ∃ t, n≤t ∧ run v t (A [] [])=some (P n) := by
  induction n with
  | zero => exact ⟨41,by omega,seed v⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih
    have hp : 0<growthCost v n := by unfold growthCost; omega
    exact ⟨t+growthCost v n,by omega,join h (growth v n)⟩

theorem never (v : V) (k : Nat) : ∃ c, run v k (A [] [])=some c := by
  obtain ⟨t,ht,h⟩ := reached v k
  exact prefix_live v _ _ t h k ht

#print axioms carry_all
#print axioms q_to_j
#print axioms growth
#print axioms never
end Raw54OneRACarry
