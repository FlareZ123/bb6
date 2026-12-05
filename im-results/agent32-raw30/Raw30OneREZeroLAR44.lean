import Raw30OneREZeroLECounter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLAR44
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent32Raw30OneREZeroLE (reps_add PE ZE pe_refl pe_symm pe_trans pe_append pe_zeros ze_refl ze_trans run_equiv)

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none
abbrev O : List Bool := [true,true]
abbrev P : List Bool := [false,true]
abbrev Q : List Bool := [true,false]
abbrev o (n : Nat) := rep O n
abbrev p (n : Nat) := rep P n
abbrev q (n : Nat) := rep Q n
def F (L R : List Bool) : Z0 := ⟨5,false::false::L,R⟩
def A (L R : List Bool) : Z0 := ⟨0,false::false::L,R⟩

def Reach (k : Nat) (x y : Z0) : Prop :=
  ∃ t z, k ≤ t ∧ run0 table t x = some z ∧ ZE y z
infix:50 " ~~> " => Reach 0
infix:50 " ~~>+ " => Reach 1
theorem exactR {k t : Nat} {x y : Z0} (h : run0 table t x = some y)
    (ht : k ≤ t) : Reach k x y := ⟨t,y,ht,h,ze_refl y⟩
theorem weaken {k : Nat} {x y : Z0} (h : Reach k x y) : x ~~> y := by
  obtain ⟨t,z,_,hr,he⟩ := h
  exact ⟨t,z,Nat.zero_le _,hr,he⟩
theorem comp {k j : Nat} {x y z : Z0} (h : Reach k x y) (g : Reach j y z) :
    Reach (k+j) x z := by
  obtain ⟨t,a,ht,hr,he⟩ := h
  obtain ⟨u,b,hu,hs,hf⟩ := g
  obtain ⟨v,hv,hg⟩ := run_equiv table u he hs
  exact ⟨t+u,v,by omega,join0 hr hv,ze_trans hf hg⟩
instance : Trans (Reach 0) (Reach 0) (Reach 0) := ⟨comp⟩
instance : Trans (Reach 1) (Reach 0) (Reach 1) := ⟨comp⟩
theorem eqR {x y : Z0} (h : ZE y x) : x ~~> y :=
  ⟨0,x,by omega,rfl,h⟩
theorem symZE {x y : Z0} (h : ZE x y) : ZE y x :=
  ⟨h.1.symm,pe_symm h.2.1,pe_symm h.2.2⟩
theorem pad (s : Fin 6) (L R : List Bool) (n m : Nat) :
    ZE ⟨s,L++rep [false] n,R++rep [false] m⟩ ⟨s,L,R⟩ := by
  refine ⟨rfl,?_,?_⟩
  · simpa using pe_append L (pe_zeros n)
  · simpa using pe_append R (pe_zeros m)
theorem padF (L R : List Bool) (n m : Nat) :
    ZE (F (L++rep [false] n) (R++rep [false] m)) (F L R) :=
  pad 5 (false::false::L) R n m
theorem padA (L R : List Bool) (n m : Nat) :
    ZE (A (L++rep [false] n) (R++rep [false] m)) (A L R) :=
  pad 0 (false::false::L) R n m

-- Exact primitive macro identities, arbitrary untouched suffixes.
theorem r0 (X Y : List Bool) :
    run0 table 6 (F (true::true::X) Y) = some (F X (false::true::Y)) := rfl
theorem r1 (X Y : List Bool) :
    run0 table 5 (F (true::false::true::X) Y) = some (F X (true::true::true::Y)) := rfl
theorem r2 (X Y : List Bool) :
    run0 table 9 (F (true::false::false::X) (false::Y)) = some (F (false::true::true::true::X) Y) := rfl
theorem r4 (X Y : List Bool) :
    run0 table 6 (F (false::X) (true::false::Y)) = some (F (false::true::true::X) Y) := rfl
theorem r5 (X Y : List Bool) :
    run0 table 7 (F (false::X) (true::true::Y)) = some (F (true::true::X) (false::Y)) := rfl
theorem r6 (X Y : List Bool) :
    run0 table 5 (F (false::X) (false::Y)) = some (A (true::true::X) Y) := rfl
theorem r7 (X Y : List Bool) :
    run0 table 4 (A X (true::false::Y)) = some (F (false::false::X) Y) := rfl
theorem r8 (X Y : List Bool) :
    run0 table 5 (A X (true::true::Y)) = some (F (false::X) (false::Y)) := rfl
theorem r9 (X Y : List Bool) :
    run0 table 5 (A X (false::true::false::Y)) = some (F (true::true::false::X) Y) := rfl
theorem r13 (X Y : List Bool) :
    run0 table 8 (A X (false::false::false::false::Y)) = some (F (true::true::true::false::X) Y) := rfl

theorem pop (n : Nat) (X Y : List Bool) :
    F (o n ++ X) Y ~~> F X (p n ++ Y) := by
  apply exactR (t:=6*n) _ (Nat.zero_le _)
  exact sweepL table 5 [false,false] [] O P 6 r0 n X Y

theorem push (n : Nat) (X Y : List Bool) :
    F (false::X) (q n ++ Y) ~~> F (false::(o n ++ X)) Y := by
  apply exactR (t:=6*n) _ (Nat.zero_le _)
  exact sweepR table 5 [false,false,false] [] Q O 6 r4 n X Y

theorem rot (n : Nat) (Y : List Bool) :
    true::(p n ++ false::Y) = q (n+1) ++ Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    change true::false::(true::(p n ++ false::Y)) = true::false::(q (n+1)++Y)
    rw [ih]

theorem evenPair (n : Nat) (X Y : List Bool) :
    F (false::(o n ++ false::X)) (true::true::Y) ~~>
      F (false::(o n ++ false::true::true::X)) Y := by
  calc
    _ ~~> F (o (n+1) ++ false::X) (false::Y) :=
      exactR (r5 (o n ++ false::X) Y) (by decide)
    _ ~~> F (false::X) (p (n+1) ++ false::Y) := pop (n+1) _ _
    _ ~~> A (true::true::X) (true::(p n ++ false::Y)) :=
      exactR (r6 X (true::(p n ++ false::Y))) (by decide)
    _ ~~> F (false::false::true::true::X) (q n ++ Y) := by
      rw [rot]
      exact exactR (r7 (true::true::X) (q n ++ Y)) (by decide)
    _ ~~> _ := push n (false::true::true::X) Y

theorem oddPair (n : Nat) (Y : List Bool) :
    F (false::(o n ++ [true])) (true::true::Y) ~~>
      F (false::(o (n+2) ++ [true])) Y := by
  calc
    _ ~~> F (o (n+1) ++ [true]) (false::Y) :=
      exactR (r5 (o n ++ [true]) Y) (by decide)
    _ ~~> F [true] (p (n+1) ++ false::Y) := pop (n+1) _ _
    _ ~~> F [true,false,false] (p (n+1) ++ false::Y) :=
      by
      have h := padF [true] (p (n+1) ++ false::Y) 2 0
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> F [false,true,true,true] (true::(p n ++ false::Y)) :=
      exactR (r2 [] (true::(p n ++ false::Y))) (by decide)
    _ ~~> _ := by
      rw [rot]
      have h := push (n+1) [true,true,true] Y
      have e : o (n+1) ++ [true,true,true] = o (n+2) ++ [true] := by
        change rep O (n+1) ++ [true,true,true] = rep O (n+2) ++ [true]
        rw [show n+2=n+1+1 by omega,reps_add O (n+1) 1,List.append_assoc]; rfl
      rw [e] at h
      exact h

theorem evenPairs (n k : Nat) (W Y : List Bool) :
    F (false::(o n ++ false::W)) (o k ++ Y) ~~>
      F (false::(o n ++ false::(o k ++ W))) Y := by
  induction k generalizing W with
  | zero => exact eqR (ze_refl _)
  | succ k ih =>
    have h := evenPair n W (o k ++ Y)
    have h' := ih (true::true::W)
    have e : o k ++ true::true::W = o (k+1) ++ W := by
      change rep O k ++ true::true::W = rep O (k+1) ++ W
      rw [reps_add,List.append_assoc]; rfl
    rw [e] at h'
    exact comp h h'

def B (j : Nat) : List Bool := p j ++ [true,true,true]
theorem openPacket (j : Nat) (W Y : List Bool) :
    F (false::W) (B (j+2) ++ Y) ~~>
      F (false::(o j ++ false::true::true::W)) (true::true::true::true::Y) := by
  calc
    _ ~~> A (true::true::W) (true::false::true::(p j ++ true::true::true::Y)) := by
      simpa [B,rep,List.append_assoc] using
        (exactR (k:=0) (r6 W (true::false::true::(p j ++ true::true::true::Y))) (by decide))
    _ ~~> F (false::false::true::true::W) (true::(p j ++ true::true::true::Y)) :=
      exactR (r7 _ _) (by decide)
    _ ~~> _ := by
      have e : true::(p j ++ true::true::true::Y) = q j ++ true::true::true::true::Y := by
        induction j with
        | zero => rfl
        | succ j ih =>
          simp only [rep,List.append_assoc]
          change true::false::(true::(p j ++ true::true::true::Y)) =
            true::false::(q j ++ true::true::true::true::Y)
          rw [ih]
      rw [e]
      exact push j _ _

theorem packet (j : Nat) (W Y : List Bool) :
    F (false::W) (B (j+2) ++ Y) ~~>
      F (false::(o j ++ false::(o 3 ++ W))) Y := by
  have h := openPacket j W Y
  have h' := evenPairs j 2 (true::true::W) Y
  exact comp h h'

theorem endP (W : List Bool) :
    F (false::W) P ~~> A (true::true::false::true::true::W) [] := by
  calc
    _ ~~> A (true::true::W) [true] := exactR (r6 W [true]) (by decide)
    _ ~~> A (true::true::W) [true,false] := by
      have h := padA (true::true::W) [true] 0 1
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> F (false::false::true::true::W) [] := exactR (r7 _ []) (by decide)
    _ ~~> F (false::false::true::true::W) [false] := by
      have h := padF (false::false::true::true::W) [] 0 1
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> _ := exactR (r6 (false::true::true::W) []) (by decide)


theorem oneComm (n : Nat) (X : List Bool) :
    true::(o n ++ X) = o n ++ true::X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    change true::true::(true::(o n ++ X)) = true::true::(o n ++ true::X)
    rw [ih]

theorem scanOne (n : Nat) (X R : List Bool) :
    F (true::false::(o (n+1) ++ false::X)) R ~~>
      F (true::false::X) (B n ++ R) := by
  calc
    _ ~~> F (true::(o n ++ false::X)) (true::true::true::R) :=
      exactR (r1 (true::(o n ++ false::X)) R) (by decide)
    _ ~~> _ := by
      rw [oneComm n (false::X)]
      unfold B
      rw [List.append_assoc]
      exact pop n (true::false::X) (true::true::true::R)

def bigEnc : List Nat → List Bool → List Bool
  | [],W => W
  | n::ns,W => o (n+4) ++ false::bigEnc ns W

def bigPackets : List Nat → List Bool → List Bool
  | [],R => R
  | n::ns,R => bigPackets ns (B (n+3) ++ R)

theorem scanBig (xs : List Nat) (W R : List Bool) :
    F (true::false::bigEnc xs W) R ~~>
      F (true::false::W) (bigPackets xs R) := by
  induction xs generalizing R with
  | nil => exact eqR (ze_refl _)
  | cons n ns ih =>
    exact comp (scanOne (n+3) (bigEnc ns W) R) (ih (B (n+3) ++ R))

theorem startA (W : List Bool) :
    A W [] ~~>+ F (true::false::W) P := by
  have hp := padA W [] 0 4
  have h0 : A W [] ~~> A W [false,false,false,false] := by
    simp only [rep,List.append_nil] at hp
    exact eqR hp
  have h1 : A W [false,false,false,false] ~~>+ F (true::true::true::false::W) [] :=
    exactR (r13 W []) (by decide)
  have h2 := pop 1 (true::false::W) []
  have h := comp (comp h0 h1) h2
  exact h

def terminal (b : Bool) : List Bool := if b then o 9 ++ [true] else o 3
def resetWord (b : Bool) : List Bool := if b then o 7 ++ false::o 3 else o 6 ++ [true]
theorem terminal6 (R : List Bool) :
    F (true::false::o 3) R ~~> F (false::(o 6 ++ [true])) R := by
  calc
    _ ~~> F (o 2 ++ [true]) (true::true::true::R) := exactR (r1 _ R) (by decide)
    _ ~~> F [true] (p 2 ++ true::true::true::R) := pop 2 [true] _
    _ ~~> F [true,false,false] (p 2 ++ true::true::true::R) := by
      have h := padF [true] (p 2 ++ true::true::true::R) 2 0
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> F [false,true,true,true] (true::(p 1 ++ true::true::true::R)) :=
      exactR (r2 [] _) (by decide)
    _ ~~> F (false::(o 2 ++ [true])) (o 2 ++ R) :=
      exactR (r4 [true,true,true] _) (by decide)
    _ ~~> F (false::(o 4 ++ [true])) (o 1 ++ R) := oddPair 2 _
    _ ~~> _ := oddPair 4 R

theorem terminal19 (R : List Bool) :
    F (true::false::(o 9 ++ [true])) R ~~>
      F (false::(o 7 ++ false::o 3)) R := by
  calc
    _ ~~> F (o 9) (true::true::true::R) := exactR (r1 _ R) (by decide)
    _ ~~> F [] (p 9 ++ true::true::true::R) := pop 9 [] _
    _ ~~> F [false] (p 9 ++ true::true::true::R) := by
      have h := padF [] (p 9 ++ true::true::true::R) 1 0
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> A [true,true] (true::(p 8 ++ true::true::true::R)) :=
      exactR (r6 [] _) (by decide)
    _ ~~> F [false,false,true,true] (true::(p 7 ++ true::true::true::R)) :=
      exactR (r7 [true,true] _) (by decide)
    _ ~~> F (false::(o 7 ++ false::true::true::[])) (o 2 ++ R) :=
      push 7 [false,true,true] _
    _ ~~> _ := evenPairs 7 2 [true,true] R

theorem terminalReset (b : Bool) (R : List Bool) :
    F (true::false::terminal b) R ~~> F (false::resetWord b) R := by
  cases b
  · exact terminal6 R
  · exact terminal19 R

def nextTail (b : Bool) (xs : List Nat) : List Nat :=
  if b then xs ++ [6] else xs
theorem bigEnc_append (xs ys : List Nat) (W : List Bool) :
    bigEnc (xs++ys) W = bigEnc xs (bigEnc ys W) := by
  induction xs with
  | nil => rfl
  | cons n ns ih => simp only [List.cons_append,bigEnc,ih]

theorem resetEq (b : Bool) (xs : List Nat) :
    bigEnc xs (o 3 ++ resetWord b) = bigEnc (nextTail b xs) (terminal (!b)) := by
  cases b
  · rfl
  · change bigEnc xs (o 3 ++ resetWord true) = bigEnc (xs++[6]) (terminal false)
    rw [bigEnc_append]
    rfl

theorem decodeBig (xs : List Nat) (c : Nat) (W R : List Bool) :
    F (false::W) (bigPackets (c::xs) R) ~~>
      F (false::(o (c+1) ++ false::bigEnc xs (o 3 ++ W))) R := by
  induction xs generalizing c R with
  | nil => exact packet (c+1) W R
  | cons m ms ih =>
    have h := ih m (B (c+3) ++ R)
    have h' := packet (c+1) (o (m+1) ++ false::bigEnc ms (o 3 ++ W)) R
    have e : o 3 ++ (o (m+1) ++ false::bigEnc ms (o 3 ++ W)) =
        bigEnc (m::ms) (o 3 ++ W) := by
      change rep O 3 ++ (rep O (m+1) ++ false::bigEnc ms (o 3 ++ W)) =
        rep O (m+4) ++ false::bigEnc ms (o 3 ++ W)
      rw [← List.append_assoc,← reps_add]
      congr 2
      omega
    rw [e] at h'
    exact comp h h'

theorem decodeTail (c : Nat) (xs : List Nat) (b : Bool) (R : List Bool) :
    F (false::resetWord b) (bigPackets (c::xs) R) ~~>
      F (false::(o (c+1) ++ false::bigEnc (nextTail b xs) (terminal (!b)))) R := by
  have h := decodeBig xs c (resetWord b) R
  rw [resetEq] at h
  exact h

theorem finishAreg (a : Nat) (W : List Bool) :
    F (false::W) (B (a+2) ++ P) ~~>
      A (o 1 ++ false::(o (a+1) ++ false::(o 3 ++ W))) [] := by
  exact comp (packet a W P) (endP (o a ++ false::(o 3 ++ W)))

theorem gapPair (W Y : List Bool) :
    F (false::W) (false::true::true::Y) ~~>
      F (false::true::true::W) (false::Y) := by
  exact comp (exactR (k:=0) (r6 W (true::true::Y)) (by decide))
    (exactR (k:=0) (r8 (true::true::W) Y) (by decide))

theorem gapPairs (k : Nat) (W Y : List Bool) :
    F (false::W) (false::(o k ++ Y)) ~~>
      F (false::(o k ++ W)) (false::Y) := by
  induction k generalizing W with
  | zero => exact eqR (ze_refl _)
  | succ k ih =>
    have h := gapPair W (o k ++ Y)
    have h' := ih (true::true::W)
    have e : o k ++ true::true::W = o (k+1) ++ W := by
      change rep O k ++ true::true::W = rep O (k+1) ++ W
      rw [reps_add O k 1,List.append_assoc]; rfl
    rw [e] at h'
    exact comp h h'

theorem finishA4 (W : List Bool) :
    F (false::W) (B 1 ++ P) ~~>
      A (o 1 ++ false::(o 4 ++ W)) [] := by
  calc
    _ ~~> F (false::(o 2 ++ W)) [false,false,true] := gapPairs 2 W P
    _ ~~> A (o 3 ++ W) [false,true] := exactR (r6 (o 2 ++ W) P) (by decide)
    _ ~~> A (o 3 ++ W) [false,true,false] := by
      have h := padA (o 3 ++ W) [false,true] 0 1
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> F (true::true::false::(o 3 ++ W)) [] := exactR (r9 _ []) (by decide)
    _ ~~> F (false::(o 3 ++ W)) P := exactR (r0 _ []) (by decide)
    _ ~~> _ := endP (o 3 ++ W)

theorem finishBreg (a : Nat) (W : List Bool) :
    F (false::W) (B (a+2) ++ (B 0 ++ P)) ~~>
      A (o (a+3) ++ false::(o 4 ++ W)) [] := by
  calc
    _ ~~> F (false::(o a ++ false::true::true::W))
        (o 3 ++ [true,false,true]) := openPacket a W (B 0 ++ P)
    _ ~~> F (false::(o a ++ false::(o 4 ++ W))) [true,false,true] :=
      evenPairs a 3 (true::true::W) [true,false,true]
    _ ~~> F (false::(o (a+1) ++ false::(o 4 ++ W))) [true] :=
      exactR (r4 _ [true]) (by decide)
    _ ~~> F (false::(o (a+1) ++ false::(o 4 ++ W))) [true,false] := by
      have h := padF (false::(o (a+1) ++ false::(o 4 ++ W))) [true] 0 1
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> F (false::(o (a+2) ++ false::(o 4 ++ W))) [] :=
      exactR (r4 _ []) (by decide)
    _ ~~> F (false::(o (a+2) ++ false::(o 4 ++ W))) [false] := by
      have h := padF (false::(o (a+2) ++ false::(o 4 ++ W))) [] 0 1
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> _ := exactR (r6 _ []) (by decide)

theorem finishB4 (W : List Bool) :
    F (false::W) (B 1 ++ (B 0 ++ P)) ~~>
      A (o 2 ++ false::(o 4 ++ W)) [] := by
  calc
    _ ~~> F (false::(o 3 ++ W)) [false,true,false,true] :=
      gapPairs 3 W (true::P)
    _ ~~> A (o 4 ++ W) [true,false,true] := exactR (r6 _ [true,false,true]) (by decide)
    _ ~~> F (false::false::(o 4 ++ W)) [true] := exactR (r7 _ [true]) (by decide)
    _ ~~> F (false::false::(o 4 ++ W)) [true,false] := by
      have h := padF (false::false::(o 4 ++ W)) [true] 0 1
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> F (false::(o 1 ++ false::(o 4 ++ W))) [] := exactR (r4 _ []) (by decide)
    _ ~~> F (false::(o 1 ++ false::(o 4 ++ W))) [false] := by
      have h := padF (false::(o 1 ++ false::(o 4 ++ W))) [] 0 1
      simp only [rep,List.append_nil] at h
      exact eqR h
    _ ~~> _ := exactR (r6 _ []) (by decide)

theorem finishB2 (c : Nat) (W : List Bool) :
    F (false::W) (B (c+3) ++ (B 0 ++ (B 0 ++ P))) ~~>
      A (o 1 ++ false::(o (c+2) ++ false::(o 6 ++ W))) [] := by
  calc
    _ ~~> F (false::(o (c+1) ++ false::true::true::W)) (o 5 ++ P) :=
      openPacket (c+1) W (B 0 ++ (B 0 ++ P))
    _ ~~> F (false::(o (c+1) ++ false::(o 6 ++ W))) P :=
      evenPairs (c+1) 5 (true::true::W) P
    _ ~~> _ := endP (o (c+1) ++ false::(o 6 ++ W))


def prefL (d : Bool) (a : Nat) (W : List Bool) : List Bool :=
  if d then o 1 ++ false::(o (a+1) ++ false::W)
  else o (a+2) ++ false::W

def prefR (d : Bool) (a : Nat) : List Bool :=
  if d then B a ++ (B 0 ++ P) else B (a+1) ++ P

def C (d : Bool) (a : Nat) (xs : List Nat) (b : Bool) : Z0 :=
  A (prefL d a (bigEnc xs (terminal b))) []

theorem scanPref (d : Bool) (a : Nat) (W : List Bool) :
    F (true::false::prefL d a W) P ~~> F (true::false::W) (prefR d a) := by
  cases d
  · exact scanOne (a+1) W P
  · exact comp (scanOne 0 (o (a+1) ++ false::W) P)
      (scanOne a W (B 0 ++ P))

theorem scanEpoch (d : Bool) (a : Nat) (xs : List Nat) (b : Bool) :
    C d a xs b ~~>+ F (false::resetWord b) (bigPackets xs (prefR d a)) := by
  exact comp (comp (comp (startA _) (scanPref d a (bigEnc xs (terminal b))))
    (scanBig xs (terminal b) (prefR d a))) (terminalReset b _)

theorem tailCons (b : Bool) (c : Nat) (xs : List Nat) :
    nextTail b (c::xs) = c::nextTail b xs := by cases b <;> rfl

theorem joinRuns (k n : Nat) (W : List Bool) :
    o k ++ (o n ++ W) = o (k+n) ++ W := by
  change rep O k ++ (rep O n ++ W) = rep O (k+n) ++ W
  rw [← List.append_assoc,← reps_add]

theorem advAreg (a c : Nat) (xs : List Nat) (b : Bool) :
    C false (a+1) (c::xs) b ~~>+ C true a (nextTail b (c::xs)) (!b) := by
  let W := bigEnc (nextTail b xs) (terminal (!b))
  have h := scanEpoch false (a+1) (c::xs) b
  have h' := decodeTail c xs b (prefR false (a+1))
  have hh := comp (comp h h') (finishAreg a (o (c+1) ++ false::W))
  have e : o 3 ++ (o (c+1) ++ false::W) = o (c+4) ++ false::W := by
    rw [joinRuns]; congr 2; omega
  rw [e] at hh
  rw [tailCons]
  exact hh

theorem advA4 (c : Nat) (xs : List Nat) (b : Bool) :
    C false 0 (c::xs) b ~~>+ C true (c+4) (nextTail b xs) (!b) := by
  let W := bigEnc (nextTail b xs) (terminal (!b))
  have h := scanEpoch false 0 (c::xs) b
  have h' := decodeTail c xs b (prefR false 0)
  have hh := comp (comp h h') (finishA4 (o (c+1) ++ false::W))
  have e : o 4 ++ (o (c+1) ++ false::W) = o (c+4+1) ++ false::W := by
    rw [joinRuns]; congr 2; omega
  rw [e] at hh
  exact hh

theorem advBreg (a c : Nat) (xs : List Nat) (b : Bool) :
    C true (a+1) (c::xs) b ~~>+ C false a (nextTail b ((c+1)::xs)) (!b) := by
  let W := bigEnc (nextTail b xs) (terminal (!b))
  have h := scanEpoch true (a+1) (c::xs) b
  have h' := decodeTail c xs b (prefR true (a+1))
  have hf : F (false::(o (c+1) ++ false::W)) (prefR true (a+1)) ~~>
      A (o (a+2) ++ false::(o 4 ++ (o (c+1) ++ false::W))) [] := by
    cases a with
    | zero => exact finishB4 _
    | succ a => exact finishBreg a _
  have hh := comp (comp h h') hf
  have e : o 4 ++ (o (c+1) ++ false::W) = o (c+1+4) ++ false::W := by
    rw [joinRuns]; congr 2; omega
  rw [e] at hh
  rw [tailCons]
  exact hh

theorem advB2 (c d : Nat) (xs : List Nat) (b : Bool) :
    C true 0 (c::d::xs) b ~~>+ C true (c+1) (nextTail b ((d+3)::xs)) (!b) := by
  let W := bigEnc (nextTail b xs) (terminal (!b))
  have h := scanEpoch true 0 (c::d::xs) b
  have h' := decodeTail d xs b (B (c+3) ++ (B 0 ++ (B 0 ++ P)))
  have hh := comp (comp h h') (finishB2 c (o (d+1) ++ false::W))
  have e : o 6 ++ (o (d+1) ++ false::W) = o (d+3+4) ++ false::W := by
    rw [joinRuns]; congr 2; omega
  rw [e] at hh
  rw [tailCons]
  exact hh


theorem lenTail (b : Bool) (xs : List Nat) :
    (nextTail b xs).length = xs.length + (if b then 1 else 0) := by
  cases b <;> simp [nextTail]

theorem nextEpoch (d : Bool) (a : Nat) (xs : List Nat) (b : Bool)
    (hlen : 2 ≤ xs.length) :
    ∃ d' a' ys, C d a xs b ~~>+ C d' a' ys (!b) ∧
      (xs.length + (if b then 1 else 0) ≤ ys.length ∨
       (xs.length + (if b then 1 else 0) ≤ ys.length+1 ∧ d'=true ∧ 0<a')) := by
  cases xs with
  | nil => simp at hlen
  | cons c xs =>
    cases d
    · cases a with
      | zero =>
        refine ⟨true,c+4,nextTail b xs,advA4 c xs b,Or.inr ⟨?_,rfl,by omega⟩⟩
        rw [lenTail]; simp only [List.length_cons]; omega
      | succ a =>
        refine ⟨true,a,nextTail b (c::xs),advAreg a c xs b,Or.inl ?_⟩
        rw [lenTail]; exact Nat.le_refl _
    · cases a with
      | zero =>
        cases xs with
        | nil => simp at hlen
        | cons e xs =>
          refine ⟨true,c+1,nextTail b ((e+3)::xs),advB2 c e xs b,Or.inr ⟨?_,rfl,by omega⟩⟩
          rw [lenTail]; simp only [List.length_cons]; omega
      | succ a =>
        refine ⟨false,a,nextTail b ((c+1)::xs),advBreg a c xs b,Or.inl ?_⟩
        rw [lenTail]; simp only [List.length_cons]; omega

theorem pairAdvance (d : Bool) (a : Nat) (xs : List Nat)
    (hlen : 3 ≤ xs.length) :
    ∃ d' a' ys, xs.length ≤ ys.length ∧ C d a xs false ~~>+ C d' a' ys false := by
  obtain ⟨e,k,us,h1,hcase⟩ := nextEpoch d a xs false (by omega)
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at hcase
  rcases hcase with hn | ⟨hx,he,hk⟩
  · obtain ⟨f,l,vs,h2,hcase2⟩ := nextEpoch e k us true (by omega)
    simp only [ite_true] at hcase2
    refine ⟨f,l,vs,?_,comp h1 (weaken h2)⟩
    rcases hcase2 with h | ⟨h,_,_⟩ <;> omega
  · subst e
    cases k with
    | zero => omega
    | succ k =>
      cases us with
      | nil => simp at hx; omega
      | cons c us =>
        refine ⟨false,k,nextTail true ((c+1)::us),?_,comp h1 (weaken (advBreg k c us true))⟩
        rw [lenTail]; simp only [ite_true,List.length_cons] at hx ⊢
        omega

def Good (z : Z0) : Prop :=
  ∃ d a xs, 3 ≤ xs.length ∧ ZE (C d a xs false) z

theorem next {z : Z0} (hg : Good z) :
    ∃ t z', 0<t ∧ run0 table t z = some z' ∧ Good z' := by
  obtain ⟨d,a,xs,hlen,he⟩ := hg
  obtain ⟨e,k,ys,hys,t,w,ht,hr,hw⟩ := pairAdvance d a xs hlen
  obtain ⟨z',hz',hz⟩ := run_equiv table t he hr
  exact ⟨t,z',by omega,hz',e,k,ys,by omega,ze_trans hw hz⟩


theorem seed : run0 table 18074 ⟨0,[],[]⟩ = some (C true 16 [6,6,6,6,6] false) := by rfl

theorem prefixes (n : Nat) :
    ∃ t z, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Good z := by
  induction n with
  | zero =>
    exact ⟨18074,_,by omega,seed,true,16,[6,6,6,6,6],by decide,ze_refl _⟩
  | succ n ih =>
    obtain ⟨t,z,ht,hr,hg⟩ := ih
    obtain ⟨s,w,hs,hw,hg'⟩ := next hg
    exact ⟨t+s,w,by omega,join0 hr hw,hg'⟩
#print axioms advAreg
#print axioms advA4
#print axioms advBreg
#print axioms advB2
#print axioms pairAdvance
#print axioms prefixes

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro a
  obtain ⟨t,z,ha,hr,_⟩ := prefixes a
  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map project = some z :=
    (run_project table t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun table t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some w =>
    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start w h
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent32Raw30OneREZeroLAR44
