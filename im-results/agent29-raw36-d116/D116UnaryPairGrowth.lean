import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D116UnaryPairGrowth
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

inductive V where
  | r10 | r21 | r22 | r23 | r24
  deriving DecidableEq, Repr

def table (v : V) : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some (match v with | .r10 => ⟨false,false,4⟩ | _ => ⟨true,true,0⟩))
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨true,false,1⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some (match v with | .r10 => ⟨false,true,5⟩ | _ => ⟨false,true,0⟩))
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, true => some (some (match v with
    | .r10 => ⟨true,false,0⟩
    | .r21 | .r22 => ⟨false,false,5⟩
    | _ => ⟨true,false,5⟩))
  | 5, false => some (some (match v with
    | .r10 | .r24 => ⟨true,true,1⟩
    | .r21 | .r22 => ⟨true,true,0⟩
    | .r23 => ⟨true,false,1⟩))
  | 5, true => some (some (match v with
    | .r10 => ⟨true,true,5⟩
    | .r21 => ⟨true,false,4⟩
    | .r22 => ⟨true,true,3⟩
    | _ => ⟨false,false,4⟩))
  | _, _ => none

def B (l r : List Bool) : Z0 := ⟨1,l,r⟩
def C (l r : List Bool) : Z0 := ⟨2,l,r⟩
def E (l r : List Bool) : Z0 := ⟨4,l,r⟩
def scanState (v : V) : Fin 6 := match v with | .r10 => 5 | _ => 0
def Q (v : V) (l r : List Bool) : Z0 := ⟨scanState v,l,r⟩
abbrev I (n : Nat) : List Bool := rep [true] n
abbrev W (n : Nat) : List Bool := rep (w "01") n
def T (j : Nat) : List Bool := I j ++ w "00"

def Path (v : V) (a b : Z0) : Prop := ∃ k, run0 (table v) k a = some b
theorem path {v : V} {a b : Z0} {k : Nat}
    (h : run0 (table v) k a = some b) : Path v a b := ⟨k,h⟩
theorem trans {v : V} {a b c : Z0} (h : Path v a b) (g : Path v b c) : Path v a c := by
  obtain ⟨k,h⟩ := h
  obtain ⟨j,g⟩ := g
  exact path (join0 h g)

private theorem ones_add (a b : Nat) : I (a+b) = I a ++ I b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::I (a+b) = true::(I a++I b)
    exact congrArg (List.cons true) ih

private theorem frame_eq (n : Nat) : I (2*n) = rep (w "11") n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    change true::true::I (2*n) = true::true::rep (w "11") n
    exact congrArg (fun xs => true::true::xs) ih

private theorem leftScan (v : V) (n : Nat) (L R : List Bool) :
    Path v (B (I n++L) R) (B L (I n++R)) := by
  apply path
  simpa only [B,List.nil_append,Nat.one_mul] using
    sweepL (table v) 1 [] [] [true] [true] 1
      (by intro L R; cases v <;> rfl) n L R

private theorem rightScan (v : V) (n : Nat) (L R : List Bool) :
    Path v (Q v (true::L) (I n++R)) (Q v (true::(I n++L)) R) := by
  apply path
  simpa only [Q,List.nil_append,List.cons_append,Nat.one_mul] using
    sweepR (table v) (scanState v) [true] [] [true] [true] 1
      (by intro L R; cases v <;> rfl) n L R

private theorem bridge (v : V) (L R : List Bool) :
    Path v (B (false::L) (w "11"++R)) (Q v (w "101"++L) R) := by
  refine ⟨2,?_⟩
  cases v <;> rfl
private theorem bridgeEmpty (v : V) (R : List Bool) :
    Path v (B [] (w "11"++R)) (Q v (w "101") R) := by
  refine ⟨2,?_⟩
  cases v <;> rfl
private theorem endPair (v : V) (L R : List Bool) :
    Path v (Q v (true::L) (w "01"++R)) (B (w "111"++L) R) := by
  refine ⟨2,?_⟩
  cases v <;> rfl
private theorem endTerm (v : V) (L : List Bool) :
    Path v (Q v (true::L) (w "00")) (C (w "0111"++L) []) := by
  refine ⟨3,?_⟩
  cases v <;> rfl

/-- Consume one pair on the right, growing both unary frames. -/
theorem pair (v : V) (a : Nat) (L R : List Bool) :
    Path v (B (I (a+2)++false::L) (w "01"++R))
      (B (I (a+3)++false::true::L) R) := by
  exact trans (trans (trans
    (leftScan v (a+2) (false::L) (w "01"++R))
    (bridge v L (I a++(w "01"++R))))
    (rightScan v a (w "01"++L) (w "01"++R)))
    (endPair v (I a++(w "01"++L)) R)

private theorem pairEmpty (v : V) (a : Nat) (R : List Bool) :
    Path v (B (I (a+2)) (w "01"++R)) (B (I (a+3)++w "01") R) := by
  have h := leftScan v (a+2) [] (w "01"++R)
  simp only [List.append_nil] at h
  exact trans (trans (trans h
    (bridgeEmpty v (I a++(w "01"++R))))
    (rightScan v a (w "01") (w "01"++R)))
    (endPair v (I a++w "01") R)

private theorem pairExtraEmpty (v : V) (k : Nat) (R : List Bool) :
    Path v (B (I (k+1)) (w "11"++(w "01"++R)))
      (B (I (k+4)++w "01") R) := by
  have h := leftScan v (k+1) [] (w "11"++(w "01"++R))
  simp only [List.append_nil] at h
  have hw : I (k+1)++(w "11"++(w "01"++R)) =
      w "11"++(I (k+1)++(w "01"++R)) := by
    have hh : I (k+1)++w "11" = w "11"++I (k+1) := by
      change I (k+1)++I 2 = I 2++I (k+1)
      rw [← ones_add, ← ones_add]
      congr 1
      omega
    simpa only [List.append_assoc] using congrArg (fun xs => xs++(w "01"++R)) hh
  rw [hw] at h
  exact trans (trans (trans h
    (bridgeEmpty v (I (k+1)++(w "01"++R))))
    (rightScan v (k+1) (w "01") (w "01"++R)))
    (endPair v (I (k+1)++w "01") R)

private theorem terminal (v : V) (a j : Nat) (L : List Bool) :
    Path v (B (I (a+2)++false::L) (T j))
      (C (false::(I (a+j+3)++false::true::L)) []) := by
  have h := trans (leftScan v (a+2) (false::L) (T j))
    (bridge v L (I a++T j))
  have hw : I a++T j = I (a+j)++w "00" := by
    simp only [T,ones_add,List.append_assoc]
  rw [hw] at h
  exact trans (trans h (rightScan v (a+j) (w "01"++L) (w "00")))
    (endTerm v (I (a+j)++(w "01"++L)))

/-- Induction over the number of unprocessed 01 pairs. -/
theorem chain (v : V) (a k : Nat) (L R : List Bool) :
    Path v (B (I (a+2)++false::L) (W k++R))
      (B (I (a+k+2)++false::(I k++L)) R) := by
  induction k generalizing a L R with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    have h := trans (pair v a L (W k++R)) (ih (a+1) (true::L) R)
    rw [show a+1+k+2=a+(k+1)+2 by omega] at h
    have hw : I k++true::L=I (k+1)++L := by
      change I k++true::L=true::(I k++L)
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        congrArg (fun xs => xs++L) (rep_snoc [true] k)
    rw [hw] at h
    exact h

private theorem finishAfter (v : V) (a k j : Nat) :
    Path v (B (I (a+2)++w "01") (W k++T j))
      (C (false::(I (a+k+j+3)++false::I (k+2))) []) := by
  have h := chain v a k [true] (T j)
  have hw : I k++[true]=I (k+1) := rep_snoc [true] k
  rw [hw] at h
  exact trans h (terminal v (a+k) j (I (k+1)))

private theorem finishNormal (v : V) (a k j : Nat) :
    Path v (B (I (a+2)) (W (k+1)++T j))
      (C (false::(I (a+1+k+j+3)++false::I (k+2))) []) :=
  trans (pairEmpty v a (W k++T j)) (finishAfter v (a+1) k j)

def X (n : Nat) : Z0 := C (false::(I (2*n+2)++false::I n)) []
def digit (v : V) : List Bool := match v with
  | .r21 | .r22 => w "10"
  | _ => w "01"
def prepCost (v : V) : Nat := match v with | .r22 => 4 | _ => 2

private theorem start (v : V) (n : Nat) :
    run0 (table v) 4 (X n) =
      some (E (true::(rep (w "11") n++false::I n)) (w "100")) := by
  unfold X
  rw [show 2*n+2=2*n+2 by rfl]
  change run0 (table v) 4 (C (w "011"++(I (2*n)++false::I n)) []) = _
  rw [frame_eq]
  cases v <;> rfl

private theorem prepSweep (v : V) (n : Nat) (L R : List Bool) :
    Path v (E (true::(rep (w "11") n++L)) R)
      (E (true::L) (rep (digit v) n++R)) := by
  apply path
  simpa only [E,List.nil_append,List.cons_append] using
    sweepL (table v) 4 [true] [] (w "11") (digit v) (prepCost v)
      (by intro L R; cases v <;> rfl) n L R

def prepared (v : V) (n : Nat) : Z0 := match v with
  | .r10 | .r24 => B (I (n+2)) (W n++w "100")
  | .r21 | .r22 => B (I (n+3)) (W n++w "00")
  | .r23 => B (I n) (w "11"++(W n++w "100"))

private theorem rot (n : Nat) :
    rep (w "10") n++w "100" = true::(W n++w "00") := by
  have h := congrArg (fun xs => xs++w "00") (rotate true [false] n).symm
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

private theorem prepExit (v : V) (n : Nat) :
    Path v (E (w "10"++I n) (rep (digit v) n++w "100")) (prepared v n) := by
  cases v with
  | r10 => exact ⟨2,rfl⟩
  | r21 =>
    change Path V.r21 (E (w "10"++I n) (rep (w "10") n++w "100")) _
    rw [rot]
    exact ⟨3,rfl⟩
  | r22 =>
    change Path V.r22 (E (w "10"++I n) (rep (w "10") n++w "100")) _
    rw [rot]
    exact ⟨3,rfl⟩
  | r23 => exact ⟨2,rfl⟩
  | r24 => exact ⟨2,rfl⟩

private theorem prep (v : V) (n : Nat) :
    Path v (E (true::(rep (w "11") n++false::I n)) (w "100")) (prepared v n) :=
  trans (prepSweep v n (false::I n) (w "100")) (prepExit v n)

private theorem finishPrepared (v : V) (k : Nat) :
    Path v (prepared v (k+1)) (X (k+2)) := by
  cases v with
  | r10 =>
    have h := finishNormal V.r10 (k+1) k 1
    rw [show k+1+1+k+1+3=2*(k+2)+2 by omega] at h
    exact h
  | r21 =>
    have h := finishNormal V.r21 (k+2) k 0
    rw [show k+2+1+k+0+3=2*(k+2)+2 by omega] at h
    exact h
  | r22 =>
    have h := finishNormal V.r22 (k+2) k 0
    rw [show k+2+1+k+0+3=2*(k+2)+2 by omega] at h
    exact h
  | r23 =>
    have h := trans (pairExtraEmpty V.r23 k (W k++T 1)) (finishAfter V.r23 (k+2) k 1)
    rw [show k+2+k+1+3=2*(k+2)+2 by omega] at h
    exact h
  | r24 =>
    have h := finishNormal V.r24 (k+1) k 1
    rw [show k+1+1+k+1+3=2*(k+2)+2 by omega] at h
    exact h

theorem rootGrowth (v : V) (k : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t (X (k+1)) = some (X (k+2)) := by
  obtain ⟨t,h⟩ := trans (prep v (k+1)) (finishPrepared v k)
  exact ⟨4+t,by omega,join0 (start v (k+1)) h⟩

def entry (v : V) : Nat := match v with
  | .r10 => 16 | .r21 | .r22 => 18 | .r23 => 14 | .r24 => 16
private theorem entry_ok (v : V) :
    run0 (table v) (entry v) ⟨0,[],[]⟩ = some (X 1) := by
  cases v <;> rfl
noncomputable def cost (v : V) (k : Nat) : Nat := Classical.choose (rootGrowth v k)
theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (fun n => X (n+1)) (entry v) (cost v) (entry_ok v)
    (fun n => (Classical.choose_spec (rootGrowth v n)).1)
    (fun n => (Classical.choose_spec (rootGrowth v n)).2) m hm
#print axioms rootGrowth
#print axioms never
namespace R10
def table := BB6.Agent29D116UnaryPairGrowth.table .r10
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116UnaryPairGrowth.never .r10 m hm
#print axioms never
end R10
namespace R21
def table := BB6.Agent29D116UnaryPairGrowth.table .r21
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116UnaryPairGrowth.never .r21 m hm
#print axioms never
end R21
namespace R22
def table := BB6.Agent29D116UnaryPairGrowth.table .r22
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116UnaryPairGrowth.never .r22 m hm
#print axioms never
end R22
namespace R23
def table := BB6.Agent29D116UnaryPairGrowth.table .r23
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116UnaryPairGrowth.never .r23 m hm
#print axioms never
end R23
namespace R24
def table := BB6.Agent29D116UnaryPairGrowth.table .r24
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116UnaryPairGrowth.never .r24 m hm
#print axioms never
end R24
end BB6.Agent29D116UnaryPairGrowth
