import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D116TernaryFrame
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => none
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨true,true,5⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨true,true,0⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,false,1⟩)
  | 4, true => some (some ⟨false,false,4⟩)
  | 5, false => some (some ⟨true,false,4⟩)
  | 5, true => some (some ⟨false,true,1⟩)
  | _, _ => none

abbrev Z (n : Nat) := rep [false] n
abbrev O (n : Nat) := rep [true] n
def P (n : Nat) (R : List Bool) : Z0 :=
  ⟨2,false::(O (3*n+1)++w "01111"),R⟩
def Q (n : Nat) (R : List Bool) : Z0 :=
  ⟨2,O (3*n+2)++w "01111",R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def Path (a b : Z0) : Prop := ∃ k, run0 table k a = some b
theorem path {a b : Z0} {k : Nat}
    (h : run0 table k a = some b) : Path a b := ⟨k,h⟩
theorem trans {a b c : Z0} (h : Path a b) (g : Path b c) : Path a c := by
  obtain ⟨k,h⟩ := h
  obtain ⟨j,g⟩ := g
  exact path (join0 h g)

private theorem zadd (a b : Nat) : Z (a+b) = Z a++Z b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change false::Z (a+b) = false::(Z a++Z b)
    exact congrArg (List.cons false) ih
private theorem oadd (a b : Nat) : O (a+b) = O a++O b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::O (a+b) = true::(O a++O b)
    exact congrArg (List.cons true) ih

private theorem scan (n : Nat) (L R : List Bool) :
    run0 table n (E (O n++L) R) = some (E L (Z n++R)) := by
  simpa only [E,List.nil_append,Nat.one_mul] using
    sweepL table 4 [] [] [true] [false] 1 (by intro L R; rfl) n L R

private theorem base (R : List Bool) :
    Path (P 0 (false::R)) (Q 0 (false::R)) := by exact ⟨14,rfl⟩

private theorem pop0 (n : Nat) (R : List Bool) :
    Path (Q n (w "000"++R)) (P (n+1) R) := by
  exact ⟨3,rfl⟩
private theorem pop1 (n : Nat) (R : List Bool) :
    Path (Q n (w "001"++R)) (Q (n+1) R) := by
  exact ⟨3,rfl⟩

private theorem enterP (n : Nat) (R : List Bool) :
    run0 table 4 (P (n+1) (false::R)) =
      some (E (O (3*n+3)++w "01111") (w "100"++R)) := by rfl
private theorem enterPRoot (n : Nat) :
    run0 table 4 (P (n+1) []) =
      some (E (O (3*n+3)++w "01111") (w "100")) := by rfl
private theorem enterQ (n : Nat) (R : List Bool) :
    run0 table 4 (Q n (w "010"++R)) =
      some (E (O (3*n+4)++w "01111") (true::R)) := by rfl
private theorem exit (R : List Bool) :
    run0 table 4 (E (w "01111") (false::false::R)) =
      some (P 0 R) := by rfl

theorem resetP (n : Nat) (R : List Bool) :
    Path (P (n+1) (false::R)) (P 0 (Z (3*n)++(w "0100"++R))) := by
  have h := join0 (enterP n R) (scan (3*n+3) (w "01111") (w "100"++R))
  rw [show 3*n+3=2+(3*n+1) by omega,zadd,List.append_assoc] at h
  have h2 := exit (Z (3*n+1)++(w "100"++R))
  have h3 := join0 h h2
  rw [show 3*n+1=3*n+1 by rfl,zadd,List.append_assoc] at h3
  exact path h3

private theorem resetPRoot (n : Nat) :
    run0 table (4+(3*n+3)+4) (P (n+1) []) =
      some (P 0 (Z (3*n)++w "0100")) := by
  have h := join0 (enterPRoot n) (scan (3*n+3) (w "01111") (w "100"))
  rw [show 3*n+3=2+(3*n+1) by omega,zadd,List.append_assoc] at h
  have h2 := exit (Z (3*n+1)++w "100")
  have h3 := join0 h h2
  rw [show 3*n+1=3*n+1 by rfl,zadd,List.append_assoc] at h3
  rw [show 2+(3*n+1)=3*n+3 by omega] at h3
  exact h3

theorem resetQ (n : Nat) (R : List Bool) :
    Path (Q n (w "010"++R)) (P 0 (Z (3*n)++(w "001"++R))) := by
  have h := join0 (enterQ n R) (scan (3*n+4) (w "01111") (true::R))
  rw [show 3*n+4=2+(3*n+2) by omega,zadd,List.append_assoc] at h
  have h2 := exit (Z (3*n+2)++true::R)
  have h3 := join0 h h2
  rw [show 3*n+2=3*n+2 by rfl,zadd,List.append_assoc] at h3
  exact path h3

theorem ready (n : Nat) (R : List Bool) :
    Path (P 0 (Z (3*n)++false::R)) (Q n (false::R)) := by
  induction n generalizing R with
  | zero => exact base R
  | succ n ih =>
    rw [show 3*(n+1)=3*n+3 by omega,zadd,List.append_assoc]
    exact trans (trans (trans (trans (trans (trans
      (ih (w "000"++R))
      (pop0 n (false::R)))
      (resetP n R))
      (ih (w "100"++R)))
      (resetQ n (false::R)))
      (ih (w "010"++R)))
      (pop1 n (false::R))

private theorem popRoot (n : Nat) :
    Path (Q n [false]) (P (n+1) []) := by exact ⟨3,rfl⟩

def family (k : Nat) := P (k+2) []
theorem growth (k : Nat) : ∃ t, 0<t ∧ run0 table t (family k) = some (family (k+1)) := by
  have h := resetPRoot (k+1)
  have h' : Path (P 0 (Z (3*(k+1))++w "0100")) (family (k+1)) := by
    exact trans (trans (trans (trans
      (ready (k+1) (w "100"))
      (resetQ (k+1) [false]))
      (ready (k+1) (w "010")))
      (pop1 (k+1) [false]))
      (popRoot (k+2))
  obtain ⟨t,ht⟩ := h'
  exact ⟨4+(3*(k+1)+3)+4+t,by omega,join0 h ht⟩
private theorem entry : run0 table 78 ⟨0,[],[]⟩ = some (family 0) := by rfl
noncomputable def cost (k : Nat) : Nat := Classical.choose (growth k)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 78 cost entry
    (fun n => (Classical.choose_spec (growth n)).1)
    (fun n => (Classical.choose_spec (growth n)).2) m hm
#print axioms ready
#print axioms growth
#print axioms never
end BB6.Agent29D116TernaryFrame
