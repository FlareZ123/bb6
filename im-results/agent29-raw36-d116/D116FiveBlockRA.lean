import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D116FiveBlockRA
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨false,true,5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨true,true,0⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => none
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,true,5⟩)
  | 4, true => some (some ⟨false,false,4⟩)
  | 5, false => some (some ⟨true,false,0⟩)
  | 5, true => some (some ⟨false,true,5⟩)
  | _, _ => none

abbrev Z (n : Nat) := rep [false] n
abbrev O (n : Nat) := rep [true] n
def A (n : Nat) (R : List Bool) : Z0 :=
  ⟨2,false::(O (5*n+4)++w "00"),R⟩
def B (n : Nat) (R : List Bool) : Z0 :=
  ⟨2,false::(O (5*n+6)++w "00"),R⟩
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
private theorem scan (n : Nat) (L R : List Bool) :
    run0 table n (E (O n++L) R) = some (E L (Z n++R)) := by
  simpa only [E,List.nil_append,Nat.one_mul] using
    sweepL table 4 [] [] [true] [false] 1 (by intro L R; rfl) n L R
private theorem enterB (n : Nat) (R : List Bool) :
    run0 table 4 (B n (false::R)) =
      some (E (O (5*n+5)++w "00") (w "100"++R)) := by rfl
private theorem enterBRoot (n : Nat) :
    run0 table 4 (B n []) =
      some (E (O (5*n+5)++w "00") (w "100")) := by rfl
private theorem enterA (n : Nat) (R : List Bool) :
    run0 table 4 (A (n+1) (false::R)) =
      some (E (O (5*n+8)++w "00") (w "100"++R)) := by rfl
private theorem enterARoot (n : Nat) :
    run0 table 4 (A (n+1) []) =
      some (E (O (5*n+8)++w "00") (w "100")) := by rfl
private theorem exit (R : List Bool) :
    run0 table 9 (E (w "00") (Z 5++R)) = some (A 0 R) := by rfl

private theorem resetCore (a : Nat) (R : List Bool) :
    run0 table ((a+5)+9) (E (O (a+5)++w "00") (w "100"++R)) =
      some (A 0 (Z a++(w "100"++R))) := by
  have h := scan (a+5) (w "00") (w "100"++R)
  rw [show a+5=5+a by omega,zadd,List.append_assoc] at h
  have hj := join0 h (exit (Z a++(w "100"++R)))
  rw [show 5+a=a+5 by omega] at hj
  exact hj

theorem resetB (n : Nat) (R : List Bool) :
    Path (B n (false::R)) (A 0 (Z (5*n)++(w "100"++R))) :=
  path (join0 (enterB n R) (resetCore (5*n) R))
private theorem resetBRoot (n : Nat) :
    run0 table (4+((5*n+5)+9)) (B n []) =
      some (A 0 (Z (5*n)++w "100")) :=
  join0 (enterBRoot n) (resetCore (5*n) [])
theorem resetA (n : Nat) (R : List Bool) :
    Path (A (n+1) (false::R)) (A 0 (Z (5*n)++(w "000100"++R))) := by
  have h := join0 (enterA n R) (resetCore (5*n+3) R)
  rw [zadd,List.append_assoc] at h
  exact path h
private theorem resetARoot (n : Nat) :
    Path (A (n+1) []) (A 0 (Z (5*n)++w "000100")) := by
  have h := join0 (enterARoot n) (resetCore (5*n+3) [])
  rw [zadd,List.append_assoc] at h
  exact path h

private theorem baseE (R : List Bool) :
    Path (A 0 (w "00"++R)) (B 0 R) := by exact ⟨18,rfl⟩
private theorem popA (n : Nat) (R : List Bool) :
    Path (A n (w "10000"++R)) (A (n+1) R) := by exact ⟨9,rfl⟩
private theorem popB (n : Nat) (R : List Bool) :
    Path (A n (w "1001000"++R)) (B (n+1) R) := by exact ⟨11,rfl⟩
private theorem popARoot (n : Nat) :
    Path (A n (w "100")) (A (n+1) []) := by exact ⟨9,rfl⟩
private theorem popBRoot (n : Nat) :
    Path (A n (w "100100")) (B (n+1) []) := by exact ⟨11,rfl⟩

def Low (n : Nat) : Prop :=
  ∀ R, Path (A 0 (Z (5*n)++R)) (A n R)
def End00 (n : Nat) : Prop :=
  ∀ R, Path (A 0 (Z (5*n)++(w "00"++R))) (B n R)

private theorem lowNext (n : Nat) (d : Low n) (e : End00 n) :
    Low (n+1) := by
  intro R
  rw [show 5*(n+1)=5*n+5 by omega,zadd,List.append_assoc]
  exact trans (trans (trans
    (e (w "000"++R))
    (resetB n (w "00"++R)))
    (d (w "10000"++R)))
    (popA n R)

private theorem endNext (n : Nat) (d : Low n) (e : End00 n)
    (dl : Low (n+1)) : End00 (n+1) := by
  intro R
  exact trans (trans (trans (trans (trans
    (dl (w "00"++R))
    (resetA n (false::R)))
    (e (w "01000"++R)))
    (resetB n (w "1000"++R)))
    (d (w "1001000"++R)))
    (popB n R)

theorem drain (n : Nat) : Low n ∧ End00 n := by
  induction n with
  | zero => exact ⟨by intro R; exact ⟨0,rfl⟩,baseE⟩
  | succ n ih =>
    have d := lowNext n ih.1 ih.2
    exact ⟨d,endNext n ih.1 ih.2 d⟩

def family (n : Nat) := B n []
theorem growth (n : Nat) :
    ∃ t, 0<t ∧ run0 table t (family n) = some (family (n+1)) := by
  have h := resetBRoot n
  have h' : Path (A 0 (Z (5*n)++w "100")) (family (n+1)) := by
    exact trans (trans (trans (trans (trans (trans
      ((drain n).1 (w "100"))
      (popARoot n))
      (resetARoot n))
      ((drain n).2 (w "0100")))
      (resetB n (w "100")))
      ((drain n).1 (w "100100")))
      (popBRoot n)
  obtain ⟨t,ht⟩ := h'
  exact ⟨4+((5*n+5)+9)+t,by omega,join0 h ht⟩
private theorem entry : run0 table 35 ⟨0,[],[]⟩ = some (family 0) := by rfl
noncomputable def cost (n : Nat) : Nat := Classical.choose (growth n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 35 cost entry
    (fun n => (Classical.choose_spec (growth n)).1)
    (fun n => (Classical.choose_spec (growth n)).2) m hm
#print axioms drain
#print axioms growth
#print axioms never
end BB6.Agent29D116FiveBlockRA
