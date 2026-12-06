import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent7D116F0Ternary
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,false,4⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,true,5⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨false,true,0⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨false,false,0⟩)
  | 4, true => some (some ⟨true,false,0⟩)
  | 5, false => none
  | 5, true => some (some ⟨false,true,2⟩)
  | _, _ => none

abbrev G (n : Nat) := rep (w "1110") n
abbrev H (n : Nat) := rep (w "0111") n
abbrev J (n : Nat) := rep (w "0001") n
abbrev K (n : Nat) := rep (w "1000") n
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def D (L : List Bool) : Z0 := ⟨3,w "0000"++L,[]⟩
def Reach (x y : Z0) : Prop := ∃ k, 0<k ∧ run0 table k x = some y

private theorem join {a b c : Z0} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,g⟩ := g
  exact ⟨k+l,by omega,join0 h g⟩

private theorem rotate (a b : List Bool) (n : Nat) :
    rep (a++b) n ++ a = a ++ rep (b++a) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [ih]

private theorem leftSweep (n : Nat) (L R : List Bool) :
    run0 table (4*n) (A (G n++L) R) = some (A L (H n++R)) := by
  simpa only [A,List.nil_append] using
    sweepL table 0 [] [] (w "1110") (w "0111") 4
      (by intro L R; rfl) n L R

private theorem rightSweep (n : Nat) (L R : List Bool) :
    run0 table (4*n) (A (w "0000"++L) (G n++R)) =
      some (A (w "0000"++(K n++L)) R) := by
  simpa only [A,List.nil_append,List.append_assoc] using
    sweepR table 0 (w "0000") [] (w "1110") (w "1000") 4
      (by intro L R; rfl) n L R

private theorem toA (n : Nat) (L : List Bool) :
    Reach (D (G (n+1)++L)) (A L (H (n+1)++w "0000")) := by
  have h : run0 table 8 (D (G (n+1)++L)) =
      some (A (G n++L) (w "01110000")) := by rfl
  have hs := leftSweep n L (w "01110000")
  have hz : H n++w "01110000" = H (n+1)++w "0000" := by
    change H n++((w "0111")++w "0000") = _
    rw [← List.append_assoc, rep_snoc]
    rfl
  rw [hz] at hs
  exact ⟨8+4*n,by omega,join0 h hs⟩

private theorem fromA (n : Nat) (L : List Bool) :
    Reach (A (w "0000"++(true::L)) (G n++w "000"))
      (D (w "1001"++(J n++L))) := by
  have hs := rightSweep n (true::L) (w "000")
  have hr : K n++w "1" = w "1"++J n := rotate (w "1") (w "000") n
  have he : K n++true::L = true::(J n++L) := by
    change K n++((w "1")++L) = _
    rw [← List.append_assoc,hr,List.append_assoc]
    rfl
  rw [he] at hs
  have h : run0 table 11 (A (w "0000"++(true::(J n++L))) (w "000")) =
      some (D (w "1001"++(J n++L))) := by rfl
  exact ⟨4*n+11,by omega,join0 hs h⟩

private theorem hRotate (n : Nat) :
    H n++w "0000" = false::(G n++w "000") := by
  change H n++((w "0")++w "000") = _
  have hr : H n++w "0" = w "0"++G n := rotate (w "0") (w "111") n
  rw [← List.append_assoc,hr,List.append_assoc]
  rfl

private theorem hHead (n : Nat) :
    H (n+1)++w "0000" = w "01110"++(G n++w "000") := by
  change w "0111"++(H n++w "0000") = _
  rw [hRotate]
  rfl

private theorem r1 (n : Nat) (L : List Bool) :
    Reach (D (G (n+1)++(w "1001"++L)))
      (D (w "1001"++(J n++(w "0111"++L)))) := by
  have h := toA n (w "1001"++L)
  rw [hHead] at h
  have h9 : run0 table 9 (A (w "1001"++L) (w "01110"++(G n++w "000"))) =
      some (A (w "00001"++(w "0111"++L)) (G n++w "000")) := by rfl
  exact join (join h ⟨9,by decide,h9⟩) (fromA n (w "0111"++L))

private theorem r2 (n : Nat) (L : List Bool) :
    Reach (D (G (n+1)++(w "11110"++L)))
      (D (w "1001"++(J n++(w "01101"++L)))) := by
  have h := toA n (w "11110"++L)
  rw [hHead] at h
  have h17 : run0 table 17 (A (w "11110"++L) (w "01110"++(G n++w "000"))) =
      some (A (w "00001"++(w "01101"++L)) (G n++w "000")) := by rfl
  exact join (join h ⟨17,by decide,h17⟩) (fromA n (w "01101"++L))

/-- The ternary recursive carry consumes an arbitrary number of lower
blocks and preserves the entire higher suffix. -/
theorem carry (n : Nat) (L : List Bool) :
    Reach (D (w "1001"++(J n++false::L)))
      (D (G (n+1)++true::L)) := by
  induction n generalizing L with
  | zero => exact ⟨48,by decide,by rfl⟩
  | succ n ih =>
    have h1 := ih (w "001"++false::L)
    have h2 := r1 n (false::L)
    have h3 := ih (w "1110"++L)
    have h4 := r2 n L
    have h5 := ih (w "1101"++L)
    have hi : J (n+1)++false::L = J n++(w "0001"++false::L) := by
      rw [← List.append_assoc,rep_snoc]
      rfl
    have hf : G (n+1)++(w "11101"++L) = G (n+2)++true::L := by
      change G (n+1)++(w "1110"++true::L) = _
      rw [← List.append_assoc,rep_snoc]
      rfl
    rw [hi]
    have h := join (join (join (join h1 h2) h3) h4) h5
    change Reach (D (w "1001"++(J n++(w "0001"++false::L))))
      (D (G (n+1)++(w "11101"++L))) at h
    rw [hf] at h
    exact h

def root (n : Nat) : Z0 := A [] (w "11011"++(H n++w "0000"))
def middle (n : Nat) : Z0 := A [] (w "110111"++(H n++w "0000"))

private theorem prep1 (n : Nat) :
    Reach (root (n+1)) (D (w "1001"++(J n++w "011011"))) := by
  unfold root
  rw [hRotate]
  have h : run0 table 26 (A [] (w "11011"++false::(G (n+1)++w "000"))) =
      some (A (w "00001011011") (G n++w "000")) := by rfl
  exact join ⟨26,by decide,h⟩ (fromA n (w "011011"))

private theorem prep2 (n : Nat) :
    Reach (middle (n+1)) (D (w "1001"++(J n++w "0110111"))) := by
  unfold middle
  rw [hRotate]
  have h : run0 table 39 (A [] (w "110111"++false::(G (n+1)++w "000"))) =
      some (A (w "000010110111") (G n++w "000")) := by rfl
  exact join ⟨39,by decide,h⟩ (fromA n (w "0110111"))

theorem first (n : Nat) : Reach (root n) (middle n) := by
  cases n with
  | zero => exact ⟨43,by decide,by rfl⟩
  | succ n =>
    have h := join (prep1 n) (carry n (w "11011"))
    have h' : Reach (root (n+1)) (D (G (n+2)++w "11")) := by
      have hh : G (n+1)++w "111011" = G (n+2)++w "11" := by
        change G (n+1)++(w "1110"++w "11") = _
        rw [← List.append_assoc,rep_snoc]
        rfl
      change Reach _ (D (G (n+1)++w "111011")) at h
      rw [hh] at h
      exact h
    have hs := toA (n+1) (w "11")
    have he : run0 table 2 (A (w "11") (H (n+2)++w "0000")) =
        some (middle (n+1)) := by rfl
    exact join (join h' hs) ⟨2,by decide,he⟩

theorem second (n : Nat) : Reach (middle n) (root (n+1)) := by
  cases n with
  | zero => exact ⟨65,by decide,by rfl⟩
  | succ n =>
    have h := join (prep2 n) (carry n (w "110111"))
    have h' : Reach (middle (n+1)) (D (G (n+2)++w "111")) := by
      have hh : G (n+1)++w "1110111" = G (n+2)++w "111" := by
        change G (n+1)++(w "1110"++w "111") = _
        rw [← List.append_assoc,rep_snoc]
        rfl
      change Reach _ (D (G (n+1)++w "1110111")) at h
      rw [hh] at h
      exact h
    have hs := toA (n+1) (w "111")
    have he : run0 table 11 (A (w "111") (H (n+2)++w "0000")) =
        some (root (n+2)) := by rfl
    exact join (join h' hs) ⟨11,by decide,he⟩

theorem growth (n : Nat) : Reach (root n) (root (n+1)) :=
  join (first n) (second n)

private theorem entry : run0 table 46 ⟨0,[],[]⟩ = some (root 0) := by rfl

theorem arbitrary (k : Nat) : ∃ t n, k≤t ∧
    run0 table t ⟨0,[],[]⟩ = some (root n) := by
  induction k with
  | zero => exact ⟨46,0,by omega,entry⟩
  | succ k ih =>
    obtain ⟨t,n,ht,hr⟩ := ih
    obtain ⟨j,hj,hg⟩ := growth n
    exact ⟨t+j,n+1,by omega,join0 hr hg⟩

open BB6Coverage.Agent50Zipper in
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,ht,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (root k) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl


#print axioms carry
#print axioms first
#print axioms second
#print axioms arbitrary
#print axioms never
end BB6.Agent7D116F0Ternary
