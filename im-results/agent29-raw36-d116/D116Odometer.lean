import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D116Odometer
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,true,5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,false,1⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨false,true,0⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,false,1⟩)
  | 4, true => some (some ⟨true,true,4⟩)
  | 5, false => some (some ⟨false,true,4⟩)
  | 5, true => none
  | _, _ => none


abbrev Z (n : Nat) := rep [false] n
abbrev O (n : Nat) := rep [true] n
abbrev P (n : Nat) := rep (w "110") n
abbrev J (n : Nat) := rep (w "011") n
abbrev K (n : Nat) := rep (w "001") n
abbrev M (n : Nat) := rep (w "100") n
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def F (n m : Nat) (R : List Bool) : Z0 :=
  E (false::(O (n+1)++(w "010"++(P (m+1)++[true])))) R

private theorem rotP (m : Nat) :
    P (m+1)++[true] = w "11"++(J m++w "01") := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show P (m+2) = w "110"++P (m+1) by rfl, List.append_assoc, ih]
    rfl

private theorem rotK (m : Nat) (S : List Bool) :
    true::(K m++(w "01"++S)) = M m++(w "101"++S) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change true::false::false::true::(K m++(w "01"++S)) =
      true::false::false::(M m++(w "101"++S))
    rw [ih]

private theorem enterShort (L R : List Bool) :
    run0 table 5 (E (w "01010"++L) R) =
      some (E (w "0110"++L) (true::R)) := by rfl
private theorem enterLong (k : Nat) (L R : List Bool) :
    run0 table (1+k+9) (E (false::(O (k+2)++(w "010"++L))) R) =
      some (E (w "0110"++L) (false::(Z k++true::R))) := by
  have he : O (k+2)++(w "010"++L) = O k++(w "11010"++L) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true::(O (k+2)++(w "010"++L)) = true::(O k++(w "11010"++L))
      rw [ih]
  have h : run0 table 1 (E (false::(O (k+2)++(w "010"++L))) R) =
      some (B (O (k+2)++(w "010"++L)) (true::R)) := by rfl
  have h1 := sweepL table 1 [] [] [true] [false] 1
    (by intro L R; rfl) k (w "11010"++L) (true::R)
  rw [he] at h
  have h1' : run0 table k (B (O k++(w "11010"++L)) (true::R)) =
      some (B (w "11010"++L) (Z k++true::R)) := by
    simpa only [B,List.nil_append,Nat.one_mul] using h1
  have h2 : run0 table 9 (B (w "11010"++L) (Z k++true::R)) =
      some (E (w "0110"++L) (false::(Z k++true::R))) := by rfl
  rw [he]
  exact join0 (join0 h h1') h2

/-- Entire back-and-forth sweep adds one 110 packet and returns to a
    single scanned 1, without inspecting the saved right-hand suffix. -/
theorem sweep (m : Nat) (S : List Bool) :
    run0 table (10+11*m+11+13+5*(m+1)+5)
      (E (w "0110"++(P (m+1)++[true])) S) =
      some (E (w "1010"++(P (m+2)++[true])) S) := by
  have h : run0 table 10 (E (w "011011"++(J m++w "01")) S) =
      some (E (w "0111"++(J m++w "01")) (w "01"++S)) := by rfl
  have hs := sweepL table 4 (w "0111") [] (w "011") (w "001") 11
    (by intro L R; rfl) m (w "01") (w "01"++S)
  have hs' : run0 table (11*m) (E (w "0111"++(J m++w "01")) (w "01"++S)) =
      some (E (w "011101") (K m++(w "01"++S))) := by
    simp only [List.nil_append,List.append_assoc] at hs
    exact hs
  have he : run0 table 11 (E (w "011101") (K m++(w "01"++S))) =
      some (E (w "011") (K (m+1)++(w "01"++S))) := by rfl
  have hb : run0 table 13 (E (w "011") (K (m+1)++(w "01"++S))) =
      some (E (w "00101") (M (m+1)++(w "101"++S))) := by
    rw [← rotK]
    rfl
  have hr := sweepR table 4 (w "0010") [] (w "100") (w "110") 5
    (by intro L R; rfl) (m+1) [true] (w "101"++S)
  have hr' : run0 table (5*(m+1)) (E (w "00101") (M (m+1)++(w "101"++S))) =
      some (E (w "0010"++(P (m+1)++[true])) (w "101"++S)) := by
    simp only [List.nil_append,List.append_assoc] at hr
    exact hr
  have hf : run0 table 5 (E (w "0010"++(P (m+1)++[true])) (w "101"++S)) =
      some (E (w "1010"++(P (m+2)++[true])) S) := by rfl
  rw [rotP]
  exact join0 (join0 (join0 (join0 (join0 h hs') he) hb) hr') hf

private theorem one_snoc (n : Nat) (L : List Bool) :
    O (n+1)++true::L = O (n+2)++L := by
  have h := rep_snoc [true] (n+1)
  have h' : (O (n+1)++[true])++L = O (n+2)++L :=
    congrArg (fun x => x++L) h
  simp only [List.append_assoc] at h'
  exact h'

/-- The scan of a finite binary suffix always terminates: no assumption
    about its numeric value, number of carries or padding is required. -/
theorem finish (L R : List Bool) :
    ∃ n S t, 0<t ∧ run0 table t (E (true::L) R) =
      some (E (false::(O (n+1)++L)) S) := by
  induction R generalizing L with
  | nil => exact ⟨0,[],1,by omega,rfl⟩
  | cons b R ih =>
    cases b
    · exact ⟨0,R,1,by omega,rfl⟩
    · obtain ⟨n,S,t,ht,h⟩ := ih (true::L)
      have h0 : run0 table 1 (E (true::L) (true::R)) =
          some (E (true::true::L) R) := by rfl
      have h1 := join0 h0 h
      rw [one_snoc] at h1
      exact ⟨n+1,S,1+t,by omega,h1⟩

theorem growth (n m : Nat) (R : List Bool) :
    ∃ n' S t, 0<t ∧ run0 table t (F n m R) = some (F n' (m+1) S) := by
  cases n with
  | zero =>
    have h := enterShort (P (m+1)++[true]) R
    have hs := sweep m (true::R)
    obtain ⟨n',S,t,ht,hf⟩ := finish (w "010"++(P (m+2)++[true])) (true::R)
    exact ⟨n',S,_,by omega,join0 (join0 h hs) hf⟩
  | succ n =>
    have h := enterLong n (P (m+1)++[true]) R
    have hs := sweep m (false::(Z n++true::R))
    obtain ⟨n',S,t,ht,hf⟩ := finish (w "010"++(P (m+2)++[true])) (false::(Z n++true::R))
    exact ⟨n',S,_,by omega,join0 (join0 h hs) hf⟩

noncomputable def controls : Nat → Nat × List Bool
  | 0 => (0,[])
  | k+1 =>
      let p := controls k
      let g := growth p.1 (k+2) p.2
      (Classical.choose g,Classical.choose (Classical.choose_spec g))
noncomputable def family (k : Nat) := F (controls k).1 (k+2) (controls k).2
private theorem entry : run0 table 98 ⟨0,[],[]⟩ = some (family 0) := by rfl
private theorem growFamily (k : Nat) :
    ∃ t,0<t ∧ run0 table t (family k) = some (family (k+1)) := by
  exact Classical.choose_spec (Classical.choose_spec (growth (controls k).1 (k+2) (controls k).2))
noncomputable def cost (k : Nat) : Nat := Classical.choose (growFamily k)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 98 cost entry
    (fun n => (Classical.choose_spec (growFamily n)).1)
    (fun n => (Classical.choose_spec (growFamily n)).2) m hm
#print axioms sweep
#print axioms finish
#print axioms growth
#print axioms never
end BB6.Agent29D116Odometer
