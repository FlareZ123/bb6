import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCOneLARuns
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Literal 1RB0LC1RC0RE0RD1LC1LB1LA---1RF1RA1LF.
    E0 is the only hole. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,false,5⟩)
  | _,_ => none

def O (n : Nat) : List Bool := rep [true] n
def F (L R : List Bool) : Z0 := ⟨5,false::L,R⟩

theorem ones_add (a b : Nat) : O (a+b) = O a ++ O b := by
  induction a with
  | zero => simp [O,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true :: O (a+b) = true :: (O a ++ O b)
    rw [ih]

theorem transferFirst (R : List Bool) :
    run0 table 9 (F [true] (true::R)) =
      some (F [true,false,true] R) := by rfl

theorem transferOne (L R : List Bool) :
    run0 table 9 (F (true::false::L) (true::R)) =
      some (F (true::false::true::L) R) := by rfl

theorem transfer (n : Nat) (L R : List Bool) :
    run0 table (9*n) (F (true::false::L) (O n ++ R)) =
      some (F (true::false::(O n ++ L)) R) := by
  have h := sweepR table 5 [false,true,false] [] [true] [true] 9
    (by intro L R; exact transferOne L R) n L R
  simpa only [F,O,List.cons_append,List.nil_append,List.append_assoc] using h

theorem rootTransfer (n : Nat) (R : List Bool) :
    run0 table (9+9*n) (F [true] (O (n+1) ++ R)) =
      some (F (true::false::O (n+1)) R) := by
  have h := join0 (transferFirst (O n ++ R)) (transfer n [true] R)
  have he : O n ++ [true] = O (n+1) := rep_snoc [true] n
  rw [he] at h
  exact h

theorem leftSweep (n : Nat) (L R : List Bool) :
    run0 table n ⟨2,O n ++ L,R⟩ = some ⟨2,L,O n ++ R⟩ := by
  have h := sweepL table 2 [] [] [true] [true] 1
    (by intro L R; rfl) n L R
  simpa only [O,List.nil_append,Nat.one_mul] using h

def pad (L : Option (List Bool)) : List Bool :=
  match L with
  | none => []
  | some U => false::U

/-- Pop a stored left run of length n+2, and prepend it to the right,
    decreasing the previous right run by one. The older stack may be
    separated by an explicit zero or be the implicit blank tape. -/
theorem collapse (n : Nat) (L : Option (List Bool)) (R : List Bool) :
    run0 table (n+12) (F (O (n+2) ++ pad L) (true::R)) =
      some (F (true::L.getD []) (O (n+2) ++ false::R)) := by
  have h1 : run0 table 2 (F (O (n+2) ++ pad L) (true::R)) =
      some ⟨2,O (n+3) ++ pad L,false::R⟩ := by rfl
  have h2 := leftSweep (n+3) (pad L) (false::R)
  have h3 : run0 table 7 ⟨2,pad L,O (n+3) ++ false::R⟩ =
      some (F (true::L.getD []) (O (n+2) ++ false::R)) := by
    cases L <;> rfl
  have h := join0 (join0 h1 h2) h3
  rw [show 2+(n+3)+7=n+12 by omega] at h
  exact h

theorem skipTwo (L R : List Bool) :
    run0 table 4 (F (true::false::L) (false::true::true::false::R)) =
      some (F (true::false::true::true::true::false::L) R) := by rfl

theorem turnBlank (L : List Bool) :
    run0 table 19 (F (true::false::L) []) =
      some (F (true::L) (O 5)) := by rfl

theorem turnLong (n : Nat) (L R : List Bool) :
    run0 table 19 (F (true::false::L) (false::(O (n+4) ++ R))) =
      some (F (true::L) (O 3 ++ false::(O (n+2) ++ R))) := by
  have h1 : run0 table 6 (F (true::false::L) (false::(O (n+4) ++ R))) =
      some (F (O 3 ++ false::L) (O (n+3) ++ R)) := by rfl
  have h2 := collapse 1 (some L) (O (n+2) ++ R)
  exact join0 h1 h2

/-- Right tape run encoding: one zero between runs, no trailing zero. -/
def bits : List Nat → List Bool
  | [] => []
  | a::xs => O a ++ (if xs.isEmpty then [] else false::bits xs)
def sep (xs : List Nat) : List Bool :=
  if xs.isEmpty then [] else false::bits xs

/-- Recursive safe tail language. A 3 may occur as the second element
    of a pair, but never as the inspected delimiter. -/
inductive Good : List Nat → Prop where
  | nil : Good []
  | large (n : Nat) {xs : List Nat} : Good xs → Good ((n+4)::xs)
  | pair (n : Nat) {xs : List Nat} : Good xs → Good (2::(n+2)::xs)

def Walk (a b : Z0) : Prop :=
  ∃ k, 0 < k ∧ run0 table k a = some b

theorem ofRun {a b : Z0} {k : Nat}
    (h : run0 table k a = some b) (hk : 0 < k) : Walk a b :=
  ⟨k,hk,h⟩

theorem walkTrans {a b c : Z0} (h : Walk a b) (g : Walk b c) :
    Walk a c := by
  obtain ⟨n,hn,hr⟩ := h
  obtain ⟨k,hk,hs⟩ := g
  exact ⟨n+k,by omega,join0 hr hs⟩

/-- Process the entire safe tail, then pop one stored run. The new
    right tail is itself Good. The old left frame is untouched. -/
theorem process (xs : List Nat) (hg : Good xs) :
    ∃ ys, Good ys ∧ ∀ (a : Nat) (L : Option (List Bool)),
      Walk (F (true::false::(O (a+1) ++ pad L)) (sep xs))
        (F (true::L.getD []) (O (a+2) ++ sep ys)) := by
  induction hg with
  | nil =>
    refine ⟨[4],Good.large 0 Good.nil,?_⟩
    intro a L
    have h1 := turnBlank (O (a+1) ++ pad L)
    have h2 := collapse a L (O 4)
    exact ofRun (join0 h1 h2) (by omega)
  | @large n xs hg ih =>
    refine ⟨2::(n+2)::xs,Good.pair n hg,?_⟩
    intro a L
    have h1 := turnLong n (O (a+1) ++ pad L) (sep xs)
    have h2 := collapse a L (O 2 ++ false::(O (n+2) ++ sep xs))
    exact ofRun (join0 h1 h2) (by omega)
  | @pair n xs hg ih =>
    obtain ⟨ys,hy,H⟩ := ih
    refine ⟨(n+5)::ys,Good.large (n+1) hy,?_⟩
    intro a L
    let S := O (a+1) ++ pad L
    have h1 := skipTwo S (O (n+2) ++ sep xs)
    have h2 := transfer (n+2) (O 3 ++ false::S) (sep xs)
    have he : O (n+2) ++ (O 3 ++ false::S) = O (n+5) ++ false::S := by
      rw [← List.append_assoc, ← ones_add]
    rw [he] at h2
    have h3 := H (n+4) (some S)
    have h4 := collapse a L (O (n+5) ++ sep ys)
    have w1 := ofRun (join0 h1 h2) (by omega)
    have w2 := walkTrans w1 h3
    exact walkTrans w2 (ofRun h4 (by omega))

def root (a : Nat) (xs : List Nat) : Z0 :=
  F [true] (O (a+1) ++ sep xs)

theorem epoch (a : Nat) (xs : List Nat) (hg : Good xs) :
    ∃ ys, Good ys ∧ Walk (root a xs) (root (a+1) ys) := by
  obtain ⟨ys,hy,H⟩ := process xs hg
  refine ⟨ys,hy,?_⟩
  have h1 := rootTransfer a (sep xs)
  have h2 := H a none
  simp only [pad,List.append_nil,Option.getD] at h2
  exact walkTrans (ofRun h1 (by omega)) h2

theorem entry : run0 table 16 ⟨0,[],[]⟩ = some (root 2 []) := by rfl

theorem arbitrarilyLive (k : Nat) :
    ∃ t, k ≤ t ∧ ∃ a xs, Good xs ∧
      run0 table t ⟨0,[],[]⟩ = some (root a xs) := by
  induction k with
  | zero => exact ⟨16,by omega,2,[],Good.nil,entry⟩
  | succ k ih =>
    obtain ⟨t,ht,a,xs,hg,hr⟩ := ih
    obtain ⟨ys,hy,n,hn,hs⟩ := epoch a xs hg
    exact ⟨t+n,by omega,a+1,ys,hy,join0 hr hs⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,a,xs,hg,hr⟩ := arbitrarilyLive n
  have hz : (zrun table t start).map project = some (root a xs) :=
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

#print axioms collapse
#print axioms process
#print axioms never
end BB6.Agent32Raw30OneLCOneLARuns
