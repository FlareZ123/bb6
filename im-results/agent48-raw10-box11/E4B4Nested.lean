import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E4B4Nested
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,0⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨true,false,5⟩)
  | _,_ => none

def P : List Bool := [true,true,false,false]
def O : List Bool := [true,true,false,true]
def I : List Bool := [true,true,true,false]
def Q : List Bool := [false,false,true,true]
def U : List Bool := [true,true,true,true,true]
def ZB : List Bool := [false,false,false,false,false]

def aEven (j : Nat) (L : List Bool) : Z0 :=
  ⟨0,[false] ++ rep P j ++ L,[]⟩
def aOdd (j : Nat) (L : List Bool) : Z0 :=
  ⟨0,[false] ++ rep P j ++ [true,true] ++ L,[]⟩

theorem pair_rotate (n : Nat) :
    [true,true] ++ rep Q n = rep P n ++ [true,true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    change P ++ ([true,true] ++ rep Q n) = P ++ (rep P n ++ [true,true])
    rw [ih]

theorem prefix_left (j : Nat) (L : List Bool) :
    run0 table (2+6*j) (aEven j L) =
      some ⟨2,[true]++L,[true]++rep O j⟩ := by
  have h0 : run0 table 2 (aEven j L) =
      some ⟨2,[true]++rep P j++L,[true]⟩ := by rfl
  have h1 : run0 table (6*j) ⟨2,[true]++rep P j++L,[true]⟩ =
      some ⟨2,[true]++L,[true]++rep O j⟩ := by
    simpa only [List.append_nil] using
      (sweepL table 2 [true] [true] P O 6 (by intro L R; rfl) j L [])
  exact join0 h0 h1

theorem prefix_right (j : Nat) (L : List Bool) :
    run0 table (4*j+2) ⟨0,[false]++L,[true]++rep O j⟩ =
      some (aOdd j L) := by
  have hr : [true] ++ rep O j = rep I j ++ [true] :=
    rotate true [true,true,false] j
  have h0 : run0 table (4*j) ⟨0,[false]++L,rep I j++[true]⟩ =
      some ⟨0,[false]++rep Q j++L,[true]⟩ := by
    simpa only [List.nil_append] using
      (sweepR table 0 [false] [] I Q 4 (by intro L R; rfl) j L [true])
  rw [← hr] at h0
  have h1 : run0 table 2 ⟨0,[false]++rep Q j++L,[true]⟩ =
      some ⟨0,[false]++([true,true]++rep Q j)++L,[]⟩ := by rfl
  rw [pair_rotate] at h1
  simpa only [aOdd,List.append_assoc] using join0 h0 h1

/-- Odd prefix: low zero block becomes a one, extending the alternating prefix. -/
theorem odd_step (j : Nat) (L : List Bool) :
    run0 table (20+10*j) (aOdd j (ZB++L)) =
      some (aEven (j+1) (U++L)) := by
  have h0 : run0 table (2+6*j) (aOdd j (ZB++L)) =
      some ⟨2,[true]++[true,true]++ZB++L,[true]++rep O j⟩ := by
    simpa only [aEven,aOdd,List.append_assoc] using
      prefix_left j ([true,true]++ZB++L)
  have h1 : run0 table 16 ⟨2,[true]++[true,true]++ZB++L,[true]++rep O j⟩ =
      some ⟨0,[false]++([false,false]++U++L),[true]++rep O j⟩ := by rfl
  have h2 := prefix_right j ([false,false]++U++L)
  have he : aOdd j ([false,false]++U++L) = aEven (j+1) (U++L) := by
    have hr : rep P j ++ P = rep P (j+1) := rep_snoc P j
    unfold aOdd aEven
    rw [← hr]
    simp only [List.append_assoc]
    rfl
  rw [he] at h2
  have h := join0 (join0 h0 h1) h2
  rwa [show (2+6*j)+16+(4*j+2)=20+10*j by omega] at h

/-- The leading one blocks are transferred to the right, with an untouched suffix. -/
theorem carry_start (j n : Nat) (L : List Bool) :
    run0 table ((2+6*j)+6+5*n) (aEven j (U++rep U n++L)) =
      some ⟨5,L,U++(rep U n++([false,true]++rep O j))⟩ := by
  have h0 := prefix_left j (U++rep U n++L)
  have h1 : run0 table 6 ⟨2,[true]++(U++rep U n++L),[true]++rep O j⟩ =
      some ⟨5,rep U n++L,U++([false,true]++rep O j)⟩ := by rfl
  have h2 : run0 table (5*n)
      ⟨5,rep U n++L,U++([false,true]++rep O j)⟩ =
      some ⟨5,L,rep U n++(U++([false,true]++rep O j))⟩ := by
    simpa only [List.nil_append] using
      (sweepL table 5 [] [] U U 5 (by intro L R; rfl) n L (U++([false,true]++rep O j)))
  have hr : rep U n++(U++([false,true]++rep O j)) =
      U++(rep U n++([false,true]++rep O j)) := by
    rw [← List.append_assoc,rep_snoc,List.append_assoc]
  rw [hr] at h2
  exact join0 (join0 h0 h1) h2

/-- Transfer the remaining one blocks back as zero blocks, then restore the prefix. -/
theorem carry_finish (j n : Nat) (L : List Bool) :
    run0 table (5*n+1+(4*j+2))
      ⟨0,[true,false,false,false,false]++U++L,rep U n++([false,true]++rep O j)⟩ =
      some (aOdd j (rep ZB (n+1)++U++L)) := by
  have h0 : run0 table (5*n)
      ⟨0,[true,false,false,false,false]++U++L,rep U n++([false,true]++rep O j)⟩ =
      some ⟨0,[true,false,false,false,false]++rep ZB n++(U++L),[false,true]++rep O j⟩ := by
    simpa only [List.nil_append,List.append_assoc] using
      (sweepR table 0 [true,false,false,false,false] [] U ZB 5
        (by intro L R; rfl) n (U++L) ([false,true]++rep O j))
  have h1 : run0 table 1
      ⟨0,[true,false,false,false,false]++rep ZB n++(U++L),[false,true]++rep O j⟩ =
      some ⟨0,[false]++(rep ZB (n+1)++U++L),[true]++rep O j⟩ := by
    have h : run0 table 1
        ⟨0,[true,false,false,false,false]++rep ZB n++(U++L),[false,true]++rep O j⟩ =
        some ⟨0,[false,false,false,false,false,false]++rep ZB n++(U++L),[true]++rep O j⟩ := by rfl
    simpa only [rep,ZB,List.append_assoc,List.cons_append,List.nil_append] using h
  exact join0 (join0 h0 h1) (prefix_right j (rep ZB (n+1)++U++L))

/-- Carry through a nonempty run of one blocks to the next zero block. -/
theorem even_carry (j n : Nat) (L : List Bool) :
    run0 table (26+10*j+10*n) (aEven j (U++rep U n++ZB++L)) =
      some (aOdd j (rep ZB (n+1)++U++L)) := by
  have h0 : run0 table ((2+6*j)+6+5*n)
      (aEven j (U++rep U n++ZB++L)) =
      some ⟨5,ZB++L,U++(rep U n++([false,true]++rep O j))⟩ := by
    simpa only [List.append_assoc] using carry_start j n (ZB++L)
  have h1 : run0 table 15 ⟨5,ZB++L,U++(rep U n++([false,true]++rep O j))⟩ =
      some ⟨0,[true,false,false,false,false]++U++L,rep U n++([false,true]++rep O j)⟩ := by rfl
  have h := join0 (join0 h0 h1) (carry_finish j n L)
  rwa [show ((2+6*j)+6+5*n)+15+(5*n+1+(4*j+2))=26+10*j+10*n by omega] at h

/-- Overflow on the blank left tail creates a new high one block. -/
theorem even_overflow (j n : Nat) :
    run0 table (26+10*j+10*n) (aEven j (U++rep U n)) =
      some (aOdd j (rep ZB (n+1)++U)) := by
  have h0 : run0 table ((2+6*j)+6+5*n) (aEven j (U++rep U n)) =
      some ⟨5,[],U++(rep U n++([false,true]++rep O j))⟩ := by
    simpa only [List.append_nil] using carry_start j n []
  have h1 : run0 table 15 ⟨5,[],U++(rep U n++([false,true]++rep O j))⟩ =
      some ⟨0,[true,false,false,false,false]++U++[],rep U n++([false,true]++rep O j)⟩ := by rfl
  have h := join0 (join0 h0 h1) (carry_finish j n [])
  rw [show ((2+6*j)+6+5*n)+15+(5*n+1+(4*j+2))=26+10*j+10*n by omega] at h
  simpa only [List.append_nil] using h

/-- Little-endian counter bits; the implicit high bit is always one. -/
def enc : List Bool → List Bool
  | [] => U
  | b::bs => (if b then U else ZB) ++ enc bs

def good (j : Nat) (bs : List Bool) : Z0 :=
  match bs with
  | false::_ => aOdd j (enc bs)
  | _ => aEven j (enc bs)

theorem enc_rep (b : Bool) (n : Nat) (bs : List Bool) :
    enc (List.replicate n b ++ bs) = rep (if b then U else ZB) n ++ enc bs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,enc,rep,ih,List.append_assoc]

theorem good_all (j n : Nat) :
    good j (List.replicate n true) = aEven j (U++rep U n) := by
  have he := enc_rep true n []
  simp only [List.append_nil,enc,ite_true] at he
  cases n with
  | zero => rfl
  | succ n =>
    change aEven j (enc (List.replicate (n+1) true)) = _
    rw [he,rep_snoc]

theorem good_true_rep (j n : Nat) (bs : List Bool) :
    good j (true :: (List.replicate n true ++ false :: bs)) =
      aEven j (U++rep U n++ZB++enc bs) := by
  simp [good,enc,enc_rep,List.append_assoc]

theorem good_zeros (j n : Nat) (bs : List Bool) :
    good j (false :: (List.replicate n false ++ bs)) =
      aOdd j (rep ZB (n+1)++enc bs) := by
  simp [good,enc,enc_rep,rep,List.append_assoc]

theorem leading_true (bs : List Bool) :
    (∃ n, bs = List.replicate n true) ∨
    (∃ n rest, bs = List.replicate n true ++ false::rest) := by
  induction bs with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b bs ih =>
    cases b
    · exact Or.inr ⟨0,bs,rfl⟩
    · rcases ih with ⟨n,h⟩ | ⟨n,rest,h⟩
      · exact Or.inl ⟨n+1,by rw [h]; rfl⟩
      · exact Or.inr ⟨n+1,rest,by rw [h]; rfl⟩

theorem next (j : Nat) (bs : List Bool) :
    ∃ k j' bs', 0 < k ∧ run0 table k (good j bs) = some (good j' bs') := by
  rcases leading_true bs with ⟨n,rfl⟩ | ⟨n,rest,rfl⟩
  · refine ⟨26+10*j+10*n,j,false::(List.replicate n false++[]),by omega,?_⟩
    rw [good_all,good_zeros]
    exact even_overflow j n
  · cases n with
    | zero =>
      refine ⟨20+10*j,j+1,true::rest,by omega,?_⟩
      simpa [List.replicate_zero,List.nil_append,good,enc] using
        odd_step j (enc rest)
    | succ n =>
      refine ⟨26+10*j+10*n,j,false::(List.replicate n false++true::rest),by omega,?_⟩
      rw [List.replicate_succ,List.cons_append,good_true_rep,good_zeros]
      simpa only [enc,ite_true,List.append_assoc] using even_carry j n (enc rest)

theorem seed : run0 table 10 ⟨0,[],[]⟩ = some (good 0 []) := by rfl

theorem arbitrary (k : Nat) :
    ∃ t j bs, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (good j bs) := by
  induction k with
  | zero => exact ⟨10,0,[],by omega,seed⟩
  | succ k ih =>
    obtain ⟨t,j,bs,ht,hr⟩ := ih
    obtain ⟨s,j',bs',hs,hnext⟩ := next j bs
    exact ⟨t+s,j',bs',by omega,join0 hr hnext⟩

theorem table_eq : table = fromCodes #[8,2,11,4,17,13,11,23,4,25,1,23] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem never (m : Machine)
    (hm : compatible (fromCodes #[8,2,11,4,17,13,11,23,4,25,1,23]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  intro n
  obtain ⟨t,j,bs,ht,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (good j bs) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n BB6Coverage.blank).bind (run m (t-n)) = some (embed z) at H
    cases he : run m n BB6Coverage.blank with
    | none =>
      have he' : run m n (emptyAt 0) = none := he
      rw [he'] at H
      contradiction
    | some c => rfl

#print axioms odd_step
#print axioms even_carry
#print axioms even_overflow
#print axioms never
end BB6.Agent48E4B4Nested
