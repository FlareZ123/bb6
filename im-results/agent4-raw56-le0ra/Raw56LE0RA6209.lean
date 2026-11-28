import SweepPumping

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56LE0RA.Counter6209
open BB6Coverage BB6Coverage.Agent31Pump

/-- The two machines differ only in F1 (0RB or 0RF). -/
def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,if v then 5 else 1⟩)
  | _,_ => none

def zeros : List Bool := [false,false,false,false,false,false,false]
def one : List Bool := [false,true,true,true,false,false,false]
def two : List Bool := [true,true,true,true,true,true,true]
def short : List Bool := [false,true,true,true]

/-- Finite base-three digit language, with the final digit 1 allowed to
omit its three trailing blank cells. The empty word denotes all blank. -/
inductive Code : List Bool → Prop where
  | nil : Code []
  | short : Code short
  | zero {r} : Code r → Code (zeros ++ r)
  | one {r} : Code r → Code (one ++ r)
  | two {r} : Code r → Code (two ++ r)

-- A crosses a sequence of ones, preserving each one.
theorem forward (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n
      ⟨0,(rep [true] n ++ R).headD false :: L,(rep [true] n ++ R).tail⟩ =
      some ⟨0,R.headD false :: (rep [true] n ++ L),R.tail⟩ := by
  induction n generalizing L with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h : run0 (table v) 1
        ⟨0,true::L,rep [true] n ++ R⟩ =
        some ⟨0,(rep [true] n ++ R).headD false :: true :: L,(rep [true] n ++ R).tail⟩ := by cases v <;> rfl
    have g := join0 h (ih (true::L))
    change run0 (table v) (n+1) ⟨0,true::L,rep [true] n ++ R⟩ = some ⟨0,R.headD false :: true :: (rep [true] n ++ L),R.tail⟩
    rw [show n+1=1+n by omega]
    have he : rep [true] n ++ true :: L = true :: (rep [true] n ++ L) := by
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using congrArg (fun x => x ++ L) (rep_snoc [true] n)
    rw [he] at g
    exact g

theorem left_one (v : Bool) (L R : List Bool) :
    run0 (table v) 1 ⟨4,true::L,R⟩ = some ⟨4,L,false::R⟩ := by cases v <;> rfl

theorem backward (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨4,rep [true] n ++ L,R⟩ =
      some ⟨4,L,rep [false] n ++ R⟩ := by
  have h := sweepL (table v) 4 [] [] [true] [false] 1 (left_one v) n L R
  simpa using h

theorem enter (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (1+n) ⟨4,[false],rep [true] n ++ R⟩ =
      some ⟨0,R.headD false::(rep [true] n ++ [false]),R.tail⟩ := by
  have h : run0 (table v) 1 ⟨4,[false],rep [true] n ++ R⟩ =
      some ⟨0,(rep [true] n ++ R).headD false :: [false],(rep [true] n ++ R).tail⟩ := by cases v <;> rfl
  exact join0 h (forward v n [false] R)

-- All four possible first non-maximal digit cases are exact framed executions.
theorem mid_zero (v : Bool) (L R : List Bool) :
    run0 (table v) 7 ⟨0,false::L,zeros.tail ++ R⟩ = some ⟨4,L,one++R⟩ := by cases v <;> rfl

theorem mid_one (v : Bool) (L R : List Bool) :
    run0 (table v) 13 ⟨0,false::L,one.tail ++ R⟩ = some ⟨4,L,two++R⟩ := by cases v <;> rfl

theorem mid_short (v : Bool) (L : List Bool) :
    run0 (table v) 13 ⟨0,false::L,short.tail⟩ = some ⟨4,L,two⟩ := by cases v <;> rfl

theorem mid_nil (v : Bool) (L : List Bool) :
    run0 (table v) 7 ⟨0,false::L,[]⟩ = some ⟨4,L,short⟩ := by cases v <;> rfl

theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=(a+b)+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem rep_seven (b : Bool) (n : Nat) : rep [b] (7*n) = rep (rep [b] 7) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (7*n) 7]
    rw [rep_add]
    change rep [b] 7 ++ rep [b] (7*n) = rep [b] 7 ++ rep (rep [b] 7) n
    rw [ih]

theorem code_prefix (n : Nat) {r : List Bool} (h : Code r) : Code (rep zeros n ++ r) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [rep,List.append_assoc] using Code.zero ih

theorem split_code {r : List Bool} (h : Code r) :
    ∃ n s, r = rep two n ++ s ∧
      (s = [] ∨ s = short ∨ (∃ R, Code R ∧ (s=zeros++R ∨ s=one++R))) := by
  induction h with
  | nil => exact ⟨0,[],rfl,Or.inl rfl⟩
  | short => exact ⟨0,short,rfl,Or.inr (Or.inl rfl)⟩
  | @zero r h ih => exact ⟨0,zeros++r,rfl,Or.inr (Or.inr ⟨r,h,Or.inl rfl⟩)⟩
  | @one r h ih => exact ⟨0,one++r,rfl,Or.inr (Or.inr ⟨r,h,Or.inr rfl⟩)⟩
  | @two r h ih =>
    obtain ⟨n,s,hr,hs⟩ := ih
    exact ⟨n+1,s,by simp [rep,hr,List.append_assoc],hs⟩

/-- Every encoded counter configuration returns in positive time to another
encoded counter configuration, independently of the undefined C1 entry. -/
theorem closed (v : Bool) {r : List Bool} (hr : Code r) :
    ∃ k r', 0 < k ∧ Code r' ∧ run0 (table v) k ⟨4,[false],r⟩ = some ⟨4,[false],r'⟩ := by
  obtain ⟨n,s,he,hs⟩ := split_code hr
  subst r
  have pre := enter v (7*n) s
  rw [rep_seven] at pre
  change run0 (table v) (1+7*n) ⟨4,[false],rep two n ++ s⟩ =
    some ⟨0,s.headD false::(rep two n ++ [false]),s.tail⟩ at pre
  have post (R : List Bool) := backward v (7*n) [false] R
  simp only [rep_seven] at post
  change ∀ R : List Bool, run0 (table v) (7*n) ⟨4,rep two n ++ [false],R⟩ =
    some ⟨4,[false],rep zeros n ++ R⟩ at post
  rcases hs with rfl | rfl | ⟨R,hR,hz|ho⟩
  · exact ⟨1+7*n+7+7*n,rep zeros n++short,by omega,code_prefix n Code.short,
      join0 (join0 pre (mid_nil v _)) (post _)⟩
  · exact ⟨1+7*n+13+7*n,rep zeros n++two,by omega,code_prefix n (Code.two Code.nil),
      join0 (join0 pre (mid_short v _)) (post _)⟩
  · subst s
    exact ⟨1+7*n+7+7*n,rep zeros n++(one++R),by omega,code_prefix n (Code.one hR),
      join0 (join0 pre (mid_zero v _ R)) (post _)⟩
  · subst s
    exact ⟨1+7*n+13+7*n,rep zeros n++(two++R),by omega,code_prefix n (Code.two hR),
      join0 (join0 pre (mid_one v _ R)) (post _)⟩

theorem entry (v : Bool) : run0 (table v) 21 ⟨0,[],[]⟩ = some ⟨4,[false],two⟩ := by cases v <;> rfl

theorem live_long (v : Bool) (n : Nat) : ∃ k r, n ≤ k ∧ Code r ∧
    run0 (table v) k ⟨0,[],[]⟩ = some ⟨4,[false],r⟩ := by
  induction n with
  | zero => exact ⟨21,two,by omega,Code.two Code.nil,entry v⟩
  | succ n ih =>
    obtain ⟨k,r,hk,hr,run⟩ := ih
    obtain ⟨t,r',ht,hr',run'⟩ := closed v hr
    exact ⟨k+t,r',by omega,hr',join0 run run'⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  open BB6Coverage.Agent50Zipper in
  intro n
  obtain ⟨t,r,ht,hr,run'⟩ := live_long v n
  have hz : (zrun (table v) t start).map project = some ⟨4,[false],r⟩ :=
    (run_project (table v) t start).trans run'
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms closed
#print axioms never
end BB6.Agent4Raw56LE0RA.Counter6209
