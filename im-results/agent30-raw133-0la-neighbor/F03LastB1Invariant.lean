import F03LastB1Return
import CorrelatedMacroTransport

/-! A universal finite automaton plus a one-bit right guard proves
nonhalting for the last F03 B1-hole table. All physical transitions use
the exact arbitrary-tail return calculus; padding is handled by ZEq. -/
namespace BB6.Agent30F03LastB1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.CorrelatedMacro
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Acceptance requires every branch to accept. State 4 on zero is the
    only branching transition: it checks both the next normal parser
    state and the extra state demanded after a 1000 terminal. -/
def good : Nat → List Bool → Bool
  | i, [] => i == 1 || i == 3 || i == 4
  | i, b::L =>
    match i,b with
    | 0,false => good 2 L
    | 0,true => good 1 L
    | 1,false => good 3 L
    | 1,true => good 0 L
    | 2,false => false
    | 2,true => good 0 L
    | 3,false => good 4 L
    | 3,true => good 3 L
    | 4,false => good 1 L && good 3 L
    | 4,true => good 0 L
    | _,_ => false

def rp : List Bool → List Bool
  | [] => []
  | a::w => true::a::rp w

theorem rp_append (u v : List Bool) : rp (u++v) = rp u ++ rp v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [rp,ih]

theorem pairs_reverse (w : List Bool) : (pairs w).reverse = rp w.reverse := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [pairs,List.reverse_cons,rp_append,rp,ih,List.append_assoc]

/-- Every reversed pair carries modes 1,2,4 into those same modes.
    Mode 3 leaves that exceptional class at the first zero. -/
theorem pair_good (w L : List Bool) (h1 : good 1 L = true) :
    good 1 (rp w ++ true::true::L) = true ∧
    good 2 (rp w ++ true::true::L) = true ∧
    good 4 (rp w ++ true::true::L) = true ∧
    ((good 3 L = true ∨ false ∈ w) →
      good 3 (rp w ++ true::true::L) = true) := by
  induction w with
  | nil =>
    refine ⟨h1,h1,h1,?_⟩
    intro h
    exact h.resolve_right (by simp)
  | cons a w ih =>
    cases a with
    | false =>
      exact ⟨ih.2.1,ih.2.1,ih.2.1,fun _ => ih.2.2.1⟩
    | true =>
      refine ⟨ih.1,ih.1,ih.1,?_⟩
      intro h
      apply ih.2.2.2
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (by simpa using h)

theorem zeros_good (n : Nat) (L : List Bool)
    (h1 : good 1 L = true) (h3 : good 3 L = true) (h4 : good 4 L = true) :
    good 1 (rep [false] n ++ L) = true ∧
    good 3 (rep [false] n ++ L) = true ∧
    good 4 (rep [false] n ++ L) = true := by
  induction n with
  | zero => exact ⟨h1,h3,h4⟩
  | succ n ih =>
    refine ⟨ih.2.1,ih.2.2,?_⟩
    change (good 1 (rep [false] n ++ L) && good 3 (rep [false] n ++ L)) = true
    rw [ih.1,ih.2.1]
    rfl

theorem push_good (w L : List Bool) (m : Nat) (h1 : good 1 L = true)
    (h : good 3 L = true ∨ false ∈ w) :
    good 1 (rep [false] (m+1) ++ (pairs w).reverse ++ true::true::L) = true ∧
    good 3 (rep [false] (m+1) ++ (pairs w).reverse ++ true::true::L) = true := by
  have hp := pair_good w.reverse L h1
  have h' : good 3 L = true ∨ false ∈ w.reverse := by
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  have hz := zeros_good (m+1) (rp w.reverse ++ true::true::L)
    hp.1 (hp.2.2.2 h') hp.2.2.1
  rw [pairs_reverse]
  exact ⟨by simpa only [List.append_assoc] using hz.1,by simpa only [List.append_assoc] using hz.2.1⟩

/-- Parsing an eventual-zero word into pairs a1 until the second bit
    of a pair is zero. Blank extension is explicit in the equality. -/
theorem pair_parse (R : List Bool) :
    ∃ w b Y, StackEq R (pairs w ++ b::false::Y) := by
  match R with
  | [] => exact ⟨[],false,[],stack_blank 2⟩
  | [b] => exact ⟨[],b,[],stack_pad [b] 1⟩
  | a::false::Y => exact ⟨[],a,Y,stack_refl _⟩
  | a::true::R =>
    obtain ⟨w,b,Y,h⟩ := pair_parse R
    exact ⟨a::w,b,Y,stack_cons a (stack_cons true h)⟩
termination_by R.length

theorem ones_parse (R : List Bool) :
    ∃ m Y, StackEq R (rep [true] m ++ false::Y) := by
  induction R with
  | nil => exact ⟨0,[],stack_blank 1⟩
  | cons a R ih =>
    cases a with
    | false => exact ⟨0,R,stack_refl _⟩
    | true =>
      obtain ⟨m,Y,h⟩ := ih
      exact ⟨m+1,Y,stack_cons true h⟩

theorem all_one_head (w Y : List Bool) (h : false ∉ w) :
    (pairs w ++ true::false::Y).headD false = true := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases a with
    | true => rfl
    | false => exact False.elim (h (by simp))

inductive End where
  | q | s
  deriving DecidableEq

def termBits : End → List Bool
  | .q => [true,false,true]
  | .s => [true,false,false,false]

def endGood (e : End) (X : List Bool) : Prop :=
  match e with
  | .q => good 3 X = true
  | .s => good 1 X = true ∧ good 3 X = true

/-- Safe parser exhaustiveness, including the three short blank-end
    cases. Every recognized token returns the parser to state 0. -/
theorem left_parse (W : List Bool) (h : good 0 W = true) :
    ∃ ts e X, StackEq W (tokWords ts ++ termBits e ++ X) ∧ endGood e X := by
  match W with
  | [] => simp [good] at h
  | [false] => simp [good] at h
  | [true] => exact ⟨[],.s,[],stack_pad [true] 3,⟨rfl,rfl⟩⟩
  | [true,false] => exact ⟨[],.s,[],stack_pad [true,false] 2,⟨rfl,rfl⟩⟩
  | [true,false,false] => exact ⟨[],.s,[],stack_pad [true,false,false] 1,⟨rfl,rfl⟩⟩
  | false::false::X => simp [good] at h
  | false::true::X =>
    obtain ⟨ts,e,Y,he,hg⟩ := left_parse X h
    exact ⟨.p01::ts,e,Y,stack_cons false (stack_cons true he),hg⟩
  | true::true::X =>
    obtain ⟨ts,e,Y,he,hg⟩ := left_parse X h
    exact ⟨.p11::ts,e,Y,stack_cons true (stack_cons true he),hg⟩
  | true::false::true::X =>
    exact ⟨[],.q,X,stack_refl _,h⟩
  | true::false::false::false::X =>
    exact ⟨[],.s,X,stack_refl _,Bool.and_eq_true_iff.mp h⟩
  | true::false::false::true::X =>
    obtain ⟨ts,e,Y,he,hg⟩ := left_parse X h
    exact ⟨.p1001::ts,e,Y,stack_cons true (stack_cons false (stack_cons false (stack_cons true he))),hg⟩
termination_by W.length

/-- At A0 the right stack begins 00 (including the current cell).
    The only correlation required is the third bit on the right. -/
def Inv (c : Z0) : Prop :=
  ∃ L R, ZEq c (z 0 L (false::false::R)) ∧ good 1 L = true ∧
    (R.headD false = false ∨ good 3 L = true)

theorem inv_congr {a b : Z0} (he : ZEq a b) (h : Inv b) : Inv a := by
  obtain ⟨L,R,he',h1,h3⟩ := h
  exact ⟨L,R,z_trans he he',h1,h3⟩

theorem lift_progress {a b c : Z0} {k : Nat}
    (he : ZEq a b) (hk : 0<k) (hr : run0 parent k b = some c) (h : Inv c) :
    ∃ t d, 0<t ∧ run0 parent t a = some d ∧ Inv d := by
  obtain ⟨d,hd,he'⟩ := run_congr parent k (z_symm he) hr
  exact ⟨k,d,hk,hd,inv_congr (z_symm he') h⟩

theorem pop_progress (L w Y : List Bool) (h1 : good 1 L = true) :
    ∃ k d, 0<k ∧ run0 parent k
      (z 0 L (false::false::(pairs w ++ false::false::Y))) = some d ∧ Inv d := by
  obtain ⟨ts,e,X,he,hg⟩ := left_parse (true::L) h1
  let V := fwords w ++ false::true::Y
  have hp := pop_prelude w L Y
  have heA : ZEq (z 0 (tokWords ts ++ termBits e ++ X) (true::V))
      (z 0 (true::L) (true::V)) :=
    ⟨rfl,stack_cons true (stack_symm he),stack_refl _⟩
  cases e with
  | q =>
    have h2 := tokens_run ts (true::false::true::X) V
    have h3 := finish_101 X (tokOutputs ts.reverse ++ V)
    simp only [termBits,List.append_assoc,List.cons_append,List.nil_append] at heA
    obtain ⟨d,hd,heD⟩ := run_congr parent _ heA (join0 h2 h3)
    refine ⟨_,d,by omega,join0 hp hd,?_⟩
    apply inv_congr (z_symm heD)
    exact ⟨false::X,false::(tokOutputs ts.reverse ++ V),z_refl _,hg,Or.inl rfl⟩
  | s =>
    have h2 := tokens_run ts (true::false::false::false::X) V
    have h3 := finish_1000 X (tokOutputs ts.reverse ++ V)
    simp only [termBits,List.append_assoc,List.cons_append,List.nil_append] at heA
    obtain ⟨d,hd,heD⟩ := run_congr parent _ heA (join0 h2 h3)
    refine ⟨_,d,by omega,join0 hp hd,?_⟩
    apply inv_congr (z_symm heD)
    exact ⟨X,true::false::false::(tokOutputs ts.reverse ++ V),z_refl _,hg.1,Or.inr hg.2⟩

theorem progress (a : Z0) (h : Inv a) :
    ∃ k d, 0<k ∧ run0 parent k a = some d ∧ Inv d := by
  obtain ⟨L,R,he,h1,h3⟩ := h
  obtain ⟨w,b,Y,hR⟩ := pair_parse R
  have he' : ZEq a (z 0 L (false::false::(pairs w ++ b::false::Y))) :=
    z_trans he ⟨rfl,stack_refl _,stack_cons false hR⟩
  cases b with
  | false =>
    obtain ⟨k,d,hk,hr,hi⟩ := pop_progress L w Y h1
    exact lift_progress he' hk hr hi
  | true =>
    have hh : good 3 L = true ∨ false ∈ w := by
      by_cases hw : false ∈ w
      · exact Or.inr hw
      · have hb := all_one_head w Y hw
        have hr := stack_head hR
        rw [hb] at hr
        exact Or.inl (h3.resolve_left (by rw [hr]; decide))
    obtain ⟨m,Z,hZ⟩ := ones_parse Y
    have he'' : ZEq a (z 0 L (false::false::(pairs w ++ true::false::(rep [true] m ++ false::Z)))) :=
      z_trans he' ⟨rfl,stack_refl _,stack_cons false (stack_append (pairs w) (stack_cons true (stack_cons false hZ)))⟩
    have hg := push_good w L m h1 hh
    apply lift_progress he'' (by omega) (push_return w m L Z)
    exact ⟨_,Z,z_refl _,hg.1,Or.inr hg.2⟩

theorem entry_run : run0 parent 9 ⟨0,[],[]⟩ =
    some ⟨0,[],[false,true,false,false,false,true]⟩ := by rfl

theorem entry_inv : Inv ⟨0,[],[false,true,false,false,false,true]⟩ := by
  exact ⟨[],[true,false,false,false,true],⟨rfl,stack_blank 1,stack_refl _⟩,by decide,Or.inr (by decide)⟩

/-- Positive-cost closure yields arbitrarily long live prefixes of every
    compatible completion, via the original sparse zipper semantics. -/
theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m := by
  have arbitrary : ∀ n : Nat, ∃ t c, n≤t ∧ run0 parent t ⟨0,[],[]⟩=some c ∧ Inv c := by
    intro n
    induction n with
    | zero => exact ⟨9,_,by omega,entry_run,entry_inv⟩
    | succ n ih =>
      obtain ⟨t,c,ht,hr,hi⟩ := ih
      obtain ⟨k,d,hk,hs,hj⟩ := progress c hi
      exact ⟨t+k,d,by omega,join0 hr hs,hj⟩
  intro n
  obtain ⟨t,c,ht,hr,_⟩ := arbitrary n
  have hz : (zrun parent t start).map project = some c :=
    (run_project parent t start).trans hr
  cases h : zrun parent t start with
  | none => simp [h] at hz
  | some d =>
    have H := zrun_sound parent m hm t start d h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,BB6Coverage.run_append] at H
    cases he : BB6Coverage.run m n blank with
    | none =>
      change (BB6Coverage.run m n blank).bind (BB6Coverage.run m (t-n)) = some (embed d) at H
      rw [he] at H
      contradiction
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms pair_good
#print axioms left_parse
#print axioms progress
#print axioms never
#print axioms cover
end BB6.Agent30F03LastB1
