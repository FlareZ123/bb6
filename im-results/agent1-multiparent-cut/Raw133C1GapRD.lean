/- Adaptation of Raw133C1Gap.lean to E0=0RD. The only changed primitive
   instruction shortcuts E0;E1;C0 to E0, whenever D0 has just written the
   right-hand 1. The C0 fill macros save exactly two steps, while the
   C1 run-language and its preservation are unchanged. -/
import SweepPumping
import WeightedTNF

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent17C1GapRD
open BB6Coverage BB6Coverage.Agent31Pump

def p : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,0⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def ones (n : Nat) : List Bool := rep [true] n
def zeros (n : Nat) : List Bool := rep [false] n

theorem ones_succ (n : Nat) : ones (n+1) = true::ones n := rfl
theorem zeros_succ (n : Nat) : zeros (n+1) = false::zeros n := rfl

theorem ones_add (m n : Nat) : ones (m+n) = ones m ++ ones n := by
  induction m with
  | zero => simp [ones,rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,ones_succ,ih,ones_succ]; rfl

theorem zeros_add (m n : Nat) : zeros (m+n) = zeros m ++ zeros n := by
  induction m with
  | zero => simp [zeros,rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,zeros_succ,ih,zeros_succ]; rfl

theorem pairs_ones (n : Nat) : rep [true,true] n = ones (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,show 2*(n+1)=2*n+1+1 by omega,ones_succ,ones_succ]; rfl

def encL : List Nat → List Bool
  | [] => []
  | [v] => ones v
  | v::w::ws => ones v ++ false::encL (w::ws)

def inc : List Nat → List Nat
  | [] => [1]
  | a::as => (a+1)::as

def gapL : List Nat → List Bool
  | [] => []
  | a::as => false::encL (a::as)

theorem encL_cons (v : Nat) (w : List Nat) : encL (v::w) = ones v ++ gapL w := by
  cases w <;> simp [encL,gapL]

theorem encL_inc (w : List Nat) : encL (inc w) = true::encL w := by
  cases w with
  | nil => rfl
  | cons a as => simp only [inc,encL_cons,ones_succ,List.cons_append]

theorem gapL_head (w : List Nat) : (gapL w).headD false = false := by cases w <;> rfl
theorem gapL_tail (w : List Nat) : (gapL w).tail = encL w := by cases w <;> rfl

theorem gapL_ne {w : List Nat} (h : w ≠ []) : gapL w = false::encL w := by
  cases w <;> simp_all [gapL]

theorem encL_replicate (k u : Nat) (w : List Nat) :
    encL (List.replicate k 1 ++ u::w) = rep [true,false] k ++ encL (u::w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,encL_cons]
    have h : List.replicate k 1 ++ u::w ≠ [] := by simp
    rw [gapL_ne h,ih,rep]
    rfl

def encR : List (Nat × Nat) → List Bool
  | [] => []
  | (g,m)::xs => zeros g ++ ones (2*m) ++ encR xs

def cfg (u : Nat) (w : List Nat) (n : Nat) (rs : List (Nat × Nat)) : Z0 :=
  ⟨2,true::(ones u ++ false::encL w),ones (2*n) ++ encR rs⟩

def c0 (z r : List Bool) : Z0 := ⟨2,false::z,r⟩

def stack (k u : Nat) (w : List Nat) : List Nat := List.replicate k 1 ++ u::w

theorem encL_stack (v k u : Nat) (w : List Nat) (hw : w ≠ []) :
    encL (v::stack k u w) = ones v ++ false::(rep [true,false] k ++ (ones u ++ false::encL w)) := by
  unfold stack
  rw [encL_cons,gapL_ne (by simp),encL_replicate,encL_cons,gapL_ne hw]

/-- A/B transfer with no one immediately to the left. -/
theorem ab_zero (v : Nat) (xs : List Nat) (n : Nat) (rs : List (Nat × Nat)) :
    run0 p (v+5) (cfg 0 (v::xs) n rs) =
      some (c0 (encL (inc xs)) (zeros (v+1) ++ ones (2*n) ++ encR rs)) := by
  have h1 : run0 p 2 (cfg 0 (v::xs) n rs) =
      some ⟨1,true::true::encL (v::xs),ones (2*n) ++ encR rs⟩ := by rfl
  have h2 := sweepL p 1 [] [] [true] [false] 1 (by intro L R; rfl)
      (v+2) (gapL xs) (ones (2*n) ++ encR rs)
  simp only [List.nil_append,Nat.one_mul,ones,zeros] at h2
  have hh : true::true::encL (v::xs) = rep [true] (v+2) ++ gapL xs := by
    rw [encL_cons]; rfl
  rw [hh] at h1
  have h3 : run0 p 1 ⟨1,gapL xs,zeros (v+2) ++ (ones (2*n) ++ encR rs)⟩ =
      some (c0 (encL (inc xs)) (zeros (v+1) ++ ones (2*n) ++ encR rs)) := by
    rw [encL_inc,List.append_assoc]
    cases xs <;> rfl
  have H := join0 (join0 h1 h2) h3
  rwa [show 2+(v+2)+1=v+5 by omega] at H

/-- Rightward A1/F1 pair transfer, before the final pair and A0. -/
theorem af_core (u : Nat) (w : List Nat) (n : Nat) (rs : List (Nat × Nat)) :
    run0 p (1+2*n) (cfg (u+1) w n rs) =
      some ⟨0,true::(rep [true,false] n ++ (ones u ++ false::encL w)),true::encR rs⟩ := by
  have h1 : run0 p 1 (cfg (u+1) w n rs) =
      some ⟨0,true::(ones u ++ false::encL w),true::(ones (2*n) ++ encR rs)⟩ := by rfl
  have h2 := sweepR p 0 [true] [] [true,true] [true,false] 2 (by intro L R; rfl)
      n (ones u ++ false::encL w) (true::encR rs)
  simp only [List.nil_append,List.cons_append,pairs_ones] at h2
  have he : true::(ones (2*n) ++ encR rs) = ones (2*n) ++ true::encR rs := by
    change [true] ++ (ones (2*n) ++ encR rs) = _
    rw [← List.append_assoc,show [true] ++ ones (2*n) = ones (2*n) ++ [true] by
      rw [← show ones 1 = [true] by rfl,← ones_add,← ones_add]; congr 1 <;> omega]
    simp only [List.append_assoc,List.singleton_append]
  rw [he] at h1
  exact join0 h1 h2

/-- A/B transfer with an odd finite gap at least 3. -/
theorem ab_pos_large (u : Nat) (w : List Nat) (hw : w ≠ []) (n g m : Nat) (rs : List (Nat × Nat)) :
    run0 p (2*n+5) (cfg (u+1) w n ((g+3,m)::rs)) =
      some (c0 (encL (3::stack n u w)) (zeros g ++ ones (2*m) ++ encR rs)) := by
  have h1 := af_core u w n ((g+3,m)::rs)
  have h2 : run0 p 4 ⟨0,true::(rep [true,false] n ++ (ones u ++ false::encL w)),true::encR ((g+3,m)::rs)⟩ =
      some (c0 (encL (3::stack n u w)) (zeros g ++ ones (2*m) ++ encR rs)) := by
    rw [encL_stack 3 n u w hw]
    rfl
  have H := join0 h1 h2
  rwa [show 1+2*n+4=2*n+5 by omega] at H

/-- Same A/B transfer into the unbounded blank suffix. -/
theorem ab_pos_blank (u : Nat) (w : List Nat) (hw : w ≠ []) (n : Nat) :
    run0 p (2*n+5) (cfg (u+1) w n []) = some (c0 (encL (3::stack n u w)) []) := by
  have h1 := af_core u w n []
  have h2 : run0 p 4 ⟨0,true::(rep [true,false] n ++ (ones u ++ false::encL w)),true::encR []⟩ =
      some (c0 (encL (3::stack n u w)) []) := by
    rw [encL_stack 3 n u w hw]
    rfl
  have H := join0 h1 h2
  rwa [show 1+2*n+4=2*n+5 by omega] at H

/-- One-zero gap: three B1 erasures before B0. -/
theorem ab_pos_one (u : Nat) (w : List Nat) (hw : w ≠ []) (n m : Nat) (rs : List (Nat × Nat)) :
    run0 p (2*(n+1)+8) (cfg (u+1) w (n+1) ((1,m+1)::rs)) =
      some (c0 (encL (2::stack n u w)) (zeros 2 ++ ones (2*m+1) ++ encR rs)) := by
  have h1 := af_core u w (n+1) ((1,m+1)::rs)
  have h2 : run0 p 7 ⟨0,true::(rep [true,false] (n+1) ++ (ones u ++ false::encL w)),true::encR ((1,m+1)::rs)⟩ =
      some (c0 (encL (2::stack n u w)) (zeros 2 ++ ones (2*m+1) ++ encR rs)) := by
    rw [encL_stack 2 n u w hw]
    simp only [encR,show 2*(m+1)=2*m+1+1 by omega]
    rfl
  have H := join0 h1 h2
  rwa [show 1+2*(n+1)+7=2*(n+1)+8 by omega] at H

theorem fill_three (z R : List Bool) :
    run0 p 11 (c0 z (false::false::false::R)) =
      some ⟨2,true::false::z,true::true::R⟩ := by rfl

theorem fill_blank (z : List Bool) :
    run0 p 11 (c0 z []) = some ⟨2,true::false::z,[true,true]⟩ := by rfl

theorem fill_two (z R : List Bool) :
    run0 p 6 (c0 z (false::false::R)) = some (c0 z (true::true::R)) := by rfl

/-- D sweeps a run of k+2 ones, fills the following zero and returns two cells left. -/
theorem d_sweep (z T : List Bool) (k : Nat) (ht : T.headD false = false) :
    run0 p (k+5) (c0 z (ones (k+2) ++ T)) =
      some ⟨2,true::(ones k ++ false::z),true::true::T.tail⟩ := by
  have h1 : run0 p 1 (c0 z (ones (k+2) ++ T)) =
      some ⟨3,true::false::z,ones (k+1) ++ T⟩ := by rfl
  have h2 := sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl)
      k (false::z) (true::T)
  simp only [List.nil_append,List.cons_append,Nat.one_mul] at h2
  change run0 p k ⟨3,true::false::z,ones k ++ true::T⟩ =
      some ⟨3,true::(ones k ++ false::z),true::T⟩ at h2
  have e : ones (k+1) ++ T = ones k ++ true::T := by
    rw [ones_add,List.append_assoc]; rfl
  rw [e] at h1
  have h3 : run0 p 4 ⟨3,true::(ones k ++ false::z),true::T⟩ =
      some ⟨2,true::(ones k ++ false::z),true::true::T.tail⟩ := by
    cases T with
    | nil => rfl
    | cons a as =>
      have ha : a=false := ht
      subst a
      rfl
  have H := join0 (join0 h1 h2) h3
  rwa [show 1+k+4=k+5 by omega] at H

/-- First two fills, then the complete D sweep. -/
theorem fill_two_sweep (z T : List Bool) (a : Nat) (ht : T.headD false = false) :
    run0 p (a+11) (c0 z (zeros 2 ++ ones a ++ T)) =
      some ⟨2,true::(ones a ++ false::z),true::true::T.tail⟩ := by
  have h1 := fill_two z (ones a ++ T)
  have h2 := d_sweep z T a ht
  have e : true::true::(ones a ++ T) = ones (a+2) ++ T := by
    rw [ones_succ,ones_succ]; rfl
  rw [e] at h1
  have H := join0 h1 h2
  rwa [show 6+(a+5)=a+11 by omega] at H


inductive Tag where
  | P | Q
  deriving DecidableEq

/-- Right-gap grammar, with each following one-run of positive even length. -/
inductive RT : Tag → List (Nat × Nat) → Prop where
  | nil (t : Tag) : RT t []
  | odd {k m : Nat} {rs} : RT .Q rs → RT .P ((2*k+1,m+1)::rs)
  | even {k m : Nat} {rs} : RT .Q rs → RT .Q ((2*k+2,m+1)::rs)
  | one {m : Nat} {rs} : RT .P rs → RT .Q ((1,m+1)::rs)

/-- Left types expressed inductively on runs separated by single zero cells.
    A zero run count encodes consecutive zeros. No decidability oracle is used. -/
inductive LT : List Nat → Tag → Prop where
  | terminal : LT [1] .Q
  | one {xs} : LT (inc (inc xs)) .Q → LT (1::xs) .Q
  | two {xs t} : LT (inc xs) t → LT (2::xs) t
  | oddP {k : Nat} {xs} : LT (inc xs) .P → LT ((2*k+3)::xs) .Q
  | threeQ {xs} : LT (inc xs) .Q → LT (3::xs) .P
  | evenQ {k : Nat} {xs} : LT (inc xs) .Q → LT ((2*k+4)::xs) .Q

theorem inc_ne (w : List Nat) : inc w ≠ [] := by cases w <;> simp [inc]

theorem LT.ne {w t} (h : LT w t) : w ≠ [] := by cases h <;> simp

theorem LT.even_pos {w : List Nat} (k : Nat) (h : LT (inc w) .Q) : LT ((2*(k+1))::w) .Q := by
  cases k with
  | zero => exact LT.two h
  | succ k =>
    rw [show 2*(k+1+1)=2*k+4 by omega]
    exact LT.evenQ h

theorem LT.odd_pos {w : List Nat} (k : Nat) (hp : LT (inc w) .P) (hq : LT (inc (inc w)) .Q) :
    LT ((2*k+1)::w) .Q := by
  cases k with
  | zero => exact LT.one hq
  | succ k =>
    rw [show 2*(k+1)+1=2*k+3 by omega]
    exact LT.oddP hp

theorem stack_type (n u : Nat) (w : List Nat) (h : LT ((u+1)::w) .Q) :
    LT (inc (stack n u w)) .Q := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change LT (2::stack n u w) .Q
    exact LT.two ih

def consume : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (1,[])
  | (0,m)::rs => (1,(0,m)::rs)
  | (1,m)::rs => (m+1,rs)
  | (g+2,m)::rs => (1,(g+1,m)::rs)

theorem consume_good {rs} (h : RT .Q rs) : 0 < (consume rs).1 ∧ RT .P (consume rs).2 := by
  cases h with
  | nil => exact ⟨by decide,RT.nil .P⟩
  | @even k m rs h =>
    change 0 < 1 ∧ RT .P ((2*k+1,m+1)::rs)
    exact ⟨by decide,RT.odd h⟩
  | @one m rs h => exact ⟨by simp [consume],h⟩

theorem encR_head {t rs} (h : RT t rs) : (encR rs).headD false = false := by
  cases h <;> rfl

theorem consume_enc {rs} (h : RT .Q rs) :
    ones (2*(consume rs).1) ++ encR (consume rs).2 = true::true::(encR rs).tail := by
  cases h with
  | nil => rfl
  | @even k m rs h => rfl
  | @one m rs h =>
    change ones (2*(m+1+1)) ++ encR rs = true::true::(ones (2*(m+1)) ++ encR rs)
    rw [show 2*(m+1+1)=2*(m+1)+1+1 by omega,ones_succ,ones_succ]
    rfl

theorem d_consume (z : List Nat) (k : Nat) {rs} (h : RT .Q rs) :
    run0 p (k+5) (c0 (encL z) (ones (k+2) ++ encR rs)) =
      some (cfg k z (consume rs).1 (consume rs).2) := by
  rw [cfg,consume_enc h]
  exact d_sweep (encL z) (encR rs) k (encR_head h)

theorem two_consume (z : List Nat) (a : Nat) {rs} (h : RT .Q rs) :
    run0 p (a+11) (c0 (encL z) (zeros 2 ++ ones a ++ encR rs)) =
      some (cfg a z (consume rs).1 (consume rs).2) := by
  rw [cfg,consume_enc h]
  exact fill_two_sweep (encL z) (encR rs) a (encR_head h)

theorem zero_one_macro (xs : List Nat) (n : Nat) {rs} (hr : RT .Q rs) :
    run0 p (2*n+17) (cfg 0 (1::xs) n rs) = some (cfg (2*n) (inc xs) (consume rs).1 (consume rs).2) := by
  have H := join0 (ab_zero 1 xs n rs) (two_consume (inc xs) (2*n) hr)
  rwa [show 1+5+(2*n+11)=2*n+17 by omega] at H

theorem zero_two_macro (xs : List Nat) (n : Nat) (rs : List (Nat × Nat)) :
    run0 p 18 (cfg 0 (2::xs) n rs) = some (cfg 0 (inc xs) (n+1) rs) := by
  have h1 := ab_zero 2 xs n rs
  have h2 := fill_three (encL (inc xs)) (ones (2*n) ++ encR rs)
  have e : cfg 0 (inc xs) (n+1) rs = ⟨2,true::false::encL (inc xs),true::true::(ones (2*n) ++ encR rs)⟩ := by
    unfold cfg
    rw [show 2*(n+1)=2*n+1+1 by omega,ones_succ,ones_succ]
    rfl
  rw [e]
  exact join0 h1 h2

theorem zero_many_macro (xs : List Nat) (k n : Nat) (rs : List (Nat × Nat)) :
    run0 p (k+19) (cfg 0 ((k+3)::xs) n rs) = some (cfg 0 (inc xs) 1 ((k+1,n)::rs)) := by
  have h1 := ab_zero (k+3) xs n rs
  have h2 := fill_three (encL (inc xs)) (zeros (k+1) ++ ones (2*n) ++ encR rs)
  have H := join0 h1 h2
  rwa [show k+3+5+11=k+19 by omega] at H

theorem pos_blank_macro (u : Nat) (w : List Nat) (hw : w ≠ []) (n : Nat) :
    run0 p (2*n+16) (cfg (u+1) w n []) = some (cfg 0 (3::stack n u w) 1 []) := by
  have H := join0 (ab_pos_blank u w hw n) (fill_blank (encL (3::stack n u w)))
  rw [show 2*n+5+11=2*n+16 by omega] at H
  exact H

theorem pos_one_macro (u : Nat) (w : List Nat) (hw : w ≠ []) (n m : Nat) {rs} (hr : RT .Q rs) :
    run0 p (2*(n+1)+8+(2*m+1+11)) (cfg (u+1) w (n+1) ((1,m+1)::rs)) =
      some (cfg (2*m+1) (2::stack n u w) (consume rs).1 (consume rs).2) := by
  exact join0 (ab_pos_one u w hw n m rs) (two_consume (2::stack n u w) (2*m+1) hr)

theorem pos_three_macro (u : Nat) (w : List Nat) (hw : w ≠ []) (n m : Nat) {rs} (hr : RT .Q rs) :
    run0 p (2*n+5+(2*m+5)) (cfg (u+1) w n ((3,m+1)::rs)) =
      some (cfg (2*m) (3::stack n u w) (consume rs).1 (consume rs).2) := by
  have h1 := ab_pos_large u w hw n 0 (m+1) rs
  rw [show 2*(m+1)=2*m+2 by omega] at h1
  exact join0 h1 (d_consume (3::stack n u w) (2*m) hr)

theorem pos_five_macro (u : Nat) (w : List Nat) (hw : w ≠ []) (n m : Nat) {rs} (hr : RT .Q rs) :
    run0 p (2*n+5+(2*(m+1)+11)) (cfg (u+1) w n ((5,m+1)::rs)) =
      some (cfg (2*(m+1)) (3::stack n u w) (consume rs).1 (consume rs).2) := by
  exact join0 (ab_pos_large u w hw n 2 (m+1) rs) (two_consume (3::stack n u w) (2*(m+1)) hr)

theorem pos_many_macro (u : Nat) (w : List Nat) (hw : w ≠ []) (n k m : Nat) (rs : List (Nat × Nat)) :
    run0 p (2*n+16) (cfg (u+1) w n ((k+7,m)::rs)) =
      some (cfg 0 (3::stack n u w) 1 ((k+1,m)::rs)) := by
  have h1 := ab_pos_large u w hw n (k+4) m rs
  have h2 := fill_three (encL (3::stack n u w)) (zeros (k+1) ++ ones (2*m) ++ encR rs)
  have H := join0 h1 h2
  rw [show 2*n+5+11=2*n+16 by omega] at H
  exact H

inductive Good : Z0 → Prop where
  | zero {w n rs t} : 0 < n → LT w t → RT t rs → Good (cfg 0 w n rs)
  | pos {u w n rs} : w ≠ [] → 0 < n → LT ((u+1)::w) .Q → RT .P rs → Good (cfg (u+1) w n rs)

def Progress (z : Z0) : Prop := ∃ cost z', 0 < cost ∧ run0 p cost z = some z' ∧ Good z'

theorem zero_one_progress (xs : List Nat) (n : Nat) (rs : List (Nat × Nat))
    (hL : LT (inc (inc xs)) .Q) (hR : RT .Q rs) : Progress (cfg 0 (1::xs) (n+1) rs) := by
  have h := consume_good hR
  refine ⟨_,_,by omega,zero_one_macro xs (n+1) hR,?_⟩
  rw [show 2*(n+1)=(2*n+1)+1 by omega]
  apply Good.pos (inc_ne xs) h.1
  · change LT (2*(n+1)::inc xs) .Q
    exact LT.even_pos n hL
  · exact h.2

theorem zero_progress {w n rs t} (hn : 0<n) (hl : LT w t) (hr : RT t rs) : Progress (cfg 0 w n rs) := by
  cases n with
  | zero => omega
  | succ n =>
    cases hl with
    | terminal => exact zero_one_progress [] n rs (LT.two LT.terminal) hr
    | @one xs h => exact zero_one_progress xs n rs h hr
    | @two xs t h =>
      exact ⟨18,_,by decide,zero_two_macro xs (n+1) rs,Good.zero (by omega) h hr⟩
    | @oddP k xs h =>
      have hh := zero_many_macro xs (2*k) (n+1) rs
      exact ⟨_,_,by omega,hh,Good.zero (by decide) h (RT.odd hr)⟩
    | @threeQ xs h =>
      exact ⟨_,_,by decide,zero_many_macro xs 0 (n+1) rs,Good.zero (by decide) h (RT.one hr)⟩
    | @evenQ k xs h =>
      have hh := zero_many_macro xs (2*k+1) (n+1) rs
      exact ⟨_,_,by omega,hh,Good.zero (by decide) h (RT.even hr)⟩

theorem pos_progress {u w n rs} (hw : w ≠ []) (hn : 0<n) (hl : LT ((u+1)::w) .Q) (hr : RT .P rs) :
    Progress (cfg (u+1) w n rs) := by
  cases hr with
  | nil =>
    exact ⟨_,_,by omega,pos_blank_macro u w hw n,Good.zero (by decide) (LT.threeQ (stack_type n u w hl)) (RT.nil .P)⟩
  | @odd k m rs h =>
    have hc := consume_good h
    cases k with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        have hS := stack_type n u w hl
        have hP : LT (inc (2::stack n u w)) .P := LT.threeQ hS
        have hQ : LT (inc (inc (2::stack n u w))) .Q := LT.evenQ (k:=0) hS
        refine ⟨_,_,by omega,pos_one_macro u w hw n m h,?_⟩
        apply Good.pos (by simp) hc.1
        · exact LT.odd_pos m hP hQ
        · exact hc.2
    | succ k =>
      have hS := stack_type n u w hl
      have hP : LT (3::stack n u w) .P := LT.threeQ hS
      have hQ : LT (inc (3::stack n u w)) .Q := LT.evenQ (k:=0) hS
      cases k with
      | zero =>
        refine ⟨_,_,by omega,pos_three_macro u w hw n m h,?_⟩
        cases m with
        | zero => exact Good.zero hc.1 hP hc.2
        | succ m =>
          rw [show 2*(m+1)=(2*m+1)+1 by omega]
          apply Good.pos (by simp) hc.1
          · exact LT.even_pos m hQ
          · exact hc.2
      | succ k =>
        cases k with
        | zero =>
          refine ⟨_,_,by omega,pos_five_macro u w hw n m h,?_⟩
          rw [show 2*(m+1)=(2*m+1)+1 by omega]
          apply Good.pos (by simp) hc.1
          · exact LT.even_pos m hQ
          · exact hc.2
        | succ k =>
          have eq : 2*(k+1+1+1)+1=2*k+7 := by omega
          rw [eq]
          exact ⟨_,_,by omega,pos_many_macro u w hw n (2*k) (m+1) rs,
            Good.zero (by decide) hP (RT.odd h)⟩

theorem good_progress {z} (h : Good z) : Progress z := by
  cases h with
  | zero hn hl hr => exact zero_progress hn hl hr
  | pos hw hn hl hr => exact pos_progress hw hn hl hr

theorem first : run0 p 13 ⟨0,[],[]⟩ = some (cfg 0 [2] 1 []) := by rfl

theorem first_good : Good (cfg 0 [2] 1 []) := Good.zero (by decide) (LT.two LT.terminal) (RT.nil .Q)

open BB6Coverage.Agent50Zipper

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t z, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some z ∧ Good z := by
    intro k
    induction k with
    | zero => exact ⟨13,_,by decide,first,first_good⟩
    | succ k ih =>
      obtain ⟨t,z,ht,hr,hg⟩ := ih
      obtain ⟨c,z',hc,hr',hg'⟩ := good_progress hg
      exact ⟨t+c,z',by omega,join0 hr hr',hg'⟩
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := arbitrary n
  have hz : (zrun p t start).map project = some z := (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some w =>
    have H := zrun_sound p m hm t start w h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

open BB6.Agent13BlankDelay

theorem safe (m : Machine) (hm : compatible p m) : WeightedBound 1000 m := weighted_never 1000 m (never m hm)

#print axioms ab_zero
#print axioms ab_pos_one
#print axioms d_sweep
#print axioms good_progress
#print axioms never
#print axioms safe
end BB6.Agent17C1GapRD

namespace BB6Generated.Raw133C1GapRD
open BB6Coverage BB6.Agent13BlankDelay

def sourceTable : PartialMachine := BB6.Agent17C1GapRD.p

theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  BB6.Agent17C1GapRD.safe m hm
#print axioms safe
end BB6Generated.Raw133C1GapRD
