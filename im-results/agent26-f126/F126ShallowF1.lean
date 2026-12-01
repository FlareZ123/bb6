import F126Normalized

namespace BB6.Agent26F126ShallowF1
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain BB6.Agent26F126SweepTransducer
open BB6.Agent26F126RightPass BB6.Agent26F126LeftPass BB6.Agent26F126Section BB6.Agent26F126Normalized

private theorem ones_add (a b : Nat) : ones (a+b) = ones a++ones b := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::ones (a+b) = (true::ones a)++ones b
    rw [ih]
    rfl

private theorem pair_ones (k : Nat) : rep pair k = ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,ih,show 2*(k+1)=2*k+2 by omega]
    rfl

private theorem lead_ones (n : Nat) (L : List Bool) :
    lead (ones n++L) = n+lead L := by
  induction n with
  | zero => simp [ones,rep]
  | succ n ih =>
    change lead (true::(ones n++L)) = n+1+lead L
    rw [lead,ih]
    omega

def tip (m : Bool) (k : Nat) : List Bool :=
  if m then one3++rep pair k else one4++rep pair k

def target (tail : List Bool) : List Bool := [false,true]++tail

def shallow (g : Gap) (k j : Nat) (tail : List Bool) : List Bool :=
  tip g.mode k ++ (g.prefix++rep pair j++target tail)

private theorem left_shallow (g : Gap) (j n : Nat) (tail : List Bool) :
    BB6.Agent26F126LeftPass.Pass g.mode
      (g.prefix++rep pair j++target tail) [n] false
      ([true,true,true,false]++tail) ((2*j+g.base)::(g.extra++[n])) := by
  have H := BB6.Agent26F126LeftPass.Pass.step g j false (target tail) n []
    false ([true,true,true,false]++tail) ((2*j+g.base)::(g.extra++[n]))
    (BB6.Agent26F126LeftPass.Pass.fOne tail ((2*j+g.base)::(g.extra++[n])))
  simpa [Bool.not_false,List.append_assoc] using H

private theorem right_tip (n : Nat) (tail : List Bool) :
    BB6.Agent26F126RightPass.Pass false [n] ([true,true,true,false]++tail)
      (ones (n+3)++false::tail) := by
  rw [ones_add,List.append_assoc]
  change BB6.Agent26F126RightPass.Pass false [n] (true::true::true::false::tail)
    (ones n++true::true::true::false::tail)
  exact .aCons n [] _ _ (.bNil _)

private theorem right_no_extra (a k : Nat) (tail : List Bool) :
    BB6.Agent26F126RightPass.Pass false [a,k+2] ([true,true,true,false]++tail)
      (one3++zeros k++true::(ones (a+3)++false::tail)) := by
  rw [ones_add,List.append_assoc (ones a) (ones 3) (false::tail)]
  change BB6.Agent26F126RightPass.Pass false [a,k+2] (true::true::true::false::tail)
    (one3++zeros k++true::(ones a++true::true::true::false::tail))
  exact .aCons a [k+2] _ _ (.bCons k [] _ _ (.aNil _))

private theorem right_extra (a n : Nat) (tail : List Bool) :
    BB6.Agent26F126RightPass.Pass false [a,2,n] ([true,true,true,false]++tail)
      (ones (n+a+7)++false::tail) := by
  rw [show n+a+7=n+(4+(a+3)) by omega,ones_add,ones_add,ones_add]
  simp only [List.append_assoc]
  change BB6.Agent26F126RightPass.Pass false [a,2,n] (true::true::true::false::tail)
    (ones n++true::true::true::true::(ones a++true::true::true::false::tail))
  exact .aCons a [2,n] _ _ (.bCons 0 [n] _ _ (.aCons n [] _ _ (.bNil _)))

private theorem lead_tip (m : Bool) (k : Nat) (L : List Bool) (hL : lead L=0) :
    lead (tip m k++L) = (if m then 3 else 4)+2*k := by
  cases m <;> simp only [tip,if_true,if_false,Bool.false_eq_true,pair_ones]
  · change lead (ones 4++ones (2*k)++L) = _
    rw [List.append_assoc,lead_ones,lead_ones,hL]
    omega
  · change lead (ones 3++ones (2*k)++L) = _
    rw [List.append_assoc,lead_ones,lead_ones,hL]
    omega

private theorem lead_shallow (g : Gap) (k j : Nat) (tail : List Bool) :
    lead (shallow g k j tail) = (if g.mode then 3 else 4)+2*k := by
  unfold shallow
  apply lead_tip
  cases g <;> rfl

/-- Zero preceding crossings: a marked F1 target is shortened once and the
    tip becomes even. The uninspected target remainder is arbitrary. -/
theorem tip_hit (k : Nat) (tail : List Bool) :
    Section (tip true k++target tail) (ones (2*k+6)++false::tail) := by
  change Section (one3++rep pair k++target tail) _
  refine .odd k (target tail) false ([true,true,true,false]++tail) _ [2*k+3] ?_ ?_
  · exact .fOne tail _
  · rw [show 2*k+6=(2*k+3)+3 by omega]
    exact right_tip (2*k+3) tail

/-- One crossing with an extra buffer atom of length two: no reset occurs,
    and the new tip parity is explicitly determined by the primary atom. -/
theorem extra_hit (g : Gap) (k j : Nat) (tail : List Bool)
    (hg : g = .a2 ∨ g = .a3) :
    Section (shallow g k j tail) (ones (2*k+3+(2*j+g.base)+7)++false::tail) := by
  rcases hg with rfl | rfl
  · change Section (one4++rep pair k++(Gap.a2.prefix++rep pair j++target tail)) _
    refine .even k _ false ([true,true,true,false]++tail) _ [2*j+3,2,2*k+3] ?_ ?_
    · exact left_shallow .a2 j (2*k+3) tail
    · exact right_extra (2*j+3) (2*k+3) tail
  · change Section (one4++rep pair k++(Gap.a3.prefix++rep pair j++target tail)) _
    refine .even k _ false ([true,true,true,false]++tail) _ [2*j+2,2,2*k+3] ?_ ?_
    · exact left_shallow .a3 j (2*k+3) tail
    · exact right_extra (2*j+2) (2*k+3) tail

/-- One crossing without the extra length-two atom: the raw section ends
    in the reset branch. The exposed long gap is exactly 2*k+1. -/
theorem no_extra_hit (g : Gap) (k j : Nat) (tail : List Bool)
    (hg : g = .a1 ∨ g = .f2 ∨ g = .f3) :
    Section (shallow g k j tail)
      (one3++zeros (2*k+1)++true::(ones (2*j+g.base+3)++false::tail)) := by
  rcases hg with rfl | rfl | rfl
  · change Section (one4++rep pair k++(Gap.a1.prefix++rep pair j++target tail)) _
    refine .even k _ false ([true,true,true,false]++tail) _ [2*j+4,2*k+3] ?_ ?_
    · exact left_shallow .a1 j (2*k+3) tail
    · simpa only [Gap.base,show 2*k+1+2=2*k+3 by omega] using right_no_extra (2*j+4) (2*k+1) tail
  · change Section (one3++rep pair k++(Gap.f2.prefix++rep pair j++target tail)) _
    refine .odd k _ false ([true,true,true,false]++tail) _ [2*j+5,2*k+3] ?_ ?_
    · exact left_shallow .f2 j (2*k+3) tail
    · simpa only [Gap.base,show 2*k+1+2=2*k+3 by omega] using right_no_extra (2*j+5) (2*k+1) tail
  · change Section (one3++rep pair k++(Gap.f3.prefix++rep pair j++target tail)) _
    refine .odd k _ false ([true,true,true,false]++tail) _ [2*j+4,2*k+3] ?_ ?_
    · exact left_shallow .f3 j (2*k+3) tail
    · simpa only [Gap.base,show 2*k+1+2=2*k+3 by omega] using right_no_extra (2*j+4) (2*k+1) tail

theorem no_extra_normalized (g : Gap) (k j : Nat) (tail : List Bool)
    (hg : g = .a1 ∨ g = .f2 ∨ g = .f3) (hk : 10 ≤ 2*k+3) :
    OddNormalized (shallow g k j tail)
      (resetOut (2*k+3) (ones (2*j+g.base+3)++false::tail)) := by
  have hs := no_extra_hit g k j tail hg
  have hlead := lead_shallow g k j tail
  refine .reset _ (2*k+3) _ hs ?_ hk (by omega) ?_
  · cases g <;> simp [Gap.mode] at hlead <;> omega
  · rw [show 2*k+3-2=2*k+1 by omega]

/-- A target remains protected by gap one. Before it are either no crossed
    blocks, or one block with a short incoming gap. Only parity matters for
    the F1 ranking. -/
inductive Prefix where
  | tip (odd : Bool)
  | one (odd : Bool) (gap length : Nat)

def rank : Prefix → Nat
  | .tip false => 0
  | .tip true => 1
  | .one false 1 x => if x%2=1 then 2 else 0
  | .one false 2 x => if x%2=0 then 2 else 0
  | .one false 3 x => if x%2=0 then 1 else 0
  | .one true 2 x => if x%2=0 then 3 else 0
  | .one true 3 x => if x%2=0 then 2 else 0
  | _ => 0

/-- Each constructor is a shallow F1 section, projected to the marked prefix
    and allowing either odd reset gap. The source theorems above supply the
    corresponding exact section equations. -/
inductive Hit : Prefix → Prefix → Prop where
  | tip : Hit (.tip true) (.tip false)
  | a1 (x r : Nat) (hx : x%2=1) (hr : r=1 ∨ r=3) :
      Hit (.one false 1 x) (.one false r (x+5))
  | a2 (x : Nat) (hx : x%2=0) : Hit (.one false 2 x) (.tip true)
  | a3 (x : Nat) (hx : x%2=0) : Hit (.one false 3 x) (.tip false)
  | f2 (x r : Nat) (hx : x%2=0) (hr : r=1 ∨ r=3) :
      Hit (.one true 2 x) (.one false r (x+5))
  | f3 (x r : Nat) (hx : x%2=0) (hr : r=1 ∨ r=3) :
      Hit (.one true 3 x) (.one false r (x+6))

theorem hit_decreases {a b : Prefix} (h : Hit a b) : rank b < rank a := by
  cases h with
  | tip => decide
  | a1 x r hx hr =>
    have hp : (x+5)%2=0 := by omega
    rcases hr with rfl | rfl <;> simp [rank,hx,hp]
  | a2 x hx => simp [rank,hx]
  | a3 x hx => simp [rank,hx]
  | f2 x r hx hr =>
    have hp : (x+5)%2=1 := by omega
    rcases hr with rfl | rfl <;> simp [rank,hx,hp]
  | f3 x r hx hr =>
    have hp : (x+6)%2=0 := by omega
    rcases hr with rfl | rfl <;> simp [rank,hx,hp]

inductive Hits : Prefix → Nat → Prefix → Prop where
  | nil (a : Prefix) : Hits a 0 a
  | cons {a b c : Prefix} {n : Nat} (h : Hit a b) (hs : Hits b n c) :
      Hits a (n+1) c

theorem hits_bound {a b : Prefix} {n : Nat} (h : Hits a n b) :
    n+rank b ≤ rank a := by
  induction h with
  | nil a => omega
  | cons h hs ih =>
    have hh := hit_decreases h
    omega

theorem rank_le_three (a : Prefix) : rank a ≤ 3 := by
  cases a with
  | tip h => cases h <;> decide
  | one h g x =>
    cases h <;> cases g with
    | zero => simp [rank]
    | succ g =>
      cases g with
      | zero => simp [rank] <;> split <;> omega
      | succ g =>
        cases g with
        | zero => simp [rank] <;> split <;> omega
        | succ g =>
          cases g with
          | zero => simp [rank] <;> split <;> omega
          | succ g => simp [rank]

theorem at_most_three_hits {a b : Prefix} {n : Nat} (h : Hits a n b) :
    n ≤ 3 := by
  have h1 := hits_bound h
  have h2 := rank_le_three a
  omega

#print axioms tip_hit
#print axioms extra_hit
#print axioms no_extra_hit
#print axioms no_extra_normalized
#print axioms at_most_three_hits
end BB6.Agent26F126ShallowF1
