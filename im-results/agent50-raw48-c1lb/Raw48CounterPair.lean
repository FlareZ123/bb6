import Raw48CounterCore

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw48CounterPair
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw48Counter

/-- Two literal one-hole tables, distinguished only by F0's written bit. -/
def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,2⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨v,true,0⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

def O : List Bool := [true,true,true,true,true]
def Z : List Bool := [false,false,false,false,false]
def P : List Bool := [false,false,false]

inductive Digits : List Bool → Prop where
  | nil : Digits []
  | zero {r} : Digits r → Digits (Z ++ r)
  | one {r} : Digits r → Digits (O ++ r)

def RightOK (r : List Bool) : Prop := r = [] ∨ ∃ w, Digits w ∧ r = P ++ w

def a (v : Bool) (k : Nat) (r : List Bool) : Z0 :=
  ⟨0,[false,v] ++ rep O k ++ [false],r⟩

def Good (v : Bool) (c : Z0) : Prop := ∃ k r, RightOK r ∧ c = a v k r

def prefixCost (v : Bool) : Nat := if v then 8 else 10

theorem prefix_nil (v : Bool) (L : List Bool) :
    run0 (table v) (prefixCost v) ⟨0,false::v::L,[]⟩ = some ⟨4,L,O⟩ := by
  cases v <;> rfl

theorem prefix_cons (v : Bool) (L R : List Bool) :
    run0 (table v) (prefixCost v) ⟨0,false::v::L,P++R⟩ = some ⟨4,L,O++R⟩ := by
  cases v <;> rfl

theorem clear (v : Bool) (k : Nat) (L R : List Bool) :
    run0 (table v) (5*k) ⟨4,rep O k ++ L,R⟩ = some ⟨4,L,rep Z k ++ R⟩ := by
  simpa only [List.nil_append] using
    sweepL (table v) 4 [] [] O Z 5 (by intro L R; rfl) k L R

theorem zero_digits (n : Nat) {r : List Bool} (hr : Digits r) : Digits (rep Z n ++ r) := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    simpa only [rep,List.append_assoc] using Digits.zero ih

theorem f_first (v : Bool) (r : List Bool) :
    run0 (table v) 5 ⟨4,[false],O++r⟩ = some ⟨5,O++[false],r⟩ := by rfl

theorem f_block (v : Bool) (L R : List Bool) :
    run0 (table v) 5 ⟨5,true::L,O++R⟩ = some ⟨5,true::(O++L),R⟩ := by rfl

theorem f_one (v : Bool) (k : Nat) (r : List Bool) :
    run0 (table v) 5 ⟨5,rep O (k+1)++[false],O++r⟩ =
      some ⟨5,rep O (k+2)++[false],r⟩ := by
  simp only [rep,O,List.cons_append,List.nil_append]
  rfl

theorem f_end_nil (v : Bool) (k : Nat) :
    run0 (table v) 2 ⟨5,rep O (k+1)++[false],[]⟩ = some (a v (k+1) []) := by
  simp only [a,rep,O,List.cons_append,List.nil_append]
  rfl

theorem f_end_zero (v : Bool) (k : Nat) (r : List Bool) :
    run0 (table v) 2 ⟨5,rep O (k+1)++[false],Z++r⟩ = some (a v (k+1) (P++r)) := by
  simp only [a,rep,O,Z,P,List.cons_append,List.nil_append]
  rfl

theorem f_progress (v : Bool) (r : List Bool) (hr : Digits r) (k : Nat) :
    ∃ n c, 0 < n ∧ run0 (table v) n ⟨5,rep O (k+1)++[false],r⟩ = some c ∧ Good v c := by
  induction hr generalizing k with
  | nil =>
    exact ⟨2,a v (k+1) [],by decide,f_end_nil v k, k+1,[],Or.inl rfl,rfl⟩
  | zero hr ih =>
    rename_i r
    exact ⟨2,a v (k+1) (P++r),by decide,f_end_zero v k r,k+1,P++r,Or.inr ⟨r,hr,rfl⟩,rfl⟩
  | one hr ih =>
    rename_i r
    obtain ⟨n,c,hn,hc,hg⟩ := ih (k+1)
    exact ⟨5+n,c,by omega,join0 (f_one v k r) hc,hg⟩

theorem e_end (v : Bool) (r : List Bool) :
    run0 (table v) 2 ⟨4,[false],Z++r⟩ = some (a v 0 (P++r)) := by rfl

theorem a_progress (v : Bool) (c : Z0) (hc : Good v c) :
    ∃ n c', 0 < n ∧ run0 (table v) n c = some c' ∧ Good v c' := by
  obtain ⟨k,r,hr,rfl⟩ := hc
  have hprefix : ∃ w, Digits w ∧ run0 (table v) (prefixCost v) (a v k r) =
      some ⟨4,rep O k ++ [false],O++w⟩ := by
    rcases hr with rfl | ⟨w,hw,rfl⟩
    · exact ⟨[],Digits.nil,prefix_nil v _⟩
    · exact ⟨w,hw,prefix_cons v _ w⟩
  obtain ⟨w,hw,hp⟩ := hprefix
  have hclear := join0 hp (clear v k [false] (O++w))
  cases k with
  | zero =>
    have hfirst := f_first v w
    obtain ⟨n,c,hn,hc,hg⟩ := f_progress v w hw 0
    exact ⟨(prefixCost v + 5*0)+5+n,c,by omega,join0 (join0 hclear hfirst) hc,hg⟩
  | succ k =>
    have hclear' : run0 (table v) (prefixCost v+5*(k+1)) (a v (k+1) r) =
        some ⟨4,[false],Z++(rep Z k++(O++w))⟩ := by
      simpa only [rep,List.append_assoc] using hclear
    have h := join0 hclear' (e_end v (rep Z k++(O++w)))
    exact ⟨prefixCost v+5*(k+1)+2,a v 0 (P++(rep Z k++(O++w))),by omega,h,
      0,_,Or.inr ⟨_,zero_digits k (Digits.one hw),rfl⟩,rfl⟩

theorem entry (v : Bool) : run0 (table v) 17 ⟨0,[],[]⟩ = some (a v 1 []) := by
  cases v <;> rfl

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_progress (table v) (Good v) ⟨17,a v 1 [],entry v,1,[],Or.inl rfl,rfl⟩ (a_progress v) m hm

#print axioms never
end BB6.Agent50Raw48CounterPair
