import SweepPumping
import WeightedTNF

namespace BB6.Agent17ZeroLF
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def p (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,if v then 3 else 1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | _,_ => none

def ones := rep [true]
def zeros := rep [false]
def startQ (v : Bool) : Fin 6 := if v then 3 else 1
def otherQ (v : Bool) : Fin 6 := if v then 1 else 3

def cfg (n : Nat) (tail : List Bool) : Z0 := ⟨5,false::(ones n++tail),[false]⟩

theorem entry (v : Bool) : run0 (p v) 6 ⟨0,[],[]⟩ = some (cfg 2 []) := by cases v <;> rfl

theorem ones_pair (k : Nat) : rep [true,true] k = ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+1+1 by omega]; rfl

theorem pairSweep (v : Bool) (k : Nat) (L R : List Bool) :
    run0 (p v) (2*k) ⟨startQ v,ones (2*k)++L,R⟩ = some ⟨startQ v,L,ones (2*k)++R⟩ := by
  have h := sweepL (p v) (startQ v) [] [] [true,true] [true,true] 2
    (by intro L R; cases v <;> rfl) k L R
  simpa only [List.nil_append,ones_pair] using h

theorem sweep_even (v : Bool) (k : Nat) (T : List Bool) :
    run0 (p v) (2*k+3) (cfg (2*k+2) T) = some ⟨otherQ v,T,ones (2*k+1)++[false,false,false]⟩ := by
  have h1 : run0 (p v) 2 (cfg (2*k+2) T) = some ⟨startQ v,ones (2*k)++true::T,[false,false,false]⟩ := by
    unfold cfg; change run0 (p v) 2 ⟨5,false::true::true::(ones (2*k)++T),[false]⟩ = _
    -- move one leading true to the far end of the sweep block
    have h : true::(ones (2*k)++T) = ones (2*k)++true::T := by
      induction (2*k) with
      | zero => rfl
      | succ n ih => change true::true::(ones n++T) = true::(ones n++true::T); rw [ih]
    rw [← h]
    cases v <;> rfl
  have h2 := pairSweep v k (true::T) [false,false,false]
  have h3 : run0 (p v) 1 ⟨startQ v,true::T,ones (2*k)++[false,false,false]⟩ = some ⟨otherQ v,T,ones (2*k+1)++[false,false,false]⟩ := by cases v <;> rfl
  have H := join0 (join0 h1 h2) h3
  rwa [show 2+2*k+1=2*k+3 by omega] at H

theorem sweep_odd (v : Bool) (k : Nat) (T : List Bool) :
    run0 (p v) (2*k+4) (cfg (2*k+3) T) = some ⟨startQ v,T,ones (2*k+2)++[false,false,false]⟩ := by
  have h1 : run0 (p v) 2 (cfg (2*k+3) T) = some ⟨startQ v,ones (2*(k+1))++T,[false,false,false]⟩ := by
    rw [show 2*(k+1)=2*k+2 by omega]; cases v <;> rfl
  have h2 := pairSweep v (k+1) T [false,false,false]
  rw [show 2*(k+1)=2*k+2 by omega] at h2
  have H := join0 h1 h2
  rwa [show 2+(2*k+2)=2*k+4 by omega] at H

theorem b1 (v : Bool) (k : Nat) (T : List Bool) :
    run0 (p v) 1 ⟨1,false::T,ones (k+1)++[false,false,false]⟩ =
      some ⟨2,true::true::T,ones k++[false,false,false]⟩ := by cases v <;> rfl

theorem bblank (v : Bool) (k : Nat) :
    run0 (p v) 1 ⟨1,[],ones (k+1)++[false,false,false]⟩ =
      some ⟨2,[true,true],ones k++[false,false,false]⟩ := by cases v <;> rfl

theorem d3 (v : Bool) (k : Nat) (T : List Bool) :
    run0 (p v) 9 ⟨3,false::false::false::T,ones (k+1)++[false,false,false]⟩ =
      some ⟨2,true::true::true::true::T,ones k++[false,false,false]⟩ := by cases v <;> rfl

theorem dblank (v : Bool) (k : Nat) :
    run0 (p v) 9 ⟨3,[],ones (k+1)++[false,false,false]⟩ =
      some ⟨2,[true,true,true,true],ones k++[false,false,false]⟩ := by cases v <;> rfl

theorem clear (v : Bool) (k : Nat) (T : List Bool) :
    run0 (p v) (k+12) ⟨2,true::T,ones k++[false,false,false]⟩ =
      some (cfg 2 (zeros k++T)) := by
  have h1 := sweepR (p v) 2 [true] [] [true] [false] 1
    (by intro L R; cases v <;> rfl) k T [false,false,false]
  simp only [List.nil_append,List.singleton_append,Nat.one_mul] at h1
  change run0 (p v) k ⟨2,true::T,ones k++[false,false,false]⟩ = some ⟨2,true::(zeros k++T),[false,false,false]⟩ at h1
  have h2 : run0 (p v) 12 ⟨2,true::(zeros k++T),[false,false,false]⟩ = some (cfg 2 (zeros k++T)) := by cases v <;> rfl
  exact join0 h1 h2

def c (v s : Bool) : Nat := if v == s then 3 else 1

def Head (v s : Bool) (n : Nat) : Prop := 2 ≤ n ∧ (n-2)%4 = if s then c v false else 0

theorem run_finite (v s : Bool) (n : Nat) (h : Head v s n) (T : List Bool) :
    run0 (p v) (2*n+12+8*(c v s/3)) (cfg n (zeros (c v s)++T)) = some (cfg 2 (zeros (n-2)++ones (c v s)++T)) := by
  cases v <;> cases s <;> simp [Head,c] at h ⊢
  · obtain ⟨k,hk⟩ : ∃ k : Nat, n=2*k+2 := ⟨(n-2)/2,by omega⟩
    subst n
    have h1 := sweep_even false k (zeros 3++T)
    have h2 := d3 false (2*k) T
    have h3 := clear false (2*k) (ones 3++T)
    have H := join0 (join0 h1 h2) h3
    simpa [otherQ,zeros,ones,rep,List.append_assoc,show 2*k+2-2=2*k by omega,show 2*k+3+9+(2*k+12)=2*(2*k+2)+12+8 by omega] using H
  · obtain ⟨k,hk⟩ : ∃ k : Nat, n=2*k+3 := ⟨(n-3)/2,by omega⟩
    subst n
    have h1 := sweep_odd false k (zeros 1++T)
    have h2 := b1 false (2*k+1) T
    have h3 := clear false (2*k+1) (ones 1++T)
    have H := join0 (join0 h1 h2) h3
    simpa [startQ,zeros,ones,rep,List.append_assoc,show 2*k+3-2=2*k+1 by omega,show 2*k+4+1+(2*k+1+12)=2*(2*k+3)+12 by omega] using H
  · obtain ⟨k,hk⟩ : ∃ k : Nat, n=2*k+2 := ⟨(n-2)/2,by omega⟩
    subst n
    have h1 := sweep_even true k (zeros 1++T)
    have h2 := b1 true (2*k) T
    have h3 := clear true (2*k) (ones 1++T)
    have H := join0 (join0 h1 h2) h3
    simpa [otherQ,zeros,ones,rep,List.append_assoc,show 2*k+2-2=2*k by omega,show 2*k+3+1+(2*k+12)=2*(2*k+2)+12 by omega] using H
  · obtain ⟨k,hk⟩ : ∃ k : Nat, n=2*k+3 := ⟨(n-3)/2,by omega⟩
    subst n
    have h1 := sweep_odd true k (zeros 3++T)
    have h2 := d3 true (2*k+1) T
    have h3 := clear true (2*k+1) (ones 3++T)
    have H := join0 (join0 h1 h2) h3
    simpa [startQ,zeros,ones,rep,List.append_assoc,show 2*k+3-2=2*k+1 by omega,show 2*k+4+9+(2*k+1+12)=2*(2*k+3)+12+8 by omega] using H

theorem run_blank (v s : Bool) (n : Nat) (h : Head v s n) :
    run0 (p v) (2*n+12+8*(c v s/3)) (cfg n []) = some (cfg 2 (zeros (n-2)++ones (c v s))) := by
  cases v <;> cases s <;> simp [Head,c] at h ⊢
  · obtain ⟨k,hk⟩ : ∃ k : Nat, n=2*k+2 := ⟨(n-2)/2,by omega⟩
    subst n
    have h1 := sweep_even false k []
    have h2 := dblank false (2*k)
    have h3 := clear false (2*k) (ones 3)
    have H := join0 (join0 h1 h2) h3
    simpa [otherQ,zeros,ones,rep,List.append_assoc,show 2*k+2-2=2*k by omega,show 2*k+3+9+(2*k+12)=2*(2*k+2)+12+8 by omega] using H
  · obtain ⟨k,hk⟩ : ∃ k : Nat, n=2*k+3 := ⟨(n-3)/2,by omega⟩
    subst n
    have h1 := sweep_odd false k []
    have h2 := bblank false (2*k+1)
    have h3 := clear false (2*k+1) (ones 1)
    have H := join0 (join0 h1 h2) h3
    simpa [startQ,zeros,ones,rep,List.append_assoc,show 2*k+3-2=2*k+1 by omega,show 2*k+4+1+(2*k+1+12)=2*(2*k+3)+12 by omega] using H
  · obtain ⟨k,hk⟩ : ∃ k : Nat, n=2*k+2 := ⟨(n-2)/2,by omega⟩
    subst n
    have h1 := sweep_even true k []
    have h2 := bblank true (2*k)
    have h3 := clear true (2*k) (ones 1)
    have H := join0 (join0 h1 h2) h3
    simpa [otherQ,zeros,ones,rep,List.append_assoc,show 2*k+2-2=2*k by omega,show 2*k+3+1+(2*k+12)=2*(2*k+2)+12 by omega] using H
  · obtain ⟨k,hk⟩ : ∃ k : Nat, n=2*k+3 := ⟨(n-3)/2,by omega⟩
    subst n
    have h1 := sweep_odd true k []
    have h2 := dblank true (2*k+1)
    have h3 := clear true (2*k+1) (ones 3)
    have H := join0 (join0 h1 h2) h3
    simpa [startQ,zeros,ones,rep,List.append_assoc,show 2*k+3-2=2*k+1 by omega,show 2*k+4+9+(2*k+1+12)=2*(2*k+3)+12+8 by omega] using H

inductive Tail (v : Bool) : Bool → List (Nat × Nat) → Prop where
  | nil (s) : Tail v s []
  | a {s g m rs} : 0<g → 0<m → g%4=c v s → m%4=0 → Tail v (!s) rs → Tail v s ((g,m)::rs)
  | b {s g m rs} : 0<g → 0<m → g%4=c v s → m%4=c v (!s) → Tail v s rs → Tail v s ((g,m)::rs)
  | d {s g m rs} : 0<g → 0<m → g%4=0 → m%4=0 → Tail v s rs → Tail v s ((g,m)::rs)
  | e {s g m rs} : 0<g → 0<m → g%4=0 → m%4=c v s → Tail v (!s) rs → Tail v s ((g,m)::rs)

theorem c_pos (v s : Bool) : 0<c v s := by cases v <;> cases s <;> decide

theorem c_mod (v s : Bool) : c v s % 4 = c v s := by cases v <;> cases s <;> decide

theorem c_flip (v s : Bool) : c v s + c v (!s) = 4 := by cases v <;> cases s <;> decide

theorem gap_ge {v s g m rs} (h : Tail v s ((g,m)::rs)) : c v s ≤ g := by
  cases h <;> cases v <;> cases s <;> simp [c] at * <;> omega

theorem tail_sub {v s g m rs} (h : Tail v s ((g,m)::rs)) (hg : c v s < g) :
    Tail v (!s) ((g-c v s,m)::rs) := by
  cases h with
  | a h1 h2 h3 h4 ht =>
    apply Tail.d (by omega) h2 _ h4 ht
    cases v <;> cases s <;> simp [c] at * <;> omega
  | b h1 h2 h3 h4 ht =>
    refine Tail.e (by omega) h2 ?_ h4 ?_
    · cases v <;> cases s <;> simp [c] at * <;> omega
    · simpa using ht
  | d h1 h2 h3 h4 ht =>
    refine Tail.a (by omega) h2 ?_ h4 ?_
    · cases v <;> cases s <;> simp [c] at * <;> omega
    · simpa using ht
  | e h1 h2 h3 h4 ht =>
    refine Tail.b (by omega) h2 ?_ ?_ ht
    · cases v <;> cases s <;> simp [c] at * <;> omega
    · simpa using h4

theorem gap_eq_cases {v s m rs} (h : Tail v s ((c v s,m)::rs)) :
    0<m ∧ ((m%4=0 ∧ Tail v (!s) rs) ∨ (m%4=c v (!s) ∧ Tail v s rs)) := by
  cases h with
  | a _ hm _ hr ht => exact ⟨hm,Or.inl ⟨hr,ht⟩⟩
  | b _ hm _ hr ht => exact ⟨hm,Or.inr ⟨hr,ht⟩⟩
  | d _ _ h _ _ => rw [c_mod] at h; have hp := c_pos v s; omega
  | e _ _ h _ _ => rw [c_mod] at h; have hp := c_pos v s; omega

theorem prepend_c {v s n m rs} (hn : Head v s n) (hn2 : 2<n) (hm : 0<m)
    (hmod : m%4=c v s) (ht : Tail v (!s) rs) : Tail v false ((n-2,m)::rs) := by
  cases s with
  | false => exact Tail.e (by omega) hm hn.2 hmod ht
  | true => exact Tail.b (by omega) hm hn.2 hmod ht

theorem prepend_zero {v s n m rs} (hn : Head v s n) (hn2 : 2<n) (hm : 0<m)
    (hmod : m%4=0) (ht : Tail v s rs) : Tail v false ((n-2,m)::rs) := by
  cases s with
  | false => exact Tail.d (by omega) hm hn.2 hmod ht
  | true => exact Tail.a (by omega) hm hn.2 hmod ht

def encode : List (Nat × Nat) → List Bool
  | [] => []
  | (g,m)::rs => zeros g++ones m++encode rs

theorem rep_add (P : List Bool) (n m : Nat) : rep P (n+m) = rep P n ++ rep P m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [show n+1+m=n+m+1 by omega,rep,ih,rep,List.append_assoc]

theorem zeros_add (n m : Nat) : zeros (n+m) = zeros n ++ zeros m := rep_add _ _ _
theorem ones_add (n m : Nat) : ones (n+m) = ones n ++ ones m := rep_add _ _ _

theorem cfg_merge (k m : Nat) (T : List Bool) : cfg k (ones m++T) = cfg (k+m) T := by
  simp only [cfg,ones_add,List.append_assoc]

theorem head2 (v : Bool) : Head v false 2 := by simp [Head]
theorem head2_s {v s : Bool} (h : Head v s 2) : s=false := by cases v <;> cases s <;> simp [Head,c] at *

def Inv (v : Bool) (z : Z0) : Prop := ∃ s n rs, Head v s n ∧ Tail v s rs ∧ z=cfg n (encode rs)

theorem inv_blank (v s : Bool) (n : Nat) (h : Head v s n) : Inv v (cfg 2 (zeros (n-2)++ones (c v s))) := by
  by_cases hn : n=2
  · subst n; have hs := head2_s h; subst s
    refine ⟨true,2+c v false,[],?_,Tail.nil _,?_⟩
    · cases v <;> simp [Head,c]
    · simpa [encode,zeros,rep] using cfg_merge 2 (c v false) []
  · have hn2 : 2<n := by have := h.1; omega
    refine ⟨false,2,[(n-2,c v s)],head2 v,prepend_c h hn2 (c_pos v s) (c_mod v s) (Tail.nil _),?_⟩
    simp [encode]

theorem inv_sub {v s n g m rs} (h : Head v s n) (ht : Tail v s ((g,m)::rs)) (hg : c v s < g) :
    Inv v (cfg 2 (zeros (n-2)++ones (c v s)++encode ((g-c v s,m)::rs))) := by
  have ht' := tail_sub ht hg
  by_cases hn : n=2
  · subst n; have hs := head2_s h; subst s
    refine ⟨true,2+c v false,_,?_,ht',?_⟩
    · cases v <;> simp [Head,c]
    · simpa [zeros,rep] using cfg_merge 2 (c v false) (encode ((g-c v false,m)::rs))
  · have hn2 : 2<n := by have := h.1; omega
    exact ⟨false,2,_,head2 v,prepend_c h hn2 (c_pos v s) (c_mod v s) ht',rfl⟩

theorem inv_merge {v s n m rs} (h : Head v s n) (ht : Tail v s ((c v s,m)::rs)) :
    Inv v (cfg 2 (zeros (n-2)++ones (c v s)++ones m++encode rs)) := by
  have hm := gap_eq_cases ht
  rw [List.append_assoc (zeros (n-2)),← ones_add,List.append_assoc]
  have H : 0<c v s+m := by have := c_pos v s; omega
  by_cases hn : n=2
  · subst n; have hs := head2_s h; subst s
    rcases hm.2 with ⟨hmod,hr⟩ | ⟨hmod,hr⟩
    · refine ⟨true,2+(c v false+m),rs,?_,hr,?_⟩
      · cases v <;> simp [Head,c] at * <;> omega
      · simpa [zeros,rep] using cfg_merge 2 (c v false+m) (encode rs)
    · refine ⟨false,2+(c v false+m),rs,?_,hr,?_⟩
      · cases v <;> simp [Head,c] at * <;> omega
      · simpa [zeros,rep] using cfg_merge 2 (c v false+m) (encode rs)
  · have hn2 : 2<n := by have := h.1; omega
    rcases hm.2 with ⟨hmod,hr⟩ | ⟨hmod,hr⟩
    · have hh : (c v s+m)%4=c v s := by cases v <;> cases s <;> simp [c] at * <;> omega
      exact ⟨false,2,_,head2 v,prepend_c h hn2 H hh hr,by simp [encode,List.append_assoc]⟩
    · have hh : (c v s+m)%4=0 := by cases v <;> cases s <;> simp [c] at * <;> omega
      exact ⟨false,2,_,head2 v,prepend_zero h hn2 H hh hr,by simp [encode,List.append_assoc]⟩

theorem progress (v : Bool) (z : Z0) (hz : Inv v z) : ∃ k z', 0<k ∧ run0 (p v) k z=some z' ∧ Inv v z' := by
  obtain ⟨s,n,rs,hn,ht,rfl⟩ := hz
  cases rs with
  | nil => exact ⟨_,_,by omega,run_blank v s n hn,inv_blank v s n hn⟩
  | cons a rs =>
    rcases a with ⟨g,m⟩
    have hg := gap_ge ht
    by_cases he : g=c v s
    · subst g
      have h := run_finite v s n hn (ones m++encode rs)
      refine ⟨2*n+12+8*(c v s/3),cfg 2 (zeros (n-2)++ones (c v s)++(ones m++encode rs)),by omega,?_,?_⟩
      · simpa only [encode,List.append_assoc] using h
      · simpa only [List.append_assoc] using inv_merge hn ht
    · have hlt : c v s<g := by omega
      have hh : g=c v s+(g-c v s) := by omega
      have h := run_finite v s n hn (encode ((g-c v s,m)::rs))
      refine ⟨2*n+12+8*(c v s/3),cfg 2 (zeros (n-2)++ones (c v s)++encode ((g-c v s,m)::rs)),by omega,?_,?_⟩
      · rw [show encode ((g,m)::rs)=zeros (c v s)++encode ((g-c v s,m)::rs) by simp only [encode,← List.append_assoc,← zeros_add]; rw [← hh]]
        exact h
      · exact inv_sub hn ht hlt

open BB6Coverage.Agent50Zipper

theorem never (v : Bool) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t z, k≤t ∧ run0 (p v) t ⟨0,[],[]⟩=some z ∧ Inv v z := by
    intro k; induction k with
    | zero => exact ⟨6,_,by decide,entry v,⟨false,2,[],head2 v,Tail.nil _,rfl⟩⟩
    | succ k ih =>
      obtain ⟨t,z,ht,hr,hi⟩ := ih
      obtain ⟨c,z',hc,hr',hi'⟩ := progress v z hi
      exact ⟨t+c,z',by omega,join0 hr hr',hi'⟩
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := arbitrary n
  have hz : (zrun (p v) t start).map project = some z := (run_project (p v) t start).trans hr
  cases he : zrun (p v) t start with
  | none => simp [he] at hz
  | some w =>
    have H := zrun_sound (p v) m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl

open BB6.Agent13BlankDelay

theorem safe (v : Bool) (m : Machine) (hm : compatible (p v) m) : WeightedBound 1000 m := weighted_never 1000 m (never v m hm)

#print axioms run_finite
#print axioms run_blank
#print axioms progress
#print axioms never
#print axioms safe
end BB6.Agent17ZeroLF
