import C1Code22Rational
import C1Code22Physical
namespace BB6.Agent3C1Code22
open BB6Coverage

def feed {Q : Type} (step : Q → Symbol → Q) (q : Q) (w : List Symbol) : Q :=
  w.foldl step q

theorem feed_append {Q : Type} (step : Q → Symbol → Q) (q : Q) (u v : List Symbol) :
    feed step q (u++v) = feed step (feed step q u) v := by simp [feed,List.foldl_append]

def gstep (q : Fin 5) (a : Symbol) : Fin 5 :=
  if q=4 then 4 else if q=3 then (if a.isNone then 4 else 3)
  else match a with
    | none => 3
    | some true => 1
    | some false => if q=1 then 2 else 4

theorem good_gread {l : List Bool} (h : Good l) :
    feed gstep 0 (bits l.reverse) < 3 := by
  induction h with
  | nil => decide
  | @one l h ih =>
    have hh : ∀ q : Fin 5, q < 3 → feed gstep q (bits [true]) < 3 := by decide
    simpa only [List.reverse_cons,bits_append,feed_append] using hh _ ih
  | @zeroOne l h ih =>
    have hh : ∀ q : Fin 5, q < 3 → feed gstep (feed gstep q (bits [true])) (bits [false]) < 3 := by decide
    simpa only [List.reverse_cons,List.append_assoc,bits_append,feed_append] using hh _ ih

theorem gread_right (r : List Bool) : feed gstep 3 (bits r) = 3 := by
  induction r with
  | nil => rfl
  | cons b r ih => cases b <;> exact ih

theorem gread_to_right (v : List Bool) (q : Fin 5) : feed gstep q (bits v) = 3 → q=3 := by
  induction v generalizing q with
  | nil => exact id
  | cons b v ih =>
    intro hv
    have ht := ih (gstep q (some b)) hv
    have hh : ∀ q : Fin 5, ∀ b : Bool, gstep q (some b)=3 → q=3 := by decide
    exact hh q b ht

theorem word_valid {l : List Bool} (h : Good l) (r : List Bool) : feed gstep 0 (word l r) = 3 := by
  have hh : ∀ q : Fin 5, q < 3 → feed gstep q [none] = 3 := by decide
  rw [word,feed_append,feed_append,hh _ (good_gread h),gread_right]

/-- Finite inductive closure data. All quantifiers are over finite states,
    bits, or the nineteen literal rewrite rules, not over arbitrary words. -/
structure RegularCert (Q : Type) where
  step : Q → Symbol → Q
  start : Q
  badState : Q
  badLoop : ∀ b : Bool, step badState (some b) = badState
  inc : Q → Q → Prop
  incFinal : ∀ p q, inc p q → q=badState → p=badState
  incStep : ∀ p q b, inc p q → inc (step p (some b)) (step q (some b))
  pre : Fin 5 → Q → Prop
  preStart : pre 0 start
  preStep : ∀ g p b, pre g p → pre (gstep g (some b)) (step p (some b))
  cycles : Rule → Fin 5 → Q → Q → Prop
  cycleAny : ∀ a ∈ rules, a.anyLeft=true → ∀ g p, pre g p →
    cycles a (feed gstep g a.in0) (feed step p a.in0) (feed step p a.out0)
  cycleEmpty : ∀ a ∈ rules, a.anyLeft=false →
    cycles a (feed gstep 0 a.in0) (feed step start a.in0) (feed step start a.out0)
  cycleStep : ∀ a ∈ rules, ∀ g p q, cycles a g p q →
    cycles a (feed gstep g a.inLoop) (feed step p a.inLoop) (feed step q a.outLoop)
  cycleExit : ∀ a ∈ rules, ∀ g p q, cycles a g p q → feed gstep g a.in1 = 3 →
    inc (feed step p a.in1) (feed step q a.out1)
  pure : Bool → Q → Prop
  pureStart : pure false start
  pureStep : ∀ b p, pure b p → pure (!b) (step p (some true))
  pureOdd : ∀ p, pure true p → feed step p (W [2,1,0,1]) = badState
  pureEven : ∀ p, pure false p → feed step p (W [2,0,0,0,1]) = badState
  zeroSafe : Q → Prop
  zeroRoot : zeroSafe (feed step start (W [2,1,0,1]))
  zeroStep : ∀ p, zeroSafe p → zeroSafe (step p (some false))
  zeroReject : ∀ p, zeroSafe p → p ≠ badState

namespace RegularCert
variable {Q : Type} (D : RegularCert Q)

theorem inc_feed (p q : Q) (r : List Bool) (h : D.inc p q) :
    D.inc (feed D.step p (bits r)) (feed D.step q (bits r)) := by
  induction r generalizing p q with
  | nil => exact h
  | cons b r ih => exact ih _ _ (D.incStep p q b h)

theorem pre_feed (g : Fin 5) (p : Q) (u : List Bool) (h : D.pre g p) :
    D.pre (feed gstep g (bits u)) (feed D.step p (bits u)) := by
  induction u generalizing g p with
  | nil => exact h
  | cons b u ih => exact ih _ _ (D.preStep g p b h)

theorem cycles_repeat (a : Rule) (ha : a∈rules) (k : Nat) (g : Fin 5) (p q : Q)
    (h : D.cycles a g p q) :
    D.cycles a (feed gstep g (repeatWord a.inLoop k))
      (feed D.step p (repeatWord a.inLoop k)) (feed D.step q (repeatWord a.outLoop k)) := by
  induction k generalizing g p q with
  | zero => exact h
  | succ k ih =>
    simp only [repeatWord,feed_append]
    exact ih _ _ _ (D.cycleStep a ha g p q h)

theorem rewrite_closed {x y : List Symbol} (h : Rewrites x y)
    (hv : feed gstep 0 x = 3) (hy : feed D.step D.start y = D.badState) :
    feed D.step D.start x = D.badState := by
  obtain ⟨a,ha,u,v,k,hu,rfl,rfl⟩ := h
  let g := feed gstep 0 (bits u)
  let p := feed D.step D.start (bits u)
  have hinit : D.cycles a (feed gstep g a.in0) (feed D.step p a.in0) (feed D.step p a.out0) := by
    cases hh : a.anyLeft with
    | false => have he := hu hh; subst u; exact D.cycleEmpty a ha hh
    | true => exact D.cycleAny a ha hh _ _ (D.pre_feed 0 D.start u D.preStart)
  have hc := D.cycles_repeat a ha k _ _ _ hinit
  simp only [inputWord,outputWord,feed_append] at hv hy ⊢
  have hg : feed gstep (feed gstep (feed gstep g a.in0) (repeatWord a.inLoop k)) a.in1 = 3 := by
    exact gread_to_right v _ hv
  have hi := D.cycleExit a ha _ _ _ hc hg
  exact D.incFinal _ _ (D.inc_feed _ _ v hi) hy

theorem sink_feed (r : List Bool) : feed D.step D.badState (bits r) = D.badState := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    change feed D.step (D.step D.badState (some b)) (bits r) = _
    rw [D.badLoop,ih]

theorem pure_feed (l : List Bool) (hp : pureOnes l=true) :
    D.pure (l.length%2==1) (feed D.step D.start (bits l.reverse)) := by
  induction l with
  | nil => exact D.pureStart
  | cons b l ih =>
    cases b with
    | false => simp [pureOnes] at hp
    | true =>
      have hl : pureOnes l=true := by simpa [pureOnes] using hp
      have h := D.pureStep _ _ (ih hl)
      have parity : ((l.length+1)%2==1)= !(l.length%2==1) := by
        have hp : l.length%2=0 ∨ l.length%2=1 := by omega
        have hp' : (l.length+1)%2=1-l.length%2 := by omega
        rw [hp']; rcases hp with hp|hp <;> simp [hp]
      simp only [List.length_cons,parity,List.reverse_cons,bits_append,feed_append]
      exact h

theorem danger_bad {l r : List Bool} (c : Case r) (h : dangerous l c=true) :
    feed D.step D.start (word l r)=D.badState := by
  cases c <;> try simp [dangerous] at h
  case h s =>
    have hp := D.pure_feed l h.1
    have hq : D.pure true (feed D.step D.start (bits l.reverse)) := by simpa [h.2] using hp
    have he := D.pureOdd _ hq
    have hw : word l (true::false::true::s) = bits l.reverse ++ W [2,1,0,1] ++ bits s := by
      simp [word,W,bits,List.append_assoc]
    rw [hw]
    rw [feed_append,feed_append,he,D.sink_feed]
  case i s =>
    have hp := D.pure_feed l h.1
    have hq : D.pure false (feed D.step D.start (bits l.reverse)) := by simpa [h.2] using hp
    have he := D.pureEven _ hq
    have hw : word l (false::false::false::true::s) = bits l.reverse ++ W [2,0,0,0,1] ++ bits s := by
      simp [word,W,bits,List.append_assoc]
    rw [hw]
    rw [feed_append,feed_append,he,D.sink_feed]

def Safe (l r : List Bool) := ∀ n, feed D.step D.start (word l (r++List.replicate n false)) ≠ D.badState

theorem safe_pad {l r : List Bool} (h : D.Safe l r) : D.Safe l (pad r) := by
  intro n
  have h' := h (n+4)
  simpa [pad,List.replicate_succ,List.append_assoc] using h'

theorem root_safe : D.Safe [] [true,false,true] := by
  intro n
  have h : D.zeroSafe (feed D.step (feed D.step D.start (W [2,1,0,1])) (bits (List.replicate n false))) := by
    induction n with
    | zero => exact D.zeroRoot
    | succ n ih =>
      rw [List.replicate_succ']
      rw [bits_append,feed_append]
      exact D.zeroStep _ ih
  exact D.zeroReject _ h

theorem rewrite_extend {x y : List Symbol} (h : Rewrites x y) (v : List Bool) :
    Rewrites (x++bits v) (y++bits v) := by
  obtain ⟨a,ha,u,w,k,hu,rfl,rfl⟩ := h
  refine ⟨a,ha,u,w++v,k,hu,?_,?_⟩ <;> simp [inputWord,outputWord,bits_append,List.append_assoc]

theorem safe_step {l r : List Bool} (hg : Good l) (hSafe : D.Safe l r) :
    let o := returnStep l (nextCase r)
    o.hole=false ∧ D.Safe o.config.left o.config.right := by
  have hp := D.safe_pad hSafe
  have hn : (returnStep l (nextCase r)).hole=false := by
    cases hs : (returnStep l (nextCase r)).hole with
    | false => rfl
    | true =>
      rw [macro_hole hg] at hs
      exact False.elim (hp 0 (by simpa using D.danger_bad _ hs))
  refine ⟨hn,?_⟩
  intro n hbad
  have hr := macro_rewrite hg (nextCase r) hn
  have hrew := rewrite_extend hr (List.replicate n false)
  have hrew' : Rewrites (word l (pad r++List.replicate n false))
      (word (returnStep l (nextCase r)).config.left ((returnStep l (nextCase r)).config.right++List.replicate n false)) := by
    simpa only [word,bits_append,List.append_assoc] using hrew
  exact hp n (D.rewrite_closed hrew' (word_valid hg _) hbad)

theorem trace_safe (n : Nat) : (trace n).hole=false ∧ D.Safe (trace n).config.left (trace n).config.right := by
  induction n with
  | zero => exact ⟨rfl,D.root_safe⟩
  | succ n ih =>
    simp only [trace,ih.1,Bool.false_eq_true,ite_false,add]
    exact D.safe_step (trace_good n ih.1) ih.2

theorem cover (D : RegularCert Q) : Cover NeverHalts machine := cover_iff_safe.mpr (fun n => (D.trace_safe n).1)

#print axioms cover

end RegularCert
end BB6.Agent3C1Code22
