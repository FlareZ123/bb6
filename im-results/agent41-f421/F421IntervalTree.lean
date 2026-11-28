import Std

set_option linter.unusedSimpArgs false

namespace F421IntervalTree

/-- A compressed dyadic segment tree. Uniform nodes can represent enormous
    ranges without expanding leaves. A branch's cache includes its lazy shift. -/
inductive Tree : Nat → Type
  | uniform (d v : Nat) : Tree d
  | branch {d : Nat} (shift cached : Nat) (l r : Tree d) : Tree (d+1)

def total : {d : Nat} → Tree d → Nat
  | _, .uniform d v => v*2^d
  | _, .branch _ c _ _ => c

def mkBranch {d : Nat} (s : Nat) (l r : Tree d) : Tree (d+1) :=
  .branch s ((total l+total r)*2^s) l r

def doubleAll : {d : Nat} → Tree d → Tree d
  | _, .uniform d v => .uniform d (2*v)
  | _, .branch s c l r => .branch (s+1) (2*c) l r

def WellFormed : {d : Nat} → Tree d → Prop
  | _, .uniform _ _ => True
  | _, .branch s c l r => c=(total l+total r)*2^s ∧ WellFormed l ∧ WellFormed r

def value : {d : Nat} → Tree d → Nat → Nat → Nat
  | _, .uniform _ v, _, _ => v
  | _, @Tree.branch d s _ l r, a, t =>
    (if t<a+2^d then value l a t else value r (a+2^d) t)*2^s

/-- Mathematical finite sum, used only in the soundness proof. -/
def sumN (f : Nat→Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN f a n + f (a+n)

theorem sumN_add (f : Nat→Nat) (a n m : Nat) :
    sumN f a (n+m)=sumN f a n+sumN f (a+n) m := by
  induction m with
  | zero => simp [sumN]
  | succ m ih =>
    change sumN f a (n+m)+f (a+(n+m))=sumN f a n+(sumN f (a+n) m+f (a+n+m))
    rw [ih]
    simp only [Nat.add_assoc]

theorem sumN_congr (f g : Nat→Nat) (a n : Nat)
    (h : ∀ t, a≤t → t<a+n → f t=g t) : sumN f a n=sumN g a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun t h1 h2 => h t h1 (by omega)),h (a+n) (by omega) (by omega)]

theorem sumN_const (v a n : Nat) : sumN (fun _=>v) a n=v*n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN,ih,Nat.mul_succ]

theorem sumN_mul (f : Nat→Nat) (a n k : Nat) :
    sumN (fun t=>f t*k) a n=sumN f a n*k := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN,ih,Nat.add_mul]

def clip (lo hi : Nat) (f : Nat→Nat) (t : Nat) : Nat :=
  if lo≤t ∧ t<hi then f t else 0

theorem clip_mul (lo hi k : Nat) (f : Nat→Nat) (t : Nat) :
    clip lo hi (fun x=>f x*k) t=clip lo hi f t*k := by
  unfold clip
  split <;> simp

theorem sumN_clip_const (v a n lo hi : Nat) :
    sumN (clip lo hi (fun _=>v)) a n=v*(min hi (a+n)-max lo a) := by
  induction n with
  | zero =>
    have h : min hi a≤max lo a := by omega
    simp [sumN,Nat.sub_eq_zero_of_le h]
  | succ n ih =>
    simp only [sumN,ih,clip]
    by_cases h : lo≤a+n ∧ a+n<hi
    · have he : min hi (a+(n+1))-max lo a=(min hi (a+n)-max lo a)+1 := by omega
      simp [h,he,Nat.mul_add]
    · have he : min hi (a+(n+1))-max lo a=min hi (a+n)-max lo a := by omega
      simp [h,he]

theorem total_correct {d : Nat} (tr : Tree d) (a : Nat) (h : WellFormed tr) :
    total tr=sumN (value tr a) a (2^d) := by
  induction tr generalizing a with
  | uniform d v => exact (sumN_const v a (2^d)).symm
  | @branch d s c l r ihl ihr =>
    have hl := ihl a h.2.1
    have hr := ihr (a+2^d) h.2.2
    rw [Nat.pow_succ,show 2^d*2=2^d+2^d by omega,sumN_add]
    have heL : sumN (value (Tree.branch s c l r) a) a (2^d)=
        sumN (fun t=>value l a t*2^s) a (2^d) := by
      apply sumN_congr
      intro t _ ht
      simp [value,ht]
    have heR : sumN (value (Tree.branch s c l r) a) (a+2^d) (2^d)=
        sumN (fun t=>value r (a+2^d) t*2^s) (a+2^d) (2^d) := by
      apply sumN_congr
      intro t ht _
      simp [value,show ¬t<a+2^d by omega]
    rw [heL,heR,sumN_mul,sumN_mul,←hl,←hr]
    exact h.1.trans (Nat.add_mul _ _ _)

/-- Exact range query. No tree unfolding when the requested range covers a
    cached node, and no expansion of partially intersected uniform nodes. -/
def query : {d : Nat} → Tree d → Nat → Nat → Nat → Nat
  | d, tr, a, lo, hi =>
    if hi≤a ∨ a+2^d≤lo then 0
    else if lo≤a ∧ a+2^d≤hi then total tr
    else match tr with
    | .uniform _ v => v*(min hi (a+2^d)-max lo a)
    | @Tree.branch e s _ l r =>
      (query l a lo hi+query r (a+2^e) lo hi)*2^s

theorem query_correct {d : Nat} (tr : Tree d) (a lo hi : Nat) (h : WellFormed tr) :
    query tr a lo hi=sumN (clip lo hi (value tr a)) a (2^d) := by
  induction tr generalizing a with
  | uniform d v =>
    simp only [query,value]
    rw [sumN_clip_const]
    by_cases hd : hi≤a ∨ a+2^d≤lo
    · have he : min hi (a+2^d)-max lo a=0 := by omega
      simp [hd,he]
    · by_cases hf : lo≤a ∧ a+2^d≤hi
      · have he : min hi (a+2^d)-max lo a=2^d := by
          rw [Nat.min_eq_right hf.2,Nat.max_eq_right hf.1]
          exact Nat.add_sub_cancel_left a (2^d)
        simp [hd,hf,he,total]
      · simp [hd,hf]
  | @branch d s c l r ihl ihr =>
    rw [query]
    by_cases hd : hi≤a ∨ a+2^(d+1)≤lo
    · simp only [ite_eq_left hd]
      rw [show sumN (clip lo hi (value (Tree.branch s c l r) a)) a (2^(d+1))=
        sumN (fun _=>0) a (2^(d+1)) by
          apply sumN_congr
          intro t ht1 ht2
          simp [clip,show ¬(lo≤t ∧ t<hi) by omega]]
      simp [sumN_const]
    · simp only [ite_eq_right hd]
      by_cases hf : lo≤a ∧ a+2^(d+1)≤hi
      · simp only [ite_eq_left hf]
        rw [total_correct _ a h]
        apply sumN_congr
        intro t ht1 ht2
        simp [clip,show lo≤t ∧ t<hi by omega]
      · simp only [ite_eq_right hf]
        rw [ihl a h.2.1,ihr (a+2^d) h.2.2]
        rw [Nat.pow_succ,show 2^d*2=2^d+2^d by omega,sumN_add]
        have heL : sumN (clip lo hi (value (Tree.branch s c l r) a)) a (2^d)=
            sumN (fun t=>clip lo hi (value l a) t*2^s) a (2^d) := by
          apply sumN_congr
          intro t _ ht
          simp only [clip,value,ite_eq_left ht]
          split <;> simp
        have heR : sumN (clip lo hi (value (Tree.branch s c l r) a)) (a+2^d) (2^d)=
            sumN (fun t=>clip lo hi (value r (a+2^d)) t*2^s) (a+2^d) (2^d) := by
          apply sumN_congr
          intro t ht _
          simp only [clip,value,ite_eq_right (show ¬t<a+2^d by omega)]
          split <;> simp
        rw [heL,heR,sumN_mul,sumN_mul,Nat.add_mul]

theorem doubleAll_wf {d : Nat} (tr : Tree d) (h : WellFormed tr) : WellFormed (doubleAll tr) := by
  cases tr with
  | uniform d v => trivial
  | branch s c l r =>
    refine ⟨?_,h.2⟩
    change 2*c=(total l+total r)*2^(s+1)
    rw [h.1,Nat.pow_succ]
    ac_rfl

theorem doubleAll_value {d : Nat} (tr : Tree d) (a t : Nat) :
    value (doubleAll tr) a t=2*value tr a t := by
  cases tr with
  | uniform d v => rfl
  | branch s c l r =>
    simp only [doubleAll,value,Nat.pow_succ]
    ac_rfl

/-- Range update doubles exactly the weights in [lo,hi). Lazy shifts need
    not be pushed because every update is multiplicative. -/
def doubleRange : (d : Nat) → Tree d → Nat → Nat → Nat → Tree d
  | d, tr, a, lo, hi =>
    if hi≤a ∨ a+2^d≤lo then tr
    else if lo≤a ∧ a+2^d≤hi then doubleAll tr
    else match d,tr with
    | 0, tr => tr
    | e+1, .uniform _ v => mkBranch 0
        (doubleRange e (.uniform e v) a lo hi)
        (doubleRange e (.uniform e v) (a+2^e) lo hi)
    | e+1, .branch s _ l r => mkBranch s
        (doubleRange e l a lo hi)
        (doubleRange e r (a+2^e) lo hi)

theorem mkBranch_wf {d : Nat} (s : Nat) (l r : Tree d)
    (hl : WellFormed l) (hr : WellFormed r) : WellFormed (mkBranch s l r) := ⟨rfl,hl,hr⟩

theorem doubleRange_correct (d : Nat) (tr : Tree d) (a lo hi : Nat) (h : WellFormed tr) :
    WellFormed (doubleRange d tr a lo hi) ∧
    ∀ t, a≤t → t<a+2^d →
      value (doubleRange d tr a lo hi) a t =
        if lo≤t ∧ t<hi then 2*value tr a t else value tr a t := by
  induction d generalizing a with
  | zero =>
    rw [doubleRange.eq_def]
    by_cases hd : hi≤a ∨ a+2^0≤lo
    · simp only [ite_eq_left hd]
      refine ⟨h,?_⟩
      intro t ht1 ht2
      simp [show ¬(lo≤t ∧ t<hi) by omega]
    · by_cases hf : lo≤a ∧ a+2^0≤hi
      · simp only [ite_eq_right hd,ite_eq_left hf]
        refine ⟨doubleAll_wf tr h,?_⟩
        intro t ht1 ht2
        rw [doubleAll_value]
        simp [show lo≤t ∧ t<hi by omega]
      · omega
  | succ d ih =>
    rw [doubleRange.eq_def]
    by_cases hd : hi≤a ∨ a+2^(d+1)≤lo
    · simp only [ite_eq_left hd]
      refine ⟨h,?_⟩
      intro t ht1 ht2
      simp [show ¬(lo≤t ∧ t<hi) by omega]
    · by_cases hf : lo≤a ∧ a+2^(d+1)≤hi
      · simp only [ite_eq_right hd,ite_eq_left hf]
        refine ⟨doubleAll_wf tr h,?_⟩
        intro t ht1 ht2
        rw [doubleAll_value]
        simp [show lo≤t ∧ t<hi by omega]
      · simp only [ite_eq_right hd,ite_eq_right hf]
        cases tr with
        | uniform _ v =>
          have hl := ih (.uniform d v) a trivial
          have hr := ih (.uniform d v) (a+2^d) trivial
          refine ⟨mkBranch_wf 0 _ _ hl.1 hr.1,?_⟩
          intro t ht1 ht2
          by_cases hm : t<a+2^d
          · simp only [mkBranch,value,ite_eq_left hm,Nat.pow_zero,Nat.mul_one]
            exact hl.2 t ht1 hm
          · simp only [mkBranch,value,ite_eq_right hm,Nat.pow_zero,Nat.mul_one]
            exact hr.2 t (by omega) (by rw [Nat.pow_succ] at ht2; omega)
        | branch s c l r =>
          have hl := ih l a h.2.1
          have hr := ih r (a+2^d) h.2.2
          refine ⟨mkBranch_wf s _ _ hl.1 hr.1,?_⟩
          intro t ht1 ht2
          by_cases hm : t<a+2^d
          · simp only [mkBranch,value,ite_eq_left hm]
            rw [hl.2 t ht1 hm]
            split <;> simp [Nat.mul_assoc]
          · simp only [mkBranch,value,ite_eq_right hm]
            rw [hr.2 t (by omega) (by rw [Nat.pow_succ] at ht2; omega)]
            split <;> simp [Nat.mul_assoc]

#print axioms query_correct
#print axioms doubleRange_correct
end F421IntervalTree
