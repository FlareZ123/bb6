import Std

namespace G16Period

/-- s is the sum of intervening passive bumps and incoming active carry. -/
def active (s a : Nat) : Nat := (a+s)/2 + if (a+s)%2=0 then 2 else 5

def word : List Nat → Nat → Nat
  | [], a => a
  | s::ss, a => word ss (active s a)

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0,a => a
  | n+1,a => f (iterate f n a)

/-- The branch correction differs by five after doubling. -/
theorem active_residue (s a : Nat) : active s a % 5 = (3*(a+s+4))%5 := by
  unfold active
  split <;> omega

/-- In one residue class, the map preserves order and halves the gap rounded up. -/
theorem active_gap (s a d : Nat) : ∃ e, active s (a+5*d) = active s a+5*e ∧ 2*e ≤ d+1 := by
  unfold active
  split <;> split
  · refine ⟨d/2, ?_, ?_⟩ <;> omega
  · refine ⟨d/2, ?_, ?_⟩ <;> omega
  · refine ⟨(d+1)/2, ?_, ?_⟩ <;> omega
  · refine ⟨d/2, ?_, ?_⟩ <;> omega

/-- Among three adjacent points in a residue class, at least one pair merges. -/
theorem active_triple (s a : Nat) :
    active s a = active s (a+5) ∨ active s (a+5) = active s (a+10) := by
  unfold active
  split <;> split <;> split <;> omega

theorem word_gap (ss : List Nat) (a d : Nat) :
    ∃ e, word ss (a+5*d) = word ss a+5*e ∧ e ≤ d := by
  induction ss generalizing a d with
  | nil => exact ⟨d,rfl,Nat.le_refl _⟩
  | cons s ss ih =>
    obtain ⟨e,he,hb⟩ := active_gap s a d
    obtain ⟨f,hf,hf'⟩ := ih (active s a) e
    exact ⟨f,by simp only [word,he,hf],by omega⟩

theorem nonempty_word_gap (s : Nat) (ss : List Nat) (a d : Nat) :
    ∃ e, word (s::ss) (a+5*d) = word (s::ss) a+5*e ∧ 2*e ≤ d+1 := by
  obtain ⟨e,he,hb⟩ := active_gap s a d
  obtain ⟨f,hf,hf'⟩ := word_gap ss (active s a) e
  exact ⟨f,by simp only [word,he,hf],by omega⟩

theorem nonempty_word_triple (s : Nat) (ss : List Nat) (a : Nat) :
    word (s::ss) a = word (s::ss) (a+5) ∨
    word (s::ss) (a+5) = word (s::ss) (a+10) := by
  have h := active_triple s a
  rcases h with h|h
  · exact Or.inl (congrArg (word ss) h)
  · exact Or.inr (congrArg (word ss) h)

#print axioms active_residue
#print axioms active_gap
#print axioms nonempty_word_gap
#print axioms nonempty_word_triple
end G16Period

namespace G16Period

def res (a : Nat) : Fin 5 := ⟨a%5, Nat.mod_lt _ (by decide)⟩
def aff (c : Fin 4) (b x : Fin 5) : Fin 5 := res ((c.val+1)*x.val+b.val)

def fiter (f : Fin 5 → Fin 5) : Nat → Fin 5 → Fin 5
  | 0,x => x
  | n+1,x => f (fiter f n x)

/-- The twenty affine permutations of F5 are closed under composition. -/
theorem aff_comp : ∀ (c d : Fin 4) (b e : Fin 5),
    ∃ (p : Fin 4) (q : Fin 5), ∀ x : Fin 5,
      aff c b (aff d e x) = aff p q x := by decide +kernel

theorem active_aff (s a : Nat) :
    res (active s a) = aff 2 (res (3*(s+4))) (res a) := by
  apply Fin.ext
  simp only [res,aff]
  rw [active_residue]
  omega

theorem word_aff (ss : List Nat) : ∃ (c : Fin 4) (b : Fin 5),
    ∀ a, res (word ss a) = aff c b (res a) := by
  induction ss with
  | nil => exact ⟨0,0,fun a => by apply Fin.ext; simp [word,aff,res]⟩
  | cons s ss ih =>
    obtain ⟨c,b,h⟩ := ih
    obtain ⟨p,q,hp⟩ := aff_comp c 2 b (res (3*(s+4)))
    exact ⟨p,q,fun a => by rw [word,h,active_aff,hp]⟩

/-- The order of an affine permutation of F5 is 1, 2, 4, or 5.
    A multiplier 1 gives a translation; 4 gives a reflection. -/
def phaseOrder (c : Fin 4) (b : Fin 5) : Nat :=
  if c=0 then (if b=0 then 1 else 5) else if c=3 then 2 else 4

theorem aff_order : ∀ (c : Fin 4) (b x : Fin 5),
    fiter (aff c b) (phaseOrder c b) x = x := by decide +kernel

theorem phase_order_set (c : Fin 4) (b : Fin 5) :
    phaseOrder c b = 1 ∨ phaseOrder c b = 2 ∨ phaseOrder c b = 4 ∨ phaseOrder c b = 5 := by
  unfold phaseOrder; split <;> split <;> simp_all

theorem iterate_res (ss : List Nat) (c : Fin 4) (b : Fin 5)
    (h : ∀ a, res (word ss a) = aff c b (res a)) (n a : Nat) :
    res (iterate (word ss) n a) = fiter (aff c b) n (res a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,h,ih,fiter]

theorem word_period_residue (ss : List Nat) : ∃ m,
    (m=1 ∨ m=2 ∨ m=4 ∨ m=5) ∧ ∀ a,
    res (iterate (word ss) m a) = res a := by
  obtain ⟨c,b,h⟩ := word_aff ss
  exact ⟨phaseOrder c b,phase_order_set c b,fun a =>
    (iterate_res ss c b h _ a).trans (aff_order c b (res a))⟩

#print axioms aff_comp
#print axioms word_aff
#print axioms word_period_residue
end G16Period

namespace G16Period

theorem iterate_shift (f : Nat → Nat) (n a : Nat) :
    iterate f n (f a) = iterate f (n+1) a := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- If successive inputs are at distance at most 5*2^k within one residue
    class, a nonempty word's repeated iterates stabilize within k+2 rounds.
    No global boundedness or pigeonhole assumption is needed. -/
theorem settle_up (s : Nat) (ss : List Nat) (k a d : Nat)
    (hd : d ≤ 2^k) (h : word (s::ss) a = a+5*d) :
    ∃ n, n≤k+2 ∧ word (s::ss) (iterate (word (s::ss)) n a) =
      iterate (word (s::ss)) n a := by
  induction k generalizing a d with
  | zero =>
    have hd' : d=0 ∨ d=1 := by simp at hd; omega
    rcases hd' with rfl|rfl
    · exact ⟨0,by omega,by simpa [iterate] using h⟩
    · have ha : word (s::ss) a = a+5 := by omega
      obtain ⟨e,he,hb⟩ := nonempty_word_gap s ss a 1
      simp only [Nat.mul_one] at he
      have he' : e=0 ∨ e=1 := by omega
      rcases he' with rfl|rfl
      · refine ⟨1,by omega,?_⟩
        simp only [iterate,ha]; omega
      · have hh : word (s::ss) (a+5) = a+10 := by omega
        have ht := nonempty_word_triple s ss a
        have hc : word (s::ss) (a+10) = a+10 := by omega
        exact ⟨2,by omega,by simp [iterate,ha,hh,hc]⟩
  | succ k ih =>
    obtain ⟨e,he,hb⟩ := nonempty_word_gap s ss a d
    have hepow : e≤2^k := by rw [Nat.pow_succ] at hd; omega
    have hnext : word (s::ss) (word (s::ss) a) = word (s::ss) a+5*e := by
      calc
        word (s::ss) (word (s::ss) a) = word (s::ss) (a+5*d) := congrArg (word (s::ss)) h
        _ = _ := he
    obtain ⟨n,hn,hfix⟩ := ih (word (s::ss) a) e hepow hnext
    exact ⟨n+1,by omega,by simpa only [iterate_shift] using hfix⟩

theorem settle_down (s : Nat) (ss : List Nat) (k a d : Nat)
    (hd : d ≤ 2^k) (h : a = word (s::ss) a+5*d) :
    ∃ n, n≤k+2 ∧ word (s::ss) (iterate (word (s::ss)) n a) =
      iterate (word (s::ss)) n a := by
  induction k generalizing a d with
  | zero =>
    have hd' : d=0 ∨ d=1 := by simp at hd; omega
    rcases hd' with rfl|rfl
    · exact ⟨0,by omega,by simp only [iterate]; omega⟩
    · let b := word (s::ss) a
      have ha : a=b+5 := by omega
      obtain ⟨e,he,hb⟩ := nonempty_word_gap s ss b 1
      have he' : e=0 ∨ e=1 := by omega
      have hba : b = word (s::ss) b+5*e := by
        calc
          b = word (s::ss) a := rfl
          _ = word (s::ss) (b+5*1) := by rw [ha]
          _ = _ := he
      rcases he' with rfl|rfl
      · exact ⟨1,by omega,by simp only [iterate]; change word (s::ss) b = b; omega⟩
      · let c := word (s::ss) b
        have hbc : b=c+5 := by omega
        have hac : a=c+10 := by omega
        have ht := nonempty_word_triple s ss c
        have hc : word (s::ss) c = c := by
          rw [←hbc,←hac] at ht
          change word (s::ss) c = c ∨ c=b at ht
          omega
        exact ⟨2,by omega,by simp only [iterate]; exact hc⟩
  | succ k ih =>
    let b := word (s::ss) a
    obtain ⟨e,he,hb⟩ := nonempty_word_gap s ss b d
    have hepow : e≤2^k := by rw [Nat.pow_succ] at hd; omega
    have hnext : b = word (s::ss) b+5*e := by
      calc
        b = word (s::ss) a := rfl
        _ = word (s::ss) (b+5*d) := by rw [←h]
        _ = _ := he
    obtain ⟨n,hn,hfix⟩ := ih b e hepow hnext
    exact ⟨n+1,by omega,by simpa only [b,iterate_shift] using hfix⟩

#print axioms settle_up
#print axioms settle_down
end G16Period

namespace G16Period

theorem word_append (xs ys : List Nat) (a : Nat) :
    word (xs++ys) a = word ys (word xs a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons s ss ih => exact ih (active s a)

def repeatWord (ss : List Nat) : Nat → List Nat
  | 0 => []
  | m+1 => ss ++ repeatWord ss m

theorem repeat_eval (ss : List Nat) (m a : Nat) :
    word (repeatWord ss m) a = iterate (word ss) m a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [repeatWord,word_append,ih,iterate_shift]

theorem iterate_add (f : Nat → Nat) (m n a : Nat) :
    iterate f (m+n) a = iterate f n (iterate f m a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem iterate_mul (f : Nat → Nat) (m n a : Nat) :
    iterate (iterate f m) n a = iterate f (m*n) a := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate,ih,Nat.mul_succ,iterate_add]

/-- Periodic input with a nonempty active word has an eventual output period
    dividing 1, 2, 4 or 5 copies of the input period. The startup cost is at
    most k+2 of those blocks when the first block's displacement is at most
    5*2^k. The chosen multiplier is independent of the initial state. -/
theorem eventual_period (ss : List Nat) (hn : ss ≠ []) : ∃ m,
    (m=1 ∨ m=2 ∨ m=4 ∨ m=5) ∧
    ∀ a k : Nat,
      iterate (word ss) m a ≤ a+5*2^k → a ≤ iterate (word ss) m a+5*2^k →
      ∃ n, n≤k+2 ∧
        iterate (word ss) (m*(n+1)) a = iterate (word ss) (m*n) a := by
  obtain ⟨m,hm,hres⟩ := word_period_residue ss
  refine ⟨m,hm,?_⟩
  have hmpos : 0<m := by rcases hm with h|h|h|h <;> omega
  have hne : repeatWord ss m ≠ [] := by
    cases m with
    | zero => omega
    | succ m => simp [repeatWord,hn]
  cases he : repeatWord ss m with
  | nil => exact False.elim (hne he)
  | cons s tail =>
    have hF : word (s::tail) = iterate (word ss) m := by
      funext a; rw [←he,repeat_eval]
    intro a k hu hd
    have hr : word (s::tail) a % 5 = a%5 := by
      have h := congrArg Fin.val (hres a)
      change iterate (word ss) m a % 5 = a%5 at h
      simpa only [hF] using h
    rw [←hF] at hu hd
    have hh : ∃ n, n≤k+2 ∧ word (s::tail) (iterate (word (s::tail)) n a) =
        iterate (word (s::tail)) n a := by
      by_cases hl : a ≤ word (s::tail) a
      · let d := word (s::tail) a / 5 - a/5
        have h : word (s::tail) a = a+5*d := by dsimp [d]; omega
        exact settle_up s tail k a d (by omega) h
      · let d := a/5 - word (s::tail) a / 5
        have h : a = word (s::tail) a+5*d := by dsimp [d]; omega
        exact settle_down s tail k a d (by omega) h
    obtain ⟨n,hnb,hfix⟩ := hh
    rw [hF] at hfix
    have hfix' : iterate (iterate (word ss) m) (n+1) a = iterate (iterate (word ss) m) n a := hfix
    rw [iterate_mul,iterate_mul] at hfix'
    exact ⟨n,hnb,hfix'⟩

#print axioms eventual_period
end G16Period
