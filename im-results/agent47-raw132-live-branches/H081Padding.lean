import H081Macro

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Finite tape words modulo trailing zero padding (adapted from Agent50's
    BlankPadding.lean, without the unrelated F344 certificate dependency). -/
def WordEq (a b : List Bool) : Prop := ∀ n : Nat, a.getD n false = b.getD n false
def ZEq (a b : Z0) : Prop := a.q=b.q ∧ WordEq a.l b.l ∧ WordEq a.r b.r

theorem word_refl (a : List Bool) : WordEq a a := fun _ => rfl
theorem word_symm {a b : List Bool} (h : WordEq a b) : WordEq b a := fun n => (h n).symm
theorem word_trans {a b c : List Bool} (h : WordEq a b) (g : WordEq b c) : WordEq a c := fun n => (h n).trans (g n)
theorem word_head {a b : List Bool} (h : WordEq a b) : a.headD false=b.headD false := by
  cases a <;> cases b <;> exact h 0
theorem word_tail {a b : List Bool} (h : WordEq a b) : WordEq a.tail b.tail := by
  intro n; have e := h (n+1)
  cases a <;> cases b <;> exact e
theorem word_cons (x : Bool) {a b : List Bool} (h : WordEq a b) : WordEq (x::a) (x::b) := by
  intro n; cases n with
  | zero => rfl
  | succ n => exact h n
theorem word_prefix (L : List Bool) {a b : List Bool} (h : WordEq a b) : WordEq (L++a) (L++b) := by
  induction L with
  | nil => exact h
  | cons c L ih => exact word_cons c ih

theorem word_append_zeros (a : List Bool) (n : Nat) : WordEq a (a++List.replicate n false) := by
  induction a with
  | nil => intro i; simp [List.getD_eq_getElem?_getD]; induction n generalizing i with
    | zero => rfl
    | succ n ih => cases i with
      | zero => rfl
      | succ i => exact ih i
  | cons b a ih => exact word_cons b ih

theorem zeq_refl (a : Z0) : ZEq a a := ⟨rfl,word_refl _,word_refl _⟩
theorem zeq_symm {a b : Z0} (h : ZEq a b) : ZEq b a := ⟨h.1.symm,word_symm h.2.1,word_symm h.2.2⟩
theorem zeq_trans {a b c : Z0} (h : ZEq a b) (g : ZEq b c) : ZEq a c := ⟨h.1.trans g.1,word_trans h.2.1 g.2.1,word_trans h.2.2 g.2.2⟩

theorem move0_eq (mv : Move) {a b : Z0} (h : ZEq a b) : ZEq (move0 mv a) (move0 mv b) := by
  obtain ⟨_,hl,hr⟩ := h
  cases hd : mv.right
  · simp only [move0,hd,Bool.false_eq_true,ite_false]
    exact ⟨rfl,word_tail hl,word_cons mv.write hr⟩
  · simp only [move0,hd,ite_true]
    rw [word_head hr]
    exact ⟨rfl,word_cons _ (word_cons _ (word_tail hl)),word_tail hr⟩

theorem step0_eq (p : PartialMachine) {a b a' : Z0} (h : ZEq a b)
    (hs : step0 p a = some a') : ∃ b', step0 p b=some b' ∧ ZEq a' b' := by
  have hv : p (a.q,a.l.headD false)=p (b.q,b.l.headD false) := by rw [h.1,word_head h.2.1]
  unfold step0 at hs ⊢
  rw [← hv]
  cases hmv : (p (a.q,a.l.headD false)).bind id with
  | none => rw [hmv] at hs; contradiction
  | some mv =>
    simp only [hmv,Option.map_some,Option.some.injEq] at hs
    subst a'
    exact ⟨move0 mv b,rfl,move0_eq mv h⟩

theorem run0_eq (p : PartialMachine) (n : Nat) {a b a' : Z0} (h : ZEq a b)
    (hs : run0 p n a=some a') : ∃ b', run0 p n b=some b' ∧ ZEq a' b' := by
  induction n generalizing a b with
  | zero => have e : a=a' := Option.some.inj hs; subst a'; exact ⟨b,rfl,h⟩
  | succ n ih =>
    cases ha : step0 p a with
    | none => simp [run0,ha] at hs
    | some t =>
      have ht : run0 p n t=some a' := by simpa [run0,ha] using hs
      obtain ⟨u,hu,he⟩ := step0_eq p h ha
      obtain ⟨v,hv,hv'⟩ := ih he ht
      exact ⟨v,by simpa [run0,hu] using hv,hv'⟩

/-- Exact timed execution modulo finite trailing-zero padding. -/
def LiveAt (n : Nat) (a b : Z0) : Prop := ∃ z, run0 p n a = some z ∧ ZEq z b

theorem live_exact {n a b} (h : run0 p n a=some b) : LiveAt n a b := ⟨b,h,zeq_refl _⟩
theorem live_adjust {n a b a' b'} (ha : ZEq a a') (hb : ZEq b b') (h : LiveAt n a b) : LiveAt n a' b' := by
  obtain ⟨t,ht,he⟩ := h
  obtain ⟨u,hu,hu'⟩ := run0_eq p n ha ht
  exact ⟨u,hu,zeq_trans (zeq_symm hu') (zeq_trans he hb)⟩
theorem live_join {n m a b c} (h : LiveAt n a b) (g : LiveAt m b c) : LiveAt (n+m) a c := by
  obtain ⟨t,ht,he⟩ := h
  obtain ⟨u,hu,hu'⟩ := g
  obtain ⟨v,hv,hv'⟩ := run0_eq p m (zeq_symm he) hu
  exact ⟨v,join0 ht hv,zeq_trans (zeq_symm hv') hu'⟩

/-- A digit records a run of ones terminated by one zero. -/
def digits : List Nat → List Bool
  | [] => []
  | a::L => List.replicate a true ++ false :: digits L

def sect (L : List Nat) (g : Nat) (R : List Nat) : Z0 :=
  B (digits L) (List.replicate g false ++ digits R)

theorem digits_append (L R : List Nat) : digits (L++R) = digits L ++ digits R := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append,digits,ih,List.append_assoc]

theorem digits_ones_inc (k a : Nat) (L : List Nat) :
    digits (List.replicate k 1 ++ (a+1)::L) = true :: (pairs k ++ digits (a::L)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, digits, ih]
    rfl

theorem sect_gap2 (a n : Nat) (L R : List Nat) :
    LiveAt (5*n) (sect (a::L) 2 (n::R)) (sect ((a+n)::L) 3 R) := by
  apply live_exact
  have h := gap2_run n (digits (a::L)) (false :: digits R)
  change run0 p (5*n) (B (digits (a::L)) (false :: false :: (List.replicate n true ++ false :: digits R))) =
    some (B (List.replicate (a+n) true ++ false :: digits L) (false :: false :: false :: digits R))
  rw [Nat.add_comm a n, ← List.replicate_append_replicate, List.append_assoc]
  exact h

theorem sect_gap1_even (k a : Nat) (L R : List Nat) :
    LiveAt (6*k+5) (sect (a::L) 1 ((2*k+2)::R))
      (sect (0::0::(List.replicate k 1 ++ (a+1)::L)) 1 R) := by
  apply live_exact
  have h := gap1_even_run k (digits (a::L)) (digits R)
  change run0 p (6*k+5) (B (digits (a::L)) (false :: (List.replicate (2*k+2) true ++ false :: digits R))) =
    some (B (false :: false :: digits (List.replicate k 1 ++ (a+1)::L)) (false :: digits R))
  rw [digits_ones_inc]
  exact h

theorem sect_gap1_odd_inner (k m a : Nat) (L R : List Nat) :
    LiveAt (6*k+6+5*m) (sect (a::L) 1 ((2*k+1)::(m+1)::R))
      (sect (m::(List.replicate k 1 ++ (a+1)::L)) 3 R) := by
  apply live_exact
  have h := gap1_odd_inner_run k m (digits (a::L)) (false :: digits R)
  change run0 p (6*k+6+5*m)
      (B (digits (a::L)) (false :: (List.replicate (2*k+1) true ++ (false :: (List.replicate (m+1) true ++ false :: digits R))))) =
    some (B (List.replicate m true ++ false :: digits (List.replicate k 1 ++ (a+1)::L)) (false :: false :: false :: digits R))
  rw [digits_ones_inc]
  exact h

theorem sect_gap1_odd_end (k a : Nat) (L : List Nat) :
    LiveAt (6*k+4) (sect (a::L) 1 [2*k+1])
      (sect (1::0::(List.replicate k 1 ++ (a+1)::L)) 0 []) := by
  have h := live_exact (gap1_odd_end_run k (digits (a::L)) [])
  apply live_adjust _ _ h
  · refine ⟨rfl, word_refl _, ?_⟩
    apply word_symm
    have hpad := word_append_zeros (false :: (List.replicate (2*k+1) true ++ [false])) 1
    change WordEq (false :: (List.replicate (2*k+1) true ++ [false]))
      (false :: (List.replicate (2*k+1) true ++ [false,false]))
    simpa only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,List.append_assoc] using hpad
  · refine ⟨rfl, ?_, word_refl _⟩
    change WordEq (false :: true :: false :: false :: true :: (pairs k ++ digits (a::L)))
      (false :: true :: false :: false :: digits (List.replicate k 1 ++ (a+1)::L))
    rw [digits_ones_inc]
    exact word_refl _

theorem sect_reset_pos (a b n : Nat) (L R : List Nat) :
    LiveAt (8+a+b) (sect (a::b::L) 3 (n::R)) (sect L (b+1) (a::(n+3)::R)) := by
  apply live_exact
  have h := reset a b (digits L) (digits (n::R))
  change run0 p (8+a+b) (B (List.replicate a true ++ false :: (List.replicate b true ++ false :: digits L))
      (false :: false :: false :: digits (n::R))) =
    some (B (digits L) (List.replicate (b+1) false ++ (List.replicate a true ++ false :: (List.replicate (n+3) true ++ false :: digits R))))
  simpa only [digits,List.replicate_succ,List.cons_append,List.append_assoc,List.nil_append] using h

theorem sect_reset_zero (b n : Nat) (L R : List Nat) :
    LiveAt (8+b) (sect (0::b::L) 3 (n::R)) (sect L (b+2) ((n+3)::R)) := by
  have h := sect_reset_pos 0 b n L R
  apply live_adjust (zeq_refl _) _ h
  refine ⟨rfl,word_refl _,?_⟩
  change WordEq (List.replicate (b+1) false ++ false :: digits ((n+3)::R))
    (List.replicate (b+2) false ++ digits ((n+3)::R))
  rw [List.replicate_succ' (n:=b+1),List.append_assoc]
  exact word_refl _

theorem sect_reset_blank (a b : Nat) (L : List Nat) :
    LiveAt (8+a+b) (sect (a::b::L) 3 []) (sect L (b+1) [a,3]) := by
  have h := sect_reset_pos a b 0 L []
  apply live_adjust _ (zeq_refl _) h
  exact ⟨rfl,word_refl _,word_symm (word_append_zeros (List.replicate 3 false) 1)⟩

theorem sect_pad_left (L R : List Nat) (g n : Nat) :
    ZEq (sect L g R) (sect (L++List.replicate n 0) g R) := by
  refine ⟨rfl, ?_, word_refl _⟩
  have h : digits (List.replicate n 0) = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,digits,ih]; rfl
  change WordEq (false :: digits L) (false :: digits (L++List.replicate n 0))
  rw [digits_append,h]
  exact word_cons false (word_append_zeros _ _)

theorem sect_blank_gap (L : List Nat) (g : Nat) : ZEq (sect L 0 []) (sect L g []) := by
  refine ⟨rfl,word_refl _,?_⟩
  change WordEq [] (List.replicate g false ++ [])
  simpa only [List.nil_append,List.append_nil] using word_append_zeros [] g

theorem sect_entry : LiveAt 1 ⟨0, [], []⟩ (sect [1] 0 []) := by
  apply live_adjust (zeq_refl _) _ (live_exact entry)
  exact ⟨rfl,word_cons false (word_append_zeros [true] 1),word_refl _⟩

theorem sect_reset_blank_zero (b : Nat) (L : List Nat) :
    LiveAt (8+b) (sect (0::b::L) 3 []) (sect L (b+2) [3]) := by
  have h := sect_reset_blank 0 b L
  apply live_adjust (zeq_refl _) _ h
  refine ⟨rfl,word_refl _,?_⟩
  change WordEq (List.replicate (b+1) false ++ false :: digits [3])
    (List.replicate (b+2) false ++ digits [3])
  rw [List.replicate_succ' (n:=b+1),List.append_assoc]
  exact word_refl _

theorem left_front (L R : List Nat) (g : Nat) :
    ZEq (sect L g R) (sect (L.headD 0 :: L.tail) g R) := by
  cases L with
  | nil => exact sect_pad_left [] R g 1
  | cons a L => exact zeq_refl _

theorem left_front2 (L R : List Nat) (g : Nat) :
    ZEq (sect L g R) (sect (L.headD 0 :: L.tail.headD 0 :: L.tail.tail) g R) := by
  cases L with
  | nil => exact sect_pad_left [] R g 2
  | cons a L =>
    cases L with
    | nil => exact sect_pad_left [a] R g 1
    | cons b L => exact zeq_refl _

end BB6Coverage.Agent47H081
