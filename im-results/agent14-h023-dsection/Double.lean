import H023
namespace H023
set_option maxHeartbeats 1000000

def alt (j : Nat) : Stream := pair true false j (cons true zero)
def unary (p m : Nat) : Stream := pair true false p (rep true m zero)
def counter (j p m : Nat) : Cfg := D (alt j) false (unary p m)

-- A three-one consumption, valid for arbitrary left and right tails.
theorem triple (p : Nat) (l v : Stream) :
  run (6*p+6) (D l false (pair true false p (cons true (cons true (cons true v))))) =
  some (D l true (pair true false (p+1) (cons true v))) := by
  have h1 := sweepRight p l (cons true (cons true (cons true v)))
  have h2 := d01 (pair false true p l) (cons true v) true
  have h3 := sweepLeft (p+1) l v
  have h := join h1 (join h2 h3)
  rw [pair_slide] at h
  rw [show 2*p+(2+4*(p+1))=6*p+6 by omega] at h
  exact h

-- The counter's ordinary round consumes four cells from the left.
theorem counter_step (j p m : Nat) :
    run (6*p+18) (counter (j+2) p (m+3)) =
    some (counter j (p+3) (m+1)) := by
  have h1 := triple p (alt (j+2)) (rep true m zero)
  let x := unary (p+1) (m+1)
  have hx : x = cons true (tl x) := by simp [x,unary,pair_succ]
  have h1' : run (6*p+6) (counter (j+2) p (m+3)) = some (D (alt (j+2)) true x) := by
    simpa [counter,unary,x,show m+3=m+1+1+1 by omega] using h1
  have h2 := d11 (alt (j+1)) (tl x) true false
  rw [←hx] at h2
  have h2' : run 4 (D (alt (j+2)) true x) = some (D (alt (j+1)) false (cons false (cons false x))) := by
    simpa [alt] using h2
  have h3 := d00 (alt (j+1)) (cons false x)
  have h4 := e1 (cons false (alt j)) (cons true (cons false x)) true
  have h5 := d11 (alt j) (tl (cons true (cons false x))) false false
  have h := join h1' (join h2' (join h3 (join h4 h5)))
  rw [show 6*p+6+(4+(3+(1+4)))=6*p+18 by omega] at h
  simpa [counter,alt,unary,x,show p+3=p+1+1+1 by omega] using h

-- Boundary cases stop safely at a blank-left root.
theorem counter_low0 (p m : Nat) :
    run (6*p+10) (counter 0 p (m+3)) =
    some (root (cons false (cons false (unary (p+1) (m+1))))) := by
  have h1 := triple p (alt 0) (rep true m zero)
  let x := unary (p+1) (m+1)
  have hx : x = cons true (tl x) := by simp [x,unary,pair_succ]
  have h1' : run (6*p+6) (counter 0 p (m+3)) = some (D (alt 0) true x) := by
    simpa [counter,unary,x,show m+3=m+1+1+1 by omega] using h1
  have h2 := d11 zero (tl x) true false
  rw [←hx] at h2
  have h2' : run 4 (D (alt 0) true x) = some (root (cons false (cons false x))) := by
    simpa [alt,root] using h2
  have h := join h1' h2'
  simpa [x,show 6*p+6+4=6*p+10 by omega] using h

theorem counter_low1 (p m : Nat) :
    run (6*p+18) (counter 1 p (m+3)) =
    some (root (unary (p+3) (m+1))) := by
  have h1 := triple p (alt 1) (rep true m zero)
  let x := unary (p+1) (m+1)
  have hx : x = cons true (tl x) := by simp [x,unary,pair_succ]
  have h1' : run (6*p+6) (counter 1 p (m+3)) = some (D (alt 1) true x) := by
    simpa [counter,unary,x,show m+3=m+1+1+1 by omega] using h1
  have h2 := d11 (alt 0) (tl x) true false
  rw [←hx] at h2
  have h2' : run 4 (D (alt 1) true x) = some (D (alt 0) false (cons false (cons false x))) := by
    simpa [alt] using h2
  have h3 := d00 (alt 0) (cons false x)
  have h4 := e1 zero (cons true (cons false x)) true
  have h5 : run 4 (D (cons false zero) true (cons true (cons false x))) = some (D zero false (cons true (cons false (cons true (cons false x))))) := by simpa only [zero_cons,Bool.not_false] using d11 zero (cons false x) false false
  have h := join h1' (join h2' (join h3 (join h4 h5)))
  rw [show 6*p+6+(4+(3+(1+4)))=6*p+18 by omega] at h
  simpa [root,alt,unary,x,show p+3=p+1+1+1 by omega] using h

-- The one remaining right one drives an E sweep. The result is a unary reset.
theorem single_tail (p : Nat) (l : Stream) :
  run (4*p+7) (D l false (unary p 1)) = some (E l (rep true (2*p+4) zero)) := by
  have h1 := sweepRight p l (cons true zero)
  have h2 : run 2 (D (pair false true p l) false (cons true zero)) =
      some (D (pair false true (p+1) l) false zero) := by
    simpa only [pair_succ,zero_cons] using d01 (pair false true p l) zero false
  have h3 : run 3 (D (pair false true (p+1) l) false zero) =
      some (E (pair false true (p+1) l) (cons true (cons true zero))) := by
    simpa only [zero_cons] using d00 (pair false true (p+1) l) zero
  have h4 := sweepE (p+1) l (cons true (cons true zero))
  have h := join h1 (join h2 (join h3 h4))
  rw [show 2*p+(2+(3+2*(p+1)))=4*p+7 by omega,pair_ones] at h
  have he : rep true (2*(p+1)) (cons true (cons true zero)) = rep true (2*p+4) zero := by
    simpa only [rep_succ,rep_zero,show 2*(p+1)+2=2*p+4 by omega] using rep_append true (2*(p+1)) 2 zero
  rw [he] at h
  exact h

theorem counter_reset (j p : Nat) :
    run (4*p+12) (counter (j+1) p 1) = some (counter j 1 (2*p+3)) := by
  have h1 := single_tail p (alt (j+1))
  have h2 := e1 (cons false (alt j)) (rep true (2*p+3) zero) true
  have h3 := d11 (alt j) (rep true (2*p+2) zero) false false
  have h1' : run (4*p+7) (counter (j+1) p 1) =
    some (E (cons true (cons false (alt j))) (cons true (rep true (2*p+3) zero))) := by
    simpa only [counter,alt,pair_succ,show 2*p+4=2*p+3+1 by omega,rep_succ] using h1
  have h := join h1' (join h2 h3)
  simpa only [counter,unary,pair_succ,pair_zero,Bool.not_false,show 2*p+3=2*p+2+1 by omega,rep_succ,show 4*p+7+(1+4)=4*p+12 by omega] using h

theorem counter_reset0 (p : Nat) :
    run (4*p+12) (counter 0 p 1) = some (root (unary 1 (2*p+3))) := by
  have h1 := single_tail p (alt 0)
  have h2 := e1 zero (rep true (2*p+3) zero) true
  have h3 := d11 zero (rep true (2*p+2) zero) false false
  have h1' : run (4*p+7) (counter 0 p 1) =
    some (E (cons true zero) (cons true (rep true (2*p+3) zero))) := by
    simpa only [counter,alt,pair_zero,show 2*p+4=2*p+3+1 by omega,rep_succ] using h1
  have h := join h1' (join h2 (by simpa only [zero_cons,show 2*p+3=2*p+2+1 by omega,rep_succ] using h3))
  simpa only [root,unary,pair_succ,pair_zero,Bool.not_false,show 2*p+3=2*p+2+1 by omega,rep_succ,show 4*p+7+(1+4)=4*p+12 by omega] using h


/-- The good root family after terminal-double processing. The extra-zero
    form always has an odd terminal unary run. -/
def Good (w : Stream) : Prop :=
  (∃ p m : Nat, 0 < m ∧ w = unary p m) ∨
  (∃ p m : Nat, m % 2 = 1 ∧ w = cons false (cons false (unary p m)))

theorem counter_return (j p m : Nat) (hm : m % 2 = 1) :
    ∃ n w, 0 < n ∧ Good w ∧ run n (counter j p m) = some (root w) := by
  induction j using Nat.strongRecOn generalizing p m with
  | ind j ih =>
    by_cases h : m = 1
    · subst m
      cases j with
      | zero =>
        exact ⟨4*p+12,unary 1 (2*p+3),by omega,Or.inl ⟨1,2*p+3,by omega,rfl⟩,counter_reset0 p⟩
      | succ j =>
        obtain ⟨n,w,hn,hw,hr⟩ := ih j (by omega) 1 (2*p+3) (by omega)
        exact ⟨4*p+12+n,w,by omega,hw,join (counter_reset j p) hr⟩
    · have h3 : 3 ≤ m := by omega
      let a := m-3
      have he : m = a+3 := by omega
      rw [he]
      cases j with
      | zero =>
        exact ⟨6*p+10,cons false (cons false (unary (p+1) (a+1))),by omega,Or.inr ⟨p+1,a+1,by omega,rfl⟩,counter_low0 p a⟩
      | succ j =>
        cases j with
        | zero =>
          exact ⟨6*p+18,unary (p+3) (a+1),by omega,Or.inl ⟨p+3,a+1,by omega,rfl⟩,counter_low1 p a⟩
        | succ j =>
          obtain ⟨n,w,hn,hw,hr⟩ := ih j (by omega) (p+3) (a+1) (by omega)
          exact ⟨6*p+18+n,w,by omega,hw,join (counter_step j p a) hr⟩

-- Common terminal-double entry, also used after a right-stack transfer.
theorem double_entry (k : Nat) :
    run 23 (D (pair false true (k+1) zero) true zero) =
      some (D (tl (tl (alt k))) false (unary 1 5)) := by
  have h1 : run 3 (D (pair false true (k+1) zero) true zero) =
      some (D (cons false (pair false true (k+1) zero)) true (cons true zero)) := by
    simpa only [zero_cons,Bool.not_false] using d10 (pair false true (k+1) zero) zero false
  have h2 := d11 (cons true (pair false true k zero)) zero false false
  have h2' : run 4 (D (cons false (pair false true (k+1) zero)) true (cons true zero)) =
      some (D (alt k) false (unary 1 1)) := by
    simpa only [pair_succ,pair_slide,alt,unary,pair_zero,rep_succ,rep_zero,Bool.not_false] using h2
  have h3 := single_tail 1 (alt k)
  have h := join h1 (join h2' h3)
  have h4 := e1 (tl (alt k)) (rep true 5 zero) true
  have ha : alt k = cons true (tl (alt k)) := by cases k <;> rfl
  have h4' : run 1 (E (alt k) (rep true 6 zero)) =
      some (D (cons false (tl (alt k))) true (rep true 5 zero)) := by
    rw [ha]; exact h4
  have hb : tl (alt k) = cons false (tl (tl (alt k))) := by cases k <;> simp [alt]
  have h5 := d11 (tl (tl (alt k))) (rep true 4 zero) false false
  have h5' : run 4 (D (cons false (tl (alt k))) true (rep true 5 zero)) =
      some (D (tl (tl (alt k))) false (unary 1 5)) := by
    simpa only [←hb,unary,pair_succ,pair_zero,Bool.not_false,show 5=4+1 by decide,rep_succ] using h5
  exact join h (join h4' h5')


theorem double_from_left (k : Nat) :
    ∃ n w, 0 < n ∧ Good w ∧ run n (D (pair false true (k+1) zero) true zero) = some (root w) := by
  cases k with
  | zero =>
    refine ⟨23,unary 1 5,by decide,Or.inl ⟨1,5,by decide,rfl⟩,?_⟩
    simpa [alt,root] using double_entry 0
  | succ k =>
    obtain ⟨n,w,hn,hw,hr⟩ := counter_return k 1 5 (by decide)
    exact ⟨23+n,w,by omega,hw,join (double_entry (k+1)) hr⟩

theorem terminal_double (k : Nat) :
    ∃ n w, 0 < n ∧ Good w ∧ run n (root (unary k 2)) = some (root w) := by
  have h1 := sweepRight k zero (rep true 2 zero)
  have h2 := d01 (pair false true k zero) zero true
  have h := join h1 h2
  obtain ⟨n,w,hn,hw,hr⟩ := double_from_left k
  exact ⟨2*k+2+n,w,by omega,hw,join h hr⟩

theorem unary_progress (k m : Nat) (hm : 0 < m) :
    ∃ n w, 0 < n ∧ Good w ∧ run n (root (unary k m)) = some (root w) := by
  cases m with
  | zero => omega
  | succ m => cases m with
    | zero => exact ⟨4*k+11,unary 1 (2*k+6),by omega,Or.inl ⟨1,2*k+6,by omega,rfl⟩,root_expand k⟩
    | succ m => cases m with
      | zero => exact terminal_double k
      | succ m =>
        exact ⟨6*k+10,unary (k+2) (m+1),by omega,Or.inl ⟨k+2,m+1,by omega,rfl⟩,root_consume k (rep true m zero)⟩

#print axioms terminal_double
#print axioms unary_progress

-- Transfer two alternating pairs from the right into two pairs on the left.
-- The first bit after the transferred pair is arbitrary.
theorem transfer_two (k : Nat) (v : Stream) :
  run 14 (D (pair false true k zero) true
      (cons false (cons true (cons false (cons true v))))) =
  some (D (pair false true (k+2) zero) true v) := by
  let l := pair false true k zero
  have h1 := d10 l (cons false (cons true v)) true
  have h2 := d10 (cons false l) (cons true v) false
  have h3 := d11 l (cons true v) false false
  have h4 := d01 l (cons true (cons true v)) false
  have h5 := d01 (cons false (cons true l)) v true
  exact join h1 (join h2 (join h3 (join h4 h5)))

-- A pair of alternating pairs moves into the left stack, indefinitely.
theorem transfer_many (i k : Nat) (v : Stream) :
  run (14*i) (D (pair false true k zero) true (cons false (pair true false (2*i) v))) =
  some (D (pair false true (k+2*i) zero) true (cons false v)) := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1)=2*i+1+1 by omega, pair_succ,pair_succ]
    have h := join (transfer_two k (cons false (pair true false (2*i) v))) (ih (k+2))
    rw [show 14+14*i=14*(i+1) by omega,show k+2+2*i=k+(2*i+1+1) by omega] at h
    exact h

-- Odd internal alternating length: last transfer consumes a terminal one.
theorem transfer_odd (i k m : Nat) :
  run (14*(i+1)) (D (pair false true k zero) true
      (cons false (pair true false (2*i+1) (rep true (m+1) zero)))) =
  some (D (pair false true (k+2*i+2) zero) true (rep true m zero)) := by
  have h1 := transfer_many i k (pair true false 1 (rep true (m+1) zero))
  rw [pair_append] at h1
  have h2 := transfer_two (k+2*i) (rep true m zero)
  have h := join h1 h2
  rw [show 14*i+14=14*(i+1) by omega] at h
  exact h

-- A D1 state with a pure pair left and nonempty unary right finishes directly.
theorem finish_left (k m : Nat) :
  run (4*k+4) (D (pair false true k zero) true (rep true (m+1) zero)) =
  some (root (unary (k+1) (m+1))) := by
  have h1 := sweepLeft k zero (rep true m zero)
  have h2 : run 4 (D zero true (cons true (pair false true k (rep true m zero)))) =
      some (root (cons true (cons false (cons true (pair false true k (rep true m zero)))))) := by
    simpa [root] using d11 zero (pair false true k (rep true m zero)) false false
  have h := join h1 h2
  rw [pair_slide] at h
  exact h

-- Internal double-one with an odd number of trailing alternating pairs.
theorem internal_odd (p i m : Nat) (hm : 0 < m) :
    ∃ n w, 0 < n ∧ Good w ∧
      run n (root (pair true false p (cons true (cons true (cons false (unary (2*i+1) m)))))) = some (root w) := by
  cases m with
  | zero => omega
  | succ m =>
    have h1 := sweepRight p zero (cons true (cons true (cons false (unary (2*i+1) (m+1)))))
    have h2 := d01 (pair false true p zero) (cons false (unary (2*i+1) (m+1))) true
    have h3 := transfer_odd i (p+1) m
    have h := join h1 (join h2 h3)
    cases m with
    | zero =>
      obtain ⟨n,w,hn,hw,hr⟩ := double_from_left (p+1+2*i+1)
      exact ⟨2*p+(2+14*(i+1))+n,w,by omega,hw,join h hr⟩
    | succ m =>
      let k := p+1+2*i+2
      exact ⟨2*p+(2+14*(i+1))+(4*k+4),unary (k+1) (m+1),by omega,Or.inl ⟨k+1,m+1,by omega,rfl⟩,join h (finish_left k m)⟩

#print axioms internal_odd

-- The even internal transfer ends in an E section with an explicit zero block.
theorem even_end (k m : Nat) :
  run (3*(m+1)+18) (D (pair false true k zero) true (cons false (rep true (m+1) zero))) =
  some (E (rep false m (pair false true k zero)) (rep true 6 zero)) := by
  let l := pair false true k zero
  have h1 := sweepD10 (m+1) l zero
  have h2 : run 3 (D (rep false (m+1) l) true (cons false zero)) =
      some (D (rep false (m+2) l) true (cons true zero)) := by
    simpa only [zero_cons,Bool.not_false,rep_succ] using d10 (rep false (m+1) l) zero false
  have h3 := d11 (rep false m l) zero false false
  have h3' : run 4 (D (rep false (m+2) l) true (cons true zero)) =
      some (D (rep false m l) false (unary 1 1)) := by
    simpa only [rep_succ,rep_zero,unary,pair_succ,pair_zero,Bool.not_false] using h3
  have h4 := single_tail 1 (rep false m l)
  have h := join h1 (join h2 (join h3' h4))
  simpa only [show 3*(m+1)+(3+(4+(4*1+7)))=3*(m+1)+18 by omega] using h

-- The special one-unary case has no zero-block obstruction.
theorem even_one (k : Nat) :
  run (2*k+25) (D (pair false true k zero) true (cons false (rep true 1 zero))) =
  some (root (unary 1 (2*k+8))) := by
  have h1 := even_end k 0
  have h2 := sweepE k zero (rep true 6 zero)
  have h3 : run 4 (E zero (pair true true k (rep true 6 zero))) =
      some (root (cons true (cons false (cons true (cons true (pair true true k (rep true 6 zero))))))) := by
    simpa only [zero_cons,root,Bool.not_false] using e000 zero (pair true true k (rep true 6 zero)) false false
  have h := join h1 (join h2 h3)
  rw [pair_ones,rep_append] at h
  simpa only [unary,pair_succ,pair_zero,show 2*k+8=2*k+6+1+1 by omega,rep_succ,show 3*(0+1)+18+(2*k+4)=2*k+25 by omega] using h

theorem internal_even_one (p i : Nat) :
  ∃ n w, 0 < n ∧ Good w ∧
    run n (root (pair true false p (cons true (cons true (cons false (unary (2*i) 1)))))) = some (root w) := by
  have h1 := sweepRight p zero (cons true (cons true (cons false (unary (2*i) 1))))
  have h2 := d01 (pair false true p zero) (cons false (unary (2*i) 1)) true
  have h3 := transfer_many i (p+1) (rep true 1 zero)
  let k := p+1+2*i
  exact ⟨2*p+(2+(14*i+(2*k+25))),unary 1 (2*k+8),by omega,Or.inl ⟨1,2*k+8,by omega,rfl⟩,join h1 (join h2 (join h3 (even_one k)))⟩

-- Exact remaining edge: even transfer with odd terminal run at least 3.
theorem internal_even_reduce (p i m : Nat) :
  run (2*p+2+14*i+3*(m+1)+18)
    (root (pair true false p (cons true (cons true (cons false (unary (2*i) (m+1))))))) =
  some (E (rep false m (pair false true (p+1+2*i) zero)) (rep true 6 zero)) := by
  have h1 := sweepRight p zero (cons true (cons true (cons false (unary (2*i) (m+1)))))
  have h2 := d01 (pair false true p zero) (cons false (unary (2*i) (m+1))) true
  have h3 := transfer_many i (p+1) (rep true (m+1) zero)
  have h4 := even_end (p+1+2*i) m
  have h := join h1 (join h2 (join h3 h4))
  simpa only [root,show 2*p+(2+(14*i+(3*(m+1)+18)))=2*p+2+14*i+3*(m+1)+18 by omega] using h

#print axioms internal_even_one
#print axioms internal_even_reduce
end H023
