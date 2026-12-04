import GuardedGates

namespace H023.Frontier

/-- Transfer a pair of alternating pairs without visiting the left of
    the initial head, for arbitrary protected depth. -/
theorem safe_transfer_two (k n : Nat) (v : Stream) :
    SafePath (D (pair false true k zero) true
      (cons false (cons true (cons false (cons true v))))) n 14
      (D (pair false true (k+2) zero) true v) (n+4) := by
  have h : SafePath (D (pair false true k zero) true
      (cons false (cons true (cons false (cons true v))))) 0 14
      (D (pair false true (k+2) zero) true v) 4 := by
    apply guardedRun_sound
    rfl
  simpa only [Nat.zero_add,show 4+n=n+4 by omega] using h.addDepth n

theorem safe_transfer_many (i k n : Nat) (v : Stream) :
    SafePath (D (pair false true k zero) true (cons false (pair true false (2*i) v))) n
      (14*i) (D (pair false true (k+2*i) zero) true (cons false v)) (n+4*i) := by
  induction i generalizing k n with
  | zero => simp; exact .nil _ _
  | succ i ih =>
    rw [show 2*(i+1)=2*i+1+1 by omega,pair_succ,pair_succ]
    have h := SafePath.join (safe_transfer_two k n (cons false (pair true false (2*i) v)))
      (ih (k+2) (n+4))
    simpa only [show 14+14*i=14*(i+1) by omega,
      show k+2+2*i=k+(2*i+1+1) by omega,
      show n+4+4*i=n+4*(i+1) by omega] using h

theorem safe_transfer_odd (i k n m : Nat) :
    SafePath (D (pair false true k zero) true
      (cons false (pair true false (2*i+1) (rep true (m+1) zero)))) n
      (14*(i+1)) (D (pair false true (k+2*i+2) zero) true (rep true m zero))
      (n+4*(i+1)) := by
  have h1 := safe_transfer_many i k n (pair true false 1 (rep true (m+1) zero))
  rw [pair_append] at h1
  have h2 := safe_transfer_two (k+2*i) (n+4*i) (rep true m zero)
  have hh := SafePath.join h1 h2
  simpa only [pair_succ,pair_zero,rep_succ,show 14*i+14=14*(i+1) by omega,
    show n+4*i+4=n+4*(i+1) by omega] using hh

theorem safe_internal_even_prefix (P i m : Nat) :
    SafePath (root (twoRoot P (2*i) m)) 0 (2*P+2+14*i)
      (D (pair false true (P+2*i+1) zero) true (cons false (rep true m zero)))
      (2*(P+2*i+1)) := by
  have h1 := safe_sweepRight P 0 zero (cons true (cons true (cons false (unary (2*i) m))))
  have h2 := safe_d01 (pair false true P zero) (cons false (unary (2*i) m)) true (2*P)
  simp only [Nat.zero_add] at h1
  have h3 := safe_transfer_many i (P+1) (2*P+2) (rep true m zero)
  have hh := SafePath.join h1 (SafePath.join h2 h3)
  simpa only [root,twoRoot,unary,pair_succ,
    show P+1+2*i=P+2*i+1 by omega,
    show 2*P+(2+14*i)=2*P+2+14*i by omega,
    show 2*P+2+4*i=2*(P+2*i+1) by omega] using hh

theorem safe_internal_odd_prefix (P i m : Nat) :
    SafePath (root (twoRoot P (2*i+1) (m+1))) 0 (2*P+2+14*(i+1))
      (D (pair false true (P+2*i+3) zero) true (rep true m zero))
      (2*(P+2*i+3)) := by
  have h1 := safe_sweepRight P 0 zero (cons true (cons true (cons false (unary (2*i+1) (m+1)))))
  have h2 := safe_d01 (pair false true P zero) (cons false (unary (2*i+1) (m+1))) true (2*P)
  simp only [Nat.zero_add] at h1
  have h3 := safe_transfer_odd i (P+1) (2*P+2) m
  have hh := SafePath.join h1 (SafePath.join h2 h3)
  simpa only [root,twoRoot,unary,pair_succ,
    show P+1+2*i+2=P+2*i+3 by omega,
    show 2*P+(2+14*(i+1))=2*P+2+14*(i+1) by omega,
    show 2*P+2+4*(i+1)=2*(P+2*i+3) by omega] using hh

theorem safe_d10 (l r : Stream) (b : Bool) (n : Nat) :
    SafePath (D l true (cons false (cons b r))) n 3
      (D (cons false l) true (cons (!b) r)) (n+1) := by
  have h : SafePath (D l true (cons false (cons b r))) 0 3
      (D (cons false l) true (cons (!b) r)) 1 := by
    apply guardedRun_sound
    cases b <;> rfl
  simpa only [Nat.zero_add,show 1+n=n+1 by omega] using h.addDepth n

theorem safe_sweepD10 (h n : Nat) (l r : Stream) :
    SafePath (D l true (cons false (rep true h r))) n (3*h)
      (D (rep false h l) true (cons false r)) (n+h) := by
  induction h generalizing l n with
  | zero => simp; exact .nil _ _
  | succ h ih =>
    have h1 := safe_d10 l (rep true h r) true n
    simp only [Bool.not_true] at h1
    have hh := SafePath.join h1 (ih (n+1) (cons false l))
    have he : rep false h (cons false l)=rep false (h+1) l :=
      rep_append false h 1 l
    simpa only [rep_succ,he,show 3+3*h=3*(h+1) by omega,
      show n+1+h=n+(h+1) by omega] using hh

/-- The even internal transfer ends at the gate with exact protected
    depth; it never consults a previously unvisited left cell. -/
theorem safe_even_end (k m : Nat) :
    SafePath (D (pair false true (k+1) zero) true (cons false (rep true (m+1) zero)))
      (2*(k+1)) (3*(m+1)+18)
      (E (rep false m (pair false true (k+1) zero)) (rep true 6 zero))
      (2*k+m+1) := by
  let l := pair false true (k+1) zero
  have h1 := safe_sweepD10 (m+1) (2*(k+1)) l zero
  have h2 := safe_d10 (rep false (m+1) l) zero false (2*(k+1)+(m+1))
  have h2' : SafePath (D (rep false (m+1) l) true (cons false zero))
      (2*(k+1)+(m+1)) 3
      (D (rep false (m+2) l) true (cons true zero)) (2*k+m+4) := by
    simpa only [zero_cons,Bool.not_false,rep_succ,
      show 2*(k+1)+(m+1)+1=2*k+m+4 by omega] using h2
  have h3 := safe_d11 (rep false m l) zero false false (2*k+m+2)
  have h3' : SafePath (D (rep false (m+2) l) true (cons true zero))
      (2*k+m+4) 4 (D (rep false m l) false (unary 1 1)) (2*k+m+2) := by
    simpa only [rep_succ,rep_zero,unary,pair_succ,pair_zero,Bool.not_false,
      show 2*k+m+2+2=2*k+m+4 by omega] using h3
  have h4 := safe_single_tail 1 (2*k+m+1) (rep false m l)
  have hh := SafePath.join h1 (SafePath.join h2' (SafePath.join h3' h4))
  simpa only [l,show 3*(m+1)+(3+(4+(4*1+7)))=3*(m+1)+18 by omega,
    show 2*k+m+1+1=2*k+m+2 by omega] using hh

/-- All even-internal gate entries, including the small-buffer regime. -/
theorem RootAt.internal_even {F t P i m : Nat}
    (h : RootAt F t (twoRoot P (2*i) (m+1))) :
    At F (t+(2*P+2+14*i)+3*(m+1)+18)
      (E (rep false m (pair false true (P+2*i+1) zero)) (rep true 6 zero))
      (2*(P+2*i)+m+1) := by
  have hp := SafePath.join h (safe_internal_even_prefix P i (m+1))
  have hh := SafePath.join hp (safe_even_end (P+2*i) m)
  simpa only [At,Nat.add_assoc] using hh

/-- Large-gate specialization ready for the history-reuse theorems. -/
theorem RootAt.internal_gate {F t P i b : Nat}
    (h : RootAt F t (twoRoot P (2*i) (b+6))) :
    At F (t+(2*P+2+14*i)+3*(b+6)+18)
      (gate b (P+2*i)) (b+2*(P+2*i)+6) := by
  have hh := RootAt.internal_even (m:=b+5) h
  simpa only [gate,show 2*(P+2*i)+(b+5)+1=b+2*(P+2*i)+6 by omega] using hh

/-- Odd-internal transfer with at least two terminal ones. It returns
    a root and a genuine new D contact, independent of parity. -/
theorem RootAt.internal_odd_finish {F t P i m : Nat}
    (h : RootAt F t (twoRoot P (2*i+1) (m+2))) :
    RootAt (F+2) (t+(2*P+2+14*(i+1))+(4*(P+2*i+3)+4))
      (unary (P+2*i+4) (m+1)) ∧
    FirstContact (F+1) (t+(2*P+2+14*(i+1))+4*(P+2*i+3)+3) .D
      (unary (P+2*i+4) (m+1)) := by
  have hp := SafePath.join h (safe_internal_odd_prefix P i (m+1))
  have hp' : At F (t+(2*P+2+14*(i+1)))
      (D (pair false true (P+2*i+3) zero) true (cons true (rep true m zero)))
      (2*(P+2*i+3)) := hp
  exact ⟨hp'.finish,hp'.finish_D⟩

/-- Terminal single one after odd-internal transfer: the left double
    entry has a 23-move guarded path at the exact remaining depth. -/
theorem safe_double_left (p : Nat) :
    SafePath (D (pair false true (p+2) zero) true zero) (2*(p+2)) 23
      (counter p 1 5) (2*p+1) := by
  have h1 : SafePath (D (pair false true (p+2) zero) true zero)
      (2*(p+2)) 3
      (D (cons false (pair false true (p+2) zero)) true (cons true zero))
      (2*p+5) := by
    simpa only [zero_cons,Bool.not_false,show 2*(p+2)+1=2*p+5 by omega] using
      safe_d10 (pair false true (p+2) zero) zero false (2*(p+2))
  have h2 := safe_d11 (cons true (pair false true (p+1) zero)) zero false false (2*p+3)
  have h2' : SafePath (D (cons false (pair false true (p+2) zero)) true (cons true zero))
      (2*p+5) 4 (counter (p+1) 1 1) (2*p+3) := by
    simpa only [counter,alt,unary,pair_slide,pair_succ,pair_zero,rep_succ,rep_zero,Bool.not_false,
      show 2*p+3+2=2*p+5 by omega] using h2
  have h3 := safe_reset 1 (2*p+1) (alt p)
  have h3' : SafePath (counter (p+1) 1 1) (2*p+3) 16
      (counter p 1 5) (2*p+1) := by
    simpa only [counter,alt,pair_succ,show 2*p+1+2=2*p+3 by omega] using h3
  exact SafePath.join h1 (SafePath.join h2' h3')

theorem RootAt.internal_odd_double {F t P i : Nat}
    (h : RootAt F t (twoRoot P (2*i+1) 1)) :
    At F (t+(2*P+2+14*(i+1))+23)
      (counter (P+2*i+1) 1 5) (2*(P+2*i+1)+1) := by
  have hp := SafePath.join h (safe_internal_odd_prefix P i 0)
  have hh := safe_double_left (P+2*i+1)
  exact SafePath.join hp hh

#print axioms RootAt.internal_even
#print axioms RootAt.internal_gate
#print axioms RootAt.internal_odd_finish
#print axioms RootAt.internal_odd_double
end H023.Frontier
