import CounterTail
namespace H023

/-- The terminal-double entry is valid over an arbitrary uninspected
left tail. It inserts a single 1 between the new alternating prefix
and the old tail. The prefix length is p, not p+1. -/
theorem double_prefix_tail (p : Nat) (v : Stream) :
    run 23 (D (pair false true (p+2) v) true zero) =
      some (D (pair true false p (cons true v)) false (unary 1 5)) := by
  have h1 : run 3 (D (pair false true (p+2) v) true zero) =
      some (D (cons false (pair false true (p+2) v)) true (cons true zero)) := by
    simpa only [zero_cons,Bool.not_false] using d10 (pair false true (p+2) v) zero false
  have h2 := d11 (cons true (pair false true (p+1) v)) zero false false
  have h2' : run 4 (D (cons false (pair false true (p+2) v)) true (cons true zero)) =
      some (D (pair true false (p+1) (cons true v)) false (unary 1 1)) := by
    simpa only [pair_succ,pair_slide,unary,pair_zero,rep_succ,rep_zero,Bool.not_false] using h2
  have h3 := counterTail_reset p 1 (cons true v)
  exact join h1 (join h2' h3)

/-- Arbitrary-tail form of a two-one counter entry, with positive
alternating count. -/
theorem double_tail (p : Nat) (v : Stream) :
    run (2*(p+1)+25) (D v false (unary (p+1) 2)) =
      some (D (pair true false p (cons true v)) false (unary 1 5)) := by
  have h1 := sweepRight (p+1) v (rep true 2 zero)
  have h2 := d01 (pair false true (p+1) v) zero true
  have h2' : run 2 (D (pair false true (p+1) v) false (rep true 2 zero)) =
      some (D (pair false true (p+2) v) true zero) := by
    simpa only [rep_succ,rep_zero,pair_succ] using h2
  have h := join h1 (join h2' (double_prefix_tail p v))
  simpa only [unary,show 2+23=25 by decide] using h

/-- Many ordinary counter rounds over an arbitrary protected tail;
the retained terminal count is positive and the clock is exact. -/
theorem tail_rounds (n h p m : Nat) (v : Stream) :
    run (9*h*h+(6*p+9)*h)
      (D (pair true false (n+2*h) v) false (unary p (m+2*h+1))) =
      some (D (pair true false n v) false (unary (p+3*h) (m+1))) := by
  induction h generalizing p with
  | zero => simp [run]
  | succ h ih =>
    have h1 := counterTail_two (n+2*h) p (m+2*h) v
    have h2 := ih (p+3)
    have hc : 9*(h+1)*(h+1)+(6*p+9)*(h+1) =
        6*p+18+(9*h*h+(6*(p+3)+9)*h) := by
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    simpa only [hc,show n+2*(h+1)=n+2*h+2 by omega,
      show m+2*(h+1)+1=m+2*h+3 by omega,
      show p+3+3*h=p+3*(h+1) by omega] using join h1 h2

theorem tail_full_reset (n r : Nat) (v : Stream) :
    run (9*r*r+27*r+16)
      (D (pair true false (n+2*r+1) v) false (unary 1 (2*r+1))) =
      some (D (pair true false n v) false (unary 1 (2*(3*r+2)+1))) := by
  have h1 := tail_rounds (n+1) r 1 0 v
  have h2 := counterTail_reset n (1+3*r) v
  have hh := join h1 h2
  simpa only [Nat.zero_add,show n+1+2*r=n+2*r+1 by omega,
    show 9*r*r+(6*1+9)*r+(4*(1+3*r)+12)=9*r*r+27*r+16 by omega,
    show 2*(1+3*r)+3=2*(3*r+2)+1 by omega] using hh

theorem tail_final_padded (h r : Nat) (v : Stream) (hr : h<r) :
    run (9*h*h+33*h+16)
      (D (pair true false (2*h+1) v) false (unary 1 (2*r+1))) =
      some (D v false (cons false (cons false (unary (2+3*h) (2*r-2*h-1))))) := by
  have h1 := tail_rounds 1 h 1 (2*r-2*h) v
  have h2 := counterTail_last (1+3*h) (2*r-2*h-2) v
  rw [show 1+2*h=2*h+1 by omega,
      show 2*r-2*h+2*h+1=2*r+1 by omega] at h1
  rw [show 2*r-2*h-2+3=2*r-2*h+1 by omega] at h2
  have hh := join h1 h2
  simpa only [show 9*h*h+(6*1+9)*h+(6*(1+3*h)+10)=9*h*h+33*h+16 by omega,
      show 1+3*h+1=2+3*h by omega,
      show 2*r-2*h-2+1=2*r-2*h-1 by omega] using hh

theorem tail_pow_three_le (s : Nat) : s+1≤3^s := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

/-- Exact guarded arithmetic reset level over an arbitrary tail.
The odd final residual forces the padded exit, not a guess
from a bounded evaluation of the counter. -/
theorem tail_padded_level (J a s j : Nat) (v : Stream)
    (ha : 1≤a) (hj : j+a*3^s=J+a+s)
    (hstop : j<2*(a*3^s-1)) (hodd : j%2=1) :
    ∃ t, run t (D (pair true false J v) false (unary 1 (2*(a-1)+1))) =
      some (D v false (cons false (cons false
        (unary (2+3*(j/2)) (2*(a*3^s-1)-2*(j/2)-1))))) := by
  induction s generalizing J a j with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.add_zero] at hj hstop ⊢
    have he : J=2*(j/2)+1 := by omega
    rw [he]
    exact ⟨_,tail_final_padded (j/2) (a-1) v (by omega)⟩
  | succ s ih =>
    have hpow : a*3^(s+1)=(3*a)*3^s := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hpow] at hj hstop ⊢
    have hmul := Nat.mul_le_mul_left (3*a) (tail_pow_three_le s)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    have hsl : s≤3*a*s := by
      calc
        s = 1*s := by simp
        _ ≤ 3*a*s := Nat.mul_le_mul_right s (by omega)
    have hgo : 2*(a-1)<J := by omega
    let J' := J-2*(a-1)-1
    let a' := 3*a
    have hj' : j+a'*3^s=J'+a'+s := by dsimp [a',J']; omega
    obtain ⟨t,ht⟩ := ih J' a' j (by dsimp [a']; omega) hj' hstop hodd
    have hr := tail_full_reset J' (a-1) v
    rw [show J'+2*(a-1)+1=J by dsimp [J']; omega,
        show 3*(a-1)+2=a'-1 by dsimp [a']; omega] at hr
    exact ⟨_,join hr ht⟩

/-- Padded exit immediately before the double-one marker created
by the arbitrary-tail double entry. This finish is safe for every
j,p,m; it consumes the complete left alternating suffix. -/
theorem padded_marker_finish (j p m : Nat) :
    run (4*j+12)
      (D (cons true (cons true (pair false true j zero))) false
        (cons false (cons false (unary p m)))) =
      some (root (unary (p+j+3) m)) := by
  let l := pair false true j zero
  let r := unary p m
  have h1 := d00 (cons true (cons true l)) (cons false r)
  have h2 := e1 (cons true l) (cons true (cons false r)) true
  have h3 := d11 l (cons false r) false true
  have h4 := sweepLeft j zero (cons false (pair true false 1 r))
  have h4' : run (4*j) (D l true (pair true false 2 r)) =
      some (D zero true (cons true (pair false true j (cons false (pair true false 1 r))))) := by
    simpa only [l,pair_succ,pair_zero] using h4
  have h5 := d11 zero (pair false true j (cons false (pair true false 1 r))) false false
  simp only [zero_cons,Bool.not_false] at h5
  have he : cons true (cons false
      (cons true (pair false true j (cons false (pair true false 1 r))))) =
      pair true false (j+3) r := by
    rw [pair_slide]
    change pair true false 1 (pair true false j (pair true false 2 r)) = _
    rw [pair_append,pair_append]
    congr 1 <;> omega
  rw [he] at h5
  have hh := join h1 (join h2 (join h3 (join h4' h5)))
  simpa only [r,unary,root,pair_append,
    show 3+(1+(4+(4*j+4)))=4*j+12 by omega,
    show j+3+p=p+j+3 by omega] using hh

/-- General terminal-double safety theorem whenever the induced
odd-counter prefix exits with an odd residual. -/
theorem even_double_padded_return (j p s a : Nat)
    (ha : a+3^(s+1)=p+3+s)
    (hl : a<2*(3^(s+1)-1)) (ho : a%2=1) :
    ∃ t, run t (counter j (p+1) 2) =
      some (root (unary (2+3*(a/2)+j+3) (2*(3^(s+1)-1)-2*(a/2)-1))) := by
  have h1 := double_tail p (alt j)
  have hpow : 3*3^s=3^(s+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  obtain ⟨t,ht⟩ := tail_padded_level p 3 s a (cons true (alt j)) (by decide)
    (by simpa only [hpow] using ha) (by simpa only [hpow] using hl) ho
  rw [hpow] at ht
  have he : alt j=cons true (pair false true j zero) := (pair_slide j zero).symm
  have h2 := join h1 ht
  rw [he] at h2
  refine ⟨2*(p+1)+25+t+(4*j+12), ?_⟩
  simpa only [counter,he] using
    join h2 (padded_marker_finish j (2+3*(a/2)) (2*(3^(s+1)-1)-2*(a/2)-1))

#print axioms double_tail
#print axioms tail_rounds
#print axioms tail_padded_level
#print axioms padded_marker_finish
#print axioms even_double_padded_return
end H023
