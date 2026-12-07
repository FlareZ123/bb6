import GuardedInternal
import EvenCounterDouble

namespace H023.Frontier

/-- Terminal-double entry over arbitrary left suffix, preserving the
protected boundary. The start needs no extra blank cell. -/
theorem safe_double_tail (p n : Nat) (v : Stream) :
    SafePath (D v false (unary (p+1) 2)) n (2*(p+1)+25)
      (D (pair true false p (cons true v)) false (unary 1 5)) (n+2*p+1) := by
  have h1 := safe_sweepRight (p+1) n v (rep true 2 zero)
  have h2 : SafePath (D (pair false true (p+1) v) false (rep true 2 zero))
      (n+2*(p+1)) 2 (D (pair false true (p+2) v) true zero) (n+2*(p+1)+2) := by
    simpa only [rep_succ,rep_zero,pair_succ] using
      safe_d01 (pair false true (p+1) v) zero true (n+2*(p+1))
  have h3 := safe_d10 (pair false true (p+2) v) zero false (n+2*(p+1)+2)
  have h3' : SafePath (D (pair false true (p+2) v) true zero)
      (n+2*(p+1)+2) 3
      (D (cons false (pair false true (p+2) v)) true (cons true zero)) (n+2*p+5) := by
    simpa only [zero_cons,Bool.not_false,show n+2*(p+1)+2+1=n+2*p+5 by omega] using h3
  have h4 := safe_d11 (cons true (pair false true (p+1) v)) zero false false (n+2*p+3)
  have h4' : SafePath (D (cons false (pair false true (p+2) v)) true (cons true zero))
      (n+2*p+5) 4 (D (pair true false (p+1) (cons true v)) false (unary 1 1)) (n+2*p+3) := by
    simpa only [unary,pair_slide,pair_succ,pair_zero,rep_succ,rep_zero,Bool.not_false,
      show n+2*p+3+2=n+2*p+5 by omega] using h4
  have h5 := safe_reset 1 (n+2*p+1) (pair true false p (cons true v))
  have h5' : SafePath (D (pair true false (p+1) (cons true v)) false (unary 1 1))
      (n+2*p+3) 16 (D (pair true false p (cons true v)) false (unary 1 5)) (n+2*p+1) := by
    simpa only [pair_succ,show n+2*p+1+2=n+2*p+3 by omega] using h5
  have hh := SafePath.join h1 (SafePath.join h2 (SafePath.join h3' (SafePath.join h4' h5')))
  simpa only [unary,show 2*(p+1)+(2+(3+(4+16)))=2*(p+1)+25 by omega] using hh

/-- Whole-block ordinary rounds over an arbitrary left suffix.
The remaining prefix is of length 2*n; the protected distance
beyond it is an arbitrary d. -/
theorem safe_tail_rounds (n h p m d : Nat) (v : Stream) :
    SafePath (D (pair true false (n+2*h) v) false (unary p (m+2*h+1)))
      (d+2*(n+2*h)) (9*h*h+(6*p+9)*h)
      (D (pair true false n v) false (unary (p+3*h) (m+1))) (d+2*n) := by
  have hp := safe_counter_block h p (d+2*n) (pair true false n v) (rep true m zero)
  simpa only [unary,pair_append,rep_append,←rep_succ,
    show 2*h+n=n+2*h by omega,show d+2*n+4*h=d+2*(n+2*h) by omega,
    show 2*h+1+m=m+2*h+1 by omega,show 1+m=m+1 by omega] using hp

theorem safe_tail_full_reset (n r d : Nat) (v : Stream) :
    SafePath (D (pair true false (n+2*r+1) v) false (unary 1 (2*r+1)))
      (d+2*(n+2*r+1)) (9*r*r+27*r+16)
      (D (pair true false n v) false (unary 1 (2*(3*r+2)+1))) (d+2*n) := by
  have h1 := safe_tail_rounds (n+1) r 1 0 d v
  have h2 := safe_reset (1+3*r) (d+2*n) (pair true false n v)
  have h2' : SafePath (D (pair true false (n+1) v) false (unary (1+3*r) 1))
      (d+2*(n+1)) (4*(1+3*r)+12)
      (D (pair true false n v) false (unary 1 (2*(3*r+2)+1))) (d+2*n) := by
    simpa only [pair_succ,show d+2*n+2=d+2*(n+1) by omega,
      show 2*(1+3*r)+3=2*(3*r+2)+1 by omega] using h2
  have hh := SafePath.join h1 h2'
  simpa only [Nat.zero_add,show n+1+2*r=n+2*r+1 by omega,
    show 9*r*r+(6*1+9)*r+(4*(1+3*r)+12)=9*r*r+27*r+16 by omega] using hh

theorem safe_tail_final_padded (h r d : Nat) (v : Stream) (hr : h<r) :
    SafePath (D (pair true false (2*h+1) v) false (unary 1 (2*r+1)))
      (d+2*(2*h+1)) (9*h*h+33*h+16)
      (D v false (cons false (cons false (unary (2+3*h) (2*r-2*h-1))))) d := by
  have h1 := safe_tail_rounds 1 h 1 (2*r-2*h) d v
  rw [show 1+2*h=2*h+1 by omega,show 2*r-2*h+2*h+1=2*r+1 by omega] at h1
  let a := 2*r-2*h-2
  have he : 2*r-2*h+1=a+3 := by dsimp [a]; omega
  have hf : 2*r-2*h-1=a+1 := by dsimp [a]; omega
  have h2 := safe_triple (1+3*h) (d+2) (pair true false 1 v) (rep true a zero)
  have h3 := safe_d11 v (cons false (pair true false (1+3*h) (cons true (rep true a zero)))) true false d
  have h3' : SafePath (D (pair true false 1 v) true
      (pair true false (1+3*h+1) (cons true (rep true a zero)))) (d+2) 4
      (D v false (cons false (cons false
        (pair true false (1+3*h+1) (cons true (rep true a zero)))))) d := by
    simpa only [pair_succ,pair_zero,Bool.not_true] using h3
  have hh := SafePath.join h2 h3'
  have hh' : SafePath (D (pair true false 1 v) false (unary (1+3*h) (2*r-2*h+1)))
      (d+2*1) (6*(1+3*h)+10)
      (D v false (cons false (cons false (unary (2+3*h) (2*r-2*h-1))))) d := by
    simpa only [unary,he,hf,rep_succ,show a+3=a+1+1+1 by omega,
      show 1+3*h+1=2+3*h by omega,show 6*(1+3*h)+6+4=6*(1+3*h)+10 by omega] using hh
  simpa only [show 9*h*h+(6*1+9)*h+(6*(1+3*h)+10)=9*h*h+33*h+16 by omega] using
    SafePath.join h1 hh'

/-- The arithmetic stop lemma with a protected path, not merely
equality of endpoints. No primitive step can touch the old tail. -/
theorem safe_tail_padded_level (J a s j d : Nat) (v : Stream)
    (ha : 1≤a) (hj : j+a*3^s=J+a+s)
    (hstop : j<2*(a*3^s-1)) (hodd : j%2=1) :
    ∃ t, SafePath (D (pair true false J v) false (unary 1 (2*(a-1)+1)))
      (d+2*J) t (D v false (cons false (cons false
        (unary (2+3*(j/2)) (2*(a*3^s-1)-2*(j/2)-1))))) d := by
  induction s generalizing J a j with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.add_zero] at hj hstop ⊢
    have he : J=2*(j/2)+1 := by omega
    rw [he]
    exact ⟨_,safe_tail_final_padded (j/2) (a-1) d v (by omega)⟩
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
    have hr := safe_tail_full_reset J' (a-1) d v
    rw [show J'+2*(a-1)+1=J by dsimp [J']; omega,
        show 3*(a-1)+2=a'-1 by dsimp [a']; omega] at hr
    exact ⟨_,SafePath.join hr ht⟩

/-- Marker finish consumes the old double one and alternating suffix,
and exactly two cells beyond the original left support. -/
theorem safe_padded_marker_finish (j p m : Nat) :
    SafePath
      (D (cons true (cons true (pair false true j zero))) false
        (cons false (cons false (unary p m)))) (2*j+4)
      (4*j+12) (root (unary (p+j+3) m)) 0 := by
  let l := pair false true j zero
  let r := unary p m
  have h1 := safe_d00 (cons true (cons true l)) (cons false r) (2*j+3)
  have h2 : SafePath (E (cons true (cons true l)) (cons true (cons true (cons false r))))
      (2*j+3) 1 (D (cons false (cons true l)) true (cons true (cons false r))) (2*j+4) := by
    apply guardedRun_sound
    rfl
  have h3 := safe_d11 l (cons false r) false true (2*j+2)
  have h3' : SafePath (D (cons false (cons true l)) true (cons true (cons false r)))
      (2*j+4) 4 (D l true (pair true false 2 r)) (2*j+2) := by
    simpa only [pair_succ,pair_zero,Bool.not_false,show 2*j+2+2=2*j+4 by omega] using h3
  have h4 := safe_finish j (cons false (pair true false 1 r))
  have h4' : SafePath (D l true (pair true false 2 r)) (2*j+2)
      (4*j+4) (root (unary (p+j+3) m)) 0 := by
    have he : pair true false (j+1) (cons true (cons false (pair true false 1 r))) =
        unary (p+j+3) m := by
      change pair true false (j+1) (pair true false 2 (pair true false p (rep true m zero))) = _
      rw [pair_append,pair_append]
      congr 1 <;> omega
    rw [he] at h4
    simpa only [l,pair_succ,pair_zero] using h4
  have hh := SafePath.join h1 (SafePath.join h2 (SafePath.join h3' h4'))
  simpa only [l,r,show 2*j+3+1=2*j+4 by omega,show 3+(1+(4+(4*j+4)))=4*j+12 by omega] using hh

/-- A chronological terminal-double return. It creates exactly two
fresh left cells; all intermediate movement is protected. -/
theorem At.even_double_padded_return {F t j p s a : Nat}
    (h : At F t (counter j (p+1) 2) (2*j+1))
    (ha : a+3^(s+1)=p+3+s)
    (hl : a<2*(3^(s+1)-1)) (ho : a%2=1) :
    ∃ u, RootAt (F+2) (t+u)
      (unary (2+3*(a/2)+j+3) (2*(3^(s+1)-1)-2*(a/2)-1)) := by
  have h1 := safe_double_tail p (2*j+1+2) (alt j)
  have hpow : 3*3^s=3^(s+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  obtain ⟨u,hu⟩ := safe_tail_padded_level p 3 s a (2*j+4) (cons true (alt j)) (by decide)
    (by simpa only [hpow] using ha) (by simpa only [hpow] using hl) ho
  rw [hpow] at hu
  have he : alt j=cons true (pair false true j zero) := (pair_slide j zero).symm
  have h1' : SafePath (counter j (p+1) 2) (2*j+1+2) (2*(p+1)+25)
      (D (pair true false p (cons true (alt j))) false (unary 1 5)) (2*j+4+2*p) := by
    simpa only [counter,show 2*j+1+2+2*p+1=2*j+4+2*p by omega] using h1
  have hh := SafePath.join h1' hu
  rw [he] at hh
  have h3 := safe_padded_marker_finish j (2+3*(a/2)) (2*(3^(s+1)-1)-2*(a/2)-1)
  have h4 := SafePath.join hh h3
  exact ⟨2*(p+1)+25+u+(4*j+12),h.extend h4⟩

#print axioms safe_double_tail
#print axioms safe_tail_padded_level
#print axioms safe_padded_marker_finish
#print axioms At.even_double_padded_return

/-- Consume every possible ordinary round of an even terminal count,
leaving the original left tail untouched and exactly two right ones. -/
theorem At.even_counter_to_double {F t j h p : Nat}
    (ha : At F t (counter (j+2*h) p (2*h+2)) (2*(j+2*h)+1)) :
    At F (t+(9*h*h+(6*p+9)*h)) (counter j (p+3*h) 2) (2*j+1) := by
  have hp := safe_tail_rounds j h p 1 1 (cons true zero)
  have hp' : SafePath (counter (j+2*h) p (2*h+2)) (2*(j+2*h)+1)
      (9*h*h+(6*p+9)*h) (counter j (p+3*h) 2) (2*j+1) := by
    simpa only [counter,alt,show 1+2*h+1=2*h+2 by omega,
      show 1+2*(j+2*h)=2*(j+2*h)+1 by omega,show 1+2*j=2*j+1 by omega] using hp
  exact SafePath.join ha hp'

/-- Exact guarded source return of the exceptional C gate's induced
even terminal counter. The only fresh cells before the odd-unary
root are the two at marker completion. -/
theorem At.even_counter_padded_return {F t j h p s a : Nat}
    (ha : At F t (counter (j+2*h) p (2*h+2)) (2*(j+2*h)+1))
    (hp : 0<p+3*h)
    (he : a+3^(s+1)=(p+3*h-1)+3+s)
    (hl : a<2*(3^(s+1)-1)) (ho : a%2=1) :
    ∃ u, RootAt (F+2) (t+u)
      (unary (2+3*(a/2)+j+3) (2*(3^(s+1)-1)-2*(a/2)-1)) := by
  have hb := ha.even_counter_to_double
  rw [show p+3*h=p+3*h-1+1 by omega] at hb
  obtain ⟨u,hu⟩ := hb.even_double_padded_return he hl ho
  exact ⟨9*h*h+(6*p+9)*h+u,by simpa only [Nat.add_assoc] using hu⟩

#print axioms At.even_counter_to_double
#print axioms At.even_counter_padded_return

end H023.Frontier
