import GuardedInternal
import SmallGatePhaseArithmetic

namespace H023.Frontier

/-- The two expansion contacts omitted by the original admissible
parity class. Both are genuine chronological first contacts. -/
theorem RootAt.expand_A {F t p : Nat} (h : RootAt F t (unary p 1)) :
    FirstContact (F+1) (t+4*p+7) .A (rep true (2*p+5) zero) := by
  have hp := safe_single_tail p 0 zero
  have hp' : SafePath (root (unary p 1)) 1 (4*p+7)
      (E zero (rep true (2*p+4) zero)) 0 := hp
  simpa only [Nat.add_assoc] using h.contact_from hp' (by rfl) (by rfl)

theorem RootAt.expand_C {F t p : Nat} (h : RootAt F t (unary p 1)) :
    FirstContact (F+3) (t+4*p+9) .C
      (cons false (rep true (2*p+6) zero)) := by
  have h1 := safe_single_tail p 2 zero
  have h2 : SafePath (E zero (rep true (2*p+4) zero)) 2 2
      ⟨.B,zero,false,rep true (2*p+6) zero⟩ 0 := by
    apply guardedRun_sound
    rfl
  have hp : SafePath (root (unary p 1)) 3 (4*p+9)
      ⟨.B,zero,false,rep true (2*p+6) zero⟩ 0 := by
    simpa only [root,show 4*p+7+2=4*p+9 by omega] using SafePath.join h1 h2
  simpa only [Nat.add_assoc] using h.contact_from hp (by rfl) (by rfl)

/-- A historical A contact with the scanned marker changed to one
consumes the alternating suffix by the E sweep, then expands five
more cells. No assumption on the old frontier history is required. -/
theorem safe_A_marker (k p : Nat) :
    SafePath (⟨.A,pair false true k zero,true,rep true (2*p+5) zero⟩ : Cfg)
      (2*k+5) (2*k+5) (root (unary 1 (2*p+2*k+8))) 0 := by
  have h1 : SafePath (⟨.A,pair false true k zero,true,rep true (2*p+5) zero⟩ : Cfg)
      (2*k+5) 1 (E (pair false true k zero) (rep true (2*p+6) zero)) (2*k+4) := by
    apply guardedRun_sound
    rfl
  have h2 := safe_sweepE k 4 zero (rep true (2*p+6) zero)
  rw [pair_ones,rep_append] at h2
  have h2' : SafePath (E (pair false true k zero) (rep true (2*p+6) zero))
      (2*k+4) (2*k) (E zero (rep true (2*k+(2*p+6)) zero)) 4 := by
    simpa only [show 4+2*k=2*k+4 by omega] using h2
  have h3 : SafePath (E zero (rep true (2*k+(2*p+6)) zero)) 4 4
      (root (unary 1 (2*p+2*k+8))) 0 := by
    rw [show 2*p+2*k+8=2*k+(2*p+6)+2 by omega]
    apply guardedRun_sound
    rfl
  simpa only [show 1+(2*k+4)=2*k+5 by omega] using
    SafePath.join h1 (SafePath.join h2' h3)

theorem At.gate_A {F t b k u p : Nat}
    (h : At F t (gate b k) (b+2*k+6))
    (hc : FirstContact (b+1) u .A (rep true (2*p+5) zero)) :
    RootAt (F+5) (t+4+(u+1)+(2*k+5)) (unary 1 (2*p+2*k+8)) := by
  exact (h.gate_prefix hc).extend (safe_A_marker k p)

/-- A counter with odd left index and sufficient terminal ones,
including even terminal lengths, consumes its entire left block.
This is one grouped ordinary-round path, not an iteration of the
odd-only fastDrain evaluator. -/
theorem safe_counter_odd_all (h p m n : Nat) (hm : 2*h+3≤m) :
    SafePath (counter (2*h+1) p m) (n+4*(h+1))
      (roundCost p (h+1))
      (root (unary (p+3*(h+1)) (m-2*(h+1)))) n := by
  let a := m-(2*h+3)
  have he : 2*(h+1)+1+a=m := by omega
  have hf : a+1=m-2*(h+1) := by omega
  have hl : alt (2*h+1)=pair true false (2*(h+1)) zero := by
    rw [show 2*(h+1)=2*h+1+1 by omega,←pair_append]
    simp only [alt,pair_succ,pair_zero,zero_cons]
  have hp := safe_counter_block (h+1) p n zero (rep true a zero)
  simpa only [counter,hl,unary,root,roundCost,rep_append,he,←rep_succ,hf] using hp

theorem At.odd_counter_all {F t h p m : Nat}
    (ha : At F t (counter (2*h+1) p m) (2*(2*h+1)+1))
    (hm : 2*h+3≤m) :
    RootAt (F+1) (t+roundCost p (h+1))
      (unary (p+3*(h+1)) (m-2*(h+1))) := by
  have hp := safe_counter_odd_all h p m 0 hm
  simp only [Nat.zero_add] at hp
  rw [show 4*(h+1)=2*(2*h+1)+1+1 by omega] at hp
  exact ha.extend hp

/-- Even and odd whole-root drains with exact guarded clocks. -/
theorem RootAt.even_to_counter {F t p h : Nat}
    (ha : RootAt F t (unary p (2*h+2))) (hp : 0<p+2*h) :
    At (F+2*h) (t+zeroCost p h+(2*(p+2*h)+25))
      (counter (p+2*h-1) 1 5) (2*(p+2*h-1)+1) := by
  have hr := ha.zero_block h (by omega)
  rw [show 2*h+2-2*h=2 by omega] at hr
  have he : p+2*h-1+1=p+2*h := by omega
  have hr' : RootAt (F+2*h) (t+zeroCost p h) (unary (p+2*h-1+1) 2) := by
    rw [he]; exact hr
  simpa only [he] using hr'.double_entry

theorem RootAt.odd_to_counter {F t p h : Nat}
    (ha : RootAt F t (unary p (2*h+1))) :
    let P := p+2*h
    let j := 2*P+4
    At (F+2*h+5+j)
      (t+zeroCost p h+(4*P+11)+zeroCost 1 (P+2)+(2*(2*P+5)+25))
      (counter j 1 5) (2*j+1) := by
  dsimp only
  have hr := ha.zero_block h (by omega)
  rw [show 2*h+1-2*h=1 by omega] at hr
  have hx := hr.expand
  rw [show 2*(p+2*h)+6=2*(p+2*h+2)+2 by omega] at hx
  have hh := hx.even_to_counter (by omega)
  simpa only [show 1+2*(p+2*h+2)=2*(p+2*h)+5 by omega,
    show 2*(p+2*h)+5-1=2*(p+2*h)+4 by omega,
    show 2*(p+2*h+2)=2*(p+2*h)+4 by omega] using hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem z2_prefix_safe_tail (l : Stream) :
    SafePath (E (rep false 2 (pair false true 8 (cons false l))) (rep true 6 zero))
      18 431 (D (cons false l) true (unary 9 11)) 1 := by
  apply guardedRun_sound
  rfl

/-- The small gate's entire guarded path, with the minimal two-cell
new extension and an unbounded pair count. -/
theorem safe_z2_large (n : Nat) :
    SafePath (E (rep false 2 (pair false true (8+n) zero)) (rep true 6 zero))
      (2*(8+n)+3) (4*n+435) (root (unary (n+10) 11)) 0 := by
  have h : SafePath (E (rep false 2 (pair false true (8+n) zero)) (rep true 6 zero))
      (2*(8+n)+3) 431 (D (pair false true n zero) true (unary 9 11)) (2*n+2) := by
    rw [←pair_append]
    cases n with
    | zero =>
      simpa only [pair_zero,zero_cons] using (z2_prefix_safe_tail zero).addDepth 1
    | succ n =>
      simpa only [pair_succ,
        show 18+(2*(n+1)+1)=2*(8+(n+1))+3 by omega,
        show 1+(2*(n+1)+1)=2*(n+1)+2 by omega] using
        (z2_prefix_safe_tail (cons true (pair false true n zero))).addDepth (2*(n+1)+1)
  have h' := safe_finish n (cons false (unary 8 11))
  have hh := SafePath.join h h'
  simpa only [unary,←pair_succ,pair_append,show 431+(4*n+4)=4*n+435 by omega,
    show n+1+9=n+10 by omega] using hh

theorem At.small_finish {F t n : Nat}
    (h : At F t (E (rep false 2 (pair false true (8+n) zero)) (rep true 6 zero))
      (2*(8+n)+1)) :
    RootAt (F+2) (t+(4*n+435)) (unary (n+10) 11) := by
  have hp := safe_z2_large n
  rw [show 2*(8+n)+3=2*(8+n)+1+2 by omega] at hp
  exact h.extend hp

#print axioms RootAt.expand_A
#print axioms RootAt.expand_C
#print axioms At.gate_A
#print axioms At.odd_counter_all
#print axioms RootAt.even_to_counter
#print axioms RootAt.odd_to_counter
#print axioms At.small_finish

end H023.Frontier
