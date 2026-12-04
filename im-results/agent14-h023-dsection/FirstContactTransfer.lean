import Double
import FrontierLocality

namespace H023.Frontier

/-- A zero-consuming round stops on the first newly exposed left cell
    in state C. The right ray is exactly 0 followed by the shortened
    unary/alternating word. The first cell can be arbitrary. -/
theorem first_contact_C (p : Nat) (b : Bool) (l v : Stream) :
    run (6*p+9) (D (cons b l) false
      (pair true false p (cons true (cons true (cons true v))))) =
    some ⟨.C,l,b,cons false (pair true false (p+1) (cons true v))⟩ := by
  have h := triple p (cons b l) v
  have h' : run 3 (D (cons b l) true (pair true false (p+1) (cons true v))) =
      some ⟨.C,l,b,cons false (pair true false (p+1) (cons true v))⟩ := by
    rfl
  simpa only [show 6*p+6+3=6*p+9 by omega] using join h h'

/-- The second contact is in D, provided the first cell is zero. -/
theorem first_contact_D (p : Nat) (b : Bool) (l v : Stream) :
    run (6*p+10) (D (cons false (cons b l)) false
      (pair true false p (cons true (cons true (cons true v))))) =
    some (D l b (pair true false (p+2) (cons true v))) := by
  have h := first_contact_C p false (cons b l) v
  have h' : run 1 (⟨.C,cons b l,false,cons false (pair true false (p+1) (cons true v))⟩ : Cfg) =
      some (D l b (pair true false (p+2) (cons true v))) := by rfl
  simpa only [show 6*p+9+1=6*p+10 by omega] using join h h'

/-- Any alternating tail encountered in D1 is transferred completely
    to the right, with a precise clock and no halt query. -/
theorem contact_D_transfer (k : Nat) (r : Stream) :
    run (4*k+4) (D (pair false true k zero) true (cons true r)) =
      some (root (pair true false (k+1) (cons true r))) := by
  have h := sweepLeft k zero r
  have h' : run 4 (D zero true (cons true (pair false true k r))) =
      some (root (cons true (cons false (cons true (pair false true k r))))) := by
    simpa [root] using d11 zero (pair false true k r) false false
  have hh := join h h'
  rw [pair_slide] at hh
  simpa only [pair_succ] using hh

/-- The corresponding C1 contact exposes an odd counter, not a
    guaranteed blank-left root. This is a genuine separate branch. -/
theorem contact_C_transfer (j : Nat) (r : Stream) :
    run 9 (⟨.C,pair false true (j+2) zero,true,cons false r⟩ : Cfg) =
      some (D (alt j) false (pair true false 2 r)) := by
  simp [run,step,left,right,D,alt,pair_succ,pair_slide]

/-- A block of n successive zero-pair rounds, valid with arbitrary
    untouched left and right tails. The clock sums an arithmetic series. -/
theorem zero_block (n p : Nat) (l v : Stream) :
    run (6*n*n+(6*p+4)*n) (D (pair false false n l) false
       (pair true false p (rep true (2*n+1) v))) =
       some (D l false (pair true false (p+2*n) (cons true v))) := by
  induction n generalizing p with
  | zero => simp [run]
  | succ n ih =>
    have h := first_contact_D p false (pair false false n l) (rep true (2*n) v)
    have ht := ih (p+2)
    have h1 : 2*(n+1)+1 = 2*n+1+1+1 := by omega
    have h2 : p+2+2*n=p+2*(n+1) := by omega
    have hc : 6*(n+1)*(n+1)+(6*p+4)*(n+1) =
        6*p+10+(6*n*n+(6*(p+2)+4)*n) := by
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    rw [h1,hc]
    simp only [pair_succ false false,rep_succ] 
    have hh := join h ht
    simpa only [rep_succ, h2] using hh


/-- The complete D-contact transfer at any second cell of a zero block.
    No iteration over the buffer size or alternating suffix is needed. -/
theorem D_interval (n p k : Nat) (v : Stream) :
    run (6*n*n+(6*p+4)*n + (6*(p+2*n)+10) + (4*k+4))
      (D (pair false false n (cons false (cons true (pair false true k zero)))) false
        (pair true false p (rep true (2*n+3) v))) =
      some (root (pair true false (k+1+(p+2*n+2)) (cons true v))) := by
  let l := cons false (cons true (pair false true k zero))
  have h := zero_block n p l (cons true (cons true v))
  have hr : rep true (2*n+1) (cons true (cons true v)) = rep true (2*n+3) v := by
    simpa only [rep_succ,rep_zero,show 2*n+1+2=2*n+3 by omega] using
      rep_append true (2*n+1) 2 v
  rw [hr] at h
  have h' := first_contact_D (p+2*n) true (pair false true k zero) v
  have h'' := contact_D_transfer k (cons false (pair true false (p+2*n+1) (cons true v)))
  have hh := join (join h h') h''
  simpa only [l,← pair_succ, pair_append,show p+2*n+1+1=p+2*n+2 by omega] using hh

#print axioms D_interval
#print axioms first_contact_C
#print axioms first_contact_D
#print axioms contact_D_transfer
#print axioms contact_C_transfer
#print axioms zero_block
end H023.Frontier
