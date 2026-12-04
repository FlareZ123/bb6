import FirstContactTransfer
import FrameRenewal

namespace H023.Frontier

/-- An E1 contact followed by one D11 round, for arbitrary right tail. -/
theorem contact_E_transfer (j : Nat) (r : Stream) :
    run 5 (E (cons true (pair false true (j+1) zero))
      (cons true (cons true r))) =
      some (D (alt j) false (pair true false 1 (cons true r))) := by
  simp [run,step,left,right,D,E,alt,pair_succ,pair_slide]

/-- The two internal-double root forms differ by a single triple round. -/
def fourRoot (P q m : Nat) : Stream :=
  pair true false P (cons true (cons true (cons true (cons true (cons false (unary q m))))))
def twoRoot (P q m : Nat) : Stream :=
  pair true false P (cons true (cons true (cons false (unary q m))))

theorem four_to_two (P q m : Nat) :
    run (6*P+10) (root (fourRoot P q m)) =
      some (root (twoRoot (P+2) q m)) := by
  simpa only [root,fourRoot,twoRoot,zero_cons] using
    first_contact_D P false zero (cons true (cons false (unary q m)))

theorem contact_four_transfer (k P q m : Nat) :
    run (4*k+4) (D (pair false true k zero) true (fourRoot (P+1) q m)) =
      some (root (fourRoot (k+1+(P+1)) q m)) := by
  simpa only [fourRoot,pair_succ,← pair_succ,pair_append] using
    contact_D_transfer k (cons false (fourRoot P q m))

/-- The arithmetic parity class for odd counters. Every ordinary round
    and complete reset maintains it. -/
def CounterParity (p r : Nat) : Prop := (p+r)%2=1

theorem counter_round_parity (p r : Nat) (hr : 1 ≤ r)
    (h : CounterParity p r) : CounterParity (p+3) (r-1) := by
  unfold CounterParity at *
  omega

theorem counter_reset_parity (p r : Nat) (h : CounterParity p r) :
    CounterParity 1 (p+3*r+1) := by
  unfold CounterParity at *
  omega

theorem counter_exit_even_parity (p r h : Nat) (hh : h<r)
    (hp : CounterParity p r) : CounterParity (p+3*h+1) (r-h-1) := by
  unfold CounterParity at *
  omega

theorem counter_exit_odd_parity (p r h : Nat) (hh : h<r)
    (hp : CounterParity p r) : CounterParity (p+3*h+3) (r-h-1) := by
  unfold CounterParity at *
  omega

/-- At the even-residual zero root, even p entails an odd positive r.
    Thus all even internal gates in this class have z=2 mod 4. -/
theorem even_gate_congruence (p r : Nat) (hp : p%2=0)
    (h : CounterParity p r) : 1≤r ∧ (2*r)%4=2 := by
  unfold CounterParity at h
  omega

/-- The virtual right-frontier residue is determined by the support
    depth and the arithmetic counter parity. W and F are absolute,
    nonnegative frontiers; the head coordinate need not be nonnegative. -/
theorem counter_frontier_residue (F W j p r : Nat)
    (hF : F%4=1) (h : CounterParity p r)
    (he : F+W=2*p+2*r+2*j+2) :
    W%4=3-2*(j%2) := by
  unfold CounterParity at h
  omega

theorem zero_root_frontier_residue (F W p r : Nat)
    (h : CounterParity p r) (hw : W%4=3)
    (he : F+W=2*p+2*r+3) : F%4=2 := by
  unfold CounterParity at h
  omega

theorem internal_frontier_residue (F W P q r : Nat)
    (hP : P%2=1) (h : CounterParity q r) (hw : W%4=3)
    (he : F+W=2*P+2*q+2*r+4) : F%4=1 := by
  unfold CounterParity at h
  omega

theorem four_frontier_residue (F W P q r : Nat)
    (hP : P%2=1) (h : CounterParity q r) (hw : W%4=3)
    (he : F+W=2*P+2*q+2*r+6) : F%4=3 := by
  unfold CounterParity at h
  omega

/-- Every eligible C contact born in an admissible odd-unary block
    lies in the same parity class as the distinguished counter. -/
theorem odd_block_contact_parity (H W p r i d : Nat)
    (hw : W%4=1) (hH : H+W=2*p+2*r+1)
    (hi : i<r) (hd : d=H+2*i+1) (hd4 : d%4=3) :
    CounterParity (p+2*i+1) (r-i-1) := by
  unfold CounterParity
  omega

/-- An eligible D contact born in an admissible even-unary block has
    odd alternating parameter and terminal length divisible by four. -/
theorem even_block_contact_parity (H W p m i d : Nat)
    (hw : W%4=3) (hp : p%2=1) (hm : m%2=0)
    (hH : H+W=2*p+m) (hi : 2*i+2<m)
    (hd : d=H+2*i+2) (hd4 : d%4=3) :
    (p+2*i+2)%2=1 ∧ (m-2*i-2)%4=0 := by
  constructor <;> omega

/-- A new first-contact request lying beyond the visited frontier is
    not a timeout: an exact SafePath to the buffered S configuration
    closes an arbitrary-tail cylinder and proves all-time nonhalting. -/
def bufferedS (b k : Nat) : Cfg :=
  D (rep false b (cons true (pair false true k zero))) false (unary 1 8)

theorem rep_false_prefix (b : Nat) (s : Stream) (i : Nat) (hi : i<b) :
    rep false b s i=false := by
  induction b generalizing i with
  | zero => omega
  | succ b ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

theorem future_buffer_live {b k n t : Nat}
    (path : SafePath S n t (bufferedS b k) (b+1+2*k))
    (hb : n≤b) (ht : 0<t) :
    ∀ q, run q S ≠ none := by
  apply path.live_of_frame ht
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro i hi
    change false = rep false b (cons true (pair false true k zero)) i
    exact (rep_false_prefix b _ i (by omega)).symm
  · omega

#print axioms contact_E_transfer
#print axioms four_to_two
#print axioms contact_four_transfer
#print axioms counter_round_parity
#print axioms counter_reset_parity
#print axioms counter_exit_even_parity
#print axioms counter_exit_odd_parity
#print axioms even_gate_congruence
#print axioms counter_frontier_residue
#print axioms odd_block_contact_parity
#print axioms even_block_contact_parity
#print axioms future_buffer_live
end H023.Frontier
