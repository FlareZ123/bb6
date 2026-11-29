import Raw14037HardPrefix
import Raw14037ReturnFrontCore
import Raw14037WordReturn

namespace Raw14037ReturnFront
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer
open Raw140Double (Reach)
open Raw140ERSweep Raw140ERSuffix Raw140ERExit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

def section2 (p n : Nat) : Prim :=
  boundary 1 false (U 1 2 ++ U 3 p ++ U 5 n) [S 2,S 1,S 5]

def section3 (p n : Nat) : Prim :=
  boundary 1 false (U 1 3 ++ U 3 p ++ U 5 n) [S 2,S 1,S 5]

theorem clean_half (p n : Nat) :
    Reach M37 (section2 p (n+6)) (section3 (p+8) n) := by
  exact ⟨132*p+1099, by
    simpa only [section2,section3,U,List.replicate_succ,List.replicate_zero,
      List.cons_append,List.append_assoc,List.append_nil,List.nil_append,
      show n+6=n+1+1+1+1+1+1 by omega] using
      Raw14037Section.section23 M37 (fill_extends _ _) p (U 5 n)⟩

theorem trip133_snoc (n : Nat) :
    trip133 (n+1) = trip133 n ++ [S 1,S 3,S 3] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change S 1::S 3::S 3::trip133 (n+1) = (S 1::S 3::S 3::trip133 n) ++ [S 1,S 3,S 3]
    rw [ih]
    rfl

theorem sym133_eq (n : Nat) : Raw140ERSuffixClosed.sym133 n = trip133 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Raw140ERSuffixClosed.sym133,ih,trip133_snoc]

theorem bank_eq (n : Nat) : Raw140VariantTransfer.bank n = trip133 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Raw140VariantTransfer.bank,ih,trip133_snoc]

theorem trip_eq (n : Nat) : trip n = trip115 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [trip,trip115,ih]

def u (n : Nat) : Nat := Raw140ERSuffixClosed.wraps n .t1155
def s (n : Nat) : Tail := Raw140ERSuffixClosed.rhoN n .t1155
def Y (n : Nat) : List Sym := trip115 (u n+extra (s n)) ++ tailWord (rho (s n))

/-- Uniform drain of the S3 bank, using the closed carry count and no concrete replay. -/
theorem drain (p n : Nat) :
    Reach M37 (section3 p (n+1))
      (boundary 4 true (S 1::(trip133 (u n) ++ S 1::U 3 (p+1+n))) (tailWord (s n))) := by
  have h := Raw14037EREntry.drainBank p n []
  rw [Raw140ERSuffixClosed.iterate_closed] at h
  simp only [oddword_append,Raw140ERSuffixClosed.oddword_trips133,
    Raw14037EREntry.oddword_bankWord,Raw140ERSuffixClosed.oddword_true,
    sym133_eq,List.append_assoc,List.append_nil,List.cons_append,merge] at h
  have hmerge : S 3 :: (U 3 p ++ U 3 n) = U 3 (p+1+n) := by
    rw [show p+1+n=(p+n)+1 by omega]
    simp only [U,List.replicate_append_replicate,List.replicate_succ]
  simp only [U] at hmerge
  simp only [U] at h
  rw [hmerge] at h
  simpa only [section3,u,s,U,List.replicate_succ,List.replicate_zero,List.cons_append,
    List.append_assoc,List.append_nil,List.nil_append] using h

/-- The rotated marker-separated bank is the input to a parity-dependent quadratic recurrence. -/
theorem rotate (p n : Nat) :
    Reach M37 (section3 p (n+1))
      (boundary 4 false (S 1::U 3 (p+1+n)) (S 1::Y n)) := by
  have h := Raw14037WordReturn.rotateSweep (u n) 0 (s n) (S 1::U 3 (p+1+n))
  have h' : Reach base
      (boundary 4 true (S 1::(trip133 (u n) ++ S 1::U 3 (p+1+n))) (tailWord (s n)))
      (boundary 4 false (S 1::U 3 (p+1+n)) (S 1::Y n)) := by
    simpa only [Y,U,List.replicate_zero,List.replicate_succ,List.nil_append,List.append_nil,List.cons_append] using h
  exact Reach.trans (drain p n) (Reach.ext (fill_extends _ _) h')

theorem even_front (p n m : Nat) (he : p+1+n = 2*m+2) :
    Reach M37 (section3 p (n+1))
      (Raw14037ReturnFrontCore.A (4*m+8) (Y n)) := by
  have h := rotate p n
  rw [he] at h
  exact Reach.trans h (Reach.ext (fill_extends _ _) ⟨_,Raw14037ReturnFrontCore.even m (Y n)⟩)

theorem odd_front (p n m : Nat) (he : p+1+n = 2*m+1) :
    Reach M37 (section3 p (n+1))
      (boundary 4 true (S 1::(U 3 (4*m+4) ++ [S 2])) (Y n)) := by
  have h := rotate p n
  rw [he] at h
  exact Reach.trans h (Reach.ext (fill_extends _ _) ⟨_,Raw14037ReturnFrontCore.odd m (Y n)⟩)

theorem even_transfer (p n m k : Nat)
    (he : p+1+n = 2*m+2) (hk : u n+extra (s n)=k+1) :
    Reach M37 (section3 p (n+1))
      (Raw14037SixBank.F k 1 (4*m+6) (rho (s n)) [S 2]) := by
  have h0 := even_front p n m he
  have h1 := transferMany37 k (U 3 (4*m+6) ++ [S 2]) (tailWord (rho (s n)))
  have h1' : Reach M37
      (Raw14037ReturnFrontCore.A (4*m+8) (Y n))
      (Raw14037SixBank.F k 1 (4*m+6) (rho (s n)) [S 2]) := by
    refine ⟨83+45*k,?_⟩
    simpa only [Raw14037ReturnFrontCore.A,Y,Raw14037SixBank.F,hk,trip_eq,trip115,bank_eq,
      U,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_assoc,List.nil_append,
      show 4*m+8=4*m+6+1+1 by omega] using h1
  exact Reach.trans h0 h1'

#print axioms clean_half
#print axioms drain
#print axioms rotate
#print axioms even_front
#print axioms odd_front
#print axioms even_transfer
end Raw14037ReturnFront
