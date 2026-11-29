import Raw140ERExit
import Raw140VariantTransfer

namespace Raw140DoubleOnes
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140ERSweep Raw140ERSuffix Raw140ERExit Raw140ERSuffixLocal
open Raw140Double (Reach)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

-- Collect two homogeneous runs separated by 5s. Both contexts are arbitrary.
theorem collect (a b : Nat) (X Y : List Sym) :
    run base (19*a+19*b+15)
      (boundary 4 false (S 5::X) (U 1 a ++ S 5::(U 1 b ++ S 5::Y))) =
    some (boundary 4 true (S 1::S 1::(U 3 b ++ S 1::(U 3 a ++ X))) Y) := by
  have h0 := stepL base 4 4 true (S 5) (S 1) 1 X (U 1 a ++ S 5::(U 1 b ++ S 5::Y)) (by rfl)
  have h1 := many a X (S 5::(U 1 b ++ S 5::Y))
  have h2 := stepR base 4 4 true (S 5) (S 1) 7 (S 1::(U 3 a ++ X)) (U 1 b ++ S 5::Y) (by rfl)
  have h3 := many b (S 1::(U 3 a ++ X)) (S 5::Y)
  have h4 := stepR base 4 4 true (S 5) (S 1) 7 (S 1::(U 3 b ++ S 1::(U 3 a ++ X))) Y (by rfl)
  have h := join (join (join (join h0 h1) h2) h3) h4
  simpa only [ite_true,show 1+19*a+7+19*b+7=19*a+19*b+15 by omega] using h

-- The following pump is the unrestricted right-frame version of Raw140ERExit.pump,
-- as used in Raw14037DOdd.pumpAny.
theorem pumpAny (n : Nat) (X Y : List Sym) :
    run base (21*n) (boundary 4 true (S 3::S 3::S 3::(trip133 n ++ X)) (S 1::Y)) =
    some (boundary 4 true (S 3::S 3::S 3::X) (S 1::(trip115 n ++ Y))) := by
  induction n generalizing Y with
  | zero => simp [trip133,trip115,run]
  | succ n ih =>
    have h0 := tripLoop (trip133 n ++ X) Y
    have h1 := ih (S 1::S 1::S 5::Y)
    simpa only [trip133,trip115_snoc,List.cons_append,List.append_assoc,List.nil_append,
      show (7+3*3+3+1+1)+21*n=21*(n+1) by omega] using join h0 h1

private theorem trip_eq (n : Nat) : Raw140VariantTransfer.trip n = trip115 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Raw140VariantTransfer.trip,trip115,ih]
private theorem trip133_snoc (n : Nat) : trip133 (n+1) = trip133 n ++ [S 1,S 3,S 3] := by
  induction n with
  | zero => rfl
  | succ n ih => change S 1::S 3::S 3::trip133 (n+1) = (S 1::S 3::S 3::trip133 n) ++ [S 1,S 3,S 3]
                 simp only [List.cons_append,ih]
private theorem bank_eq (n : Nat) : Raw140VariantTransfer.bank n = trip133 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Raw140VariantTransfer.bank,ih,trip133_snoc]

theorem consumeTrips (n : Nat) (X Y : List Sym) :
    run base (45*n) (boundary 4 true (S 1::X) (trip115 n ++ Y)) =
    some (boundary 4 true (S 1::(trip133 n ++ X)) Y) := by
  simpa only [trip_eq,bank_eq] using
    Raw140VariantTransfer.erMany base (fun _ _ _ h => h) n X Y

-- Specialized Raw14037WordReturn.prepSweep with zero trailing 3-run.
theorem prepSweep (j n : Nat) (X Y : List Sym) :
    Reach base (boundary 4 false (U 3 (j+1) ++ trip133 n ++ X) Y)
      (boundary 4 false X (S 1::(trip115 n ++ U 1 j ++ Y))) := by
  cases n with
  | zero =>
    have h := sweepL base 4 (S 3) (S 1) 3 (j+1) X Y (by rfl)
    exact ⟨_,by simpa only [trip133,trip115,List.append_nil,List.nil_append,List.append_assoc,U,List.replicate_succ,List.cons_append] using h⟩
  | succ n =>
    have h0 := prepareCarry j (S 3::S 3::(trip133 n ++ X)) Y
    have h1 := pumpAny n X (U 1 j ++ Y)
    have h2 := stepR base 4 4 false (S 1) (S 5) 7 (S 3::S 3::S 3::X) (trip115 n ++ U 1 j ++ Y) (by rfl)
    have h3 := sweepL base 4 (S 3) (S 1) 3 3 X (S 5::(trip115 n ++ U 1 j ++ Y)) (by rfl)
    simp only [U,List.replicate_succ,List.cons_append,trip133,List.append_assoc,Bool.false_eq_true,ite_false,ite_true] at h0 h1 h2 h3
    have h := Reach.trans (Reach.trans (Reach.trans ⟨_,h0⟩ ⟨_,h1⟩) ⟨_,h2⟩) ⟨_,h3⟩
    simpa only [U,List.replicate_succ,List.cons_append,trip133,trip115,List.append_assoc,rep_cons,List.replicate_zero,List.nil_append] using h

theorem cross (a : Nat) (X Y : List Sym) :
    run base (12+3*(a+1)) (boundary 4 false (S 1::(U 3 a ++ X)) (S 1::Y)) =
      some (boundary 4 false X (U 1 (a+1) ++ S 5::Y)) := by
  have h0 := stepL base 4 3 true (S 1) (S 7) 3 (U 3 a ++ X) (S 1::Y) (by rfl)
  have h1 := stepR base 3 4 false (S 1) (S 1) 1 (S 7::(U 3 a ++ X)) Y (by rfl)
  have h2 := stepL base 4 4 true (S 7) (S 3) 1 (U 3 a ++ X) (S 1::Y) (by rfl)
  have h3 := stepR base 4 4 false (S 1) (S 5) 7 (S 3::(U 3 a ++ X)) Y (by rfl)
  have h4 := sweepL base 4 (S 3) (S 1) 3 (a+1) X (S 5::Y) (by rfl)
  simpa only [U,List.replicate_succ,List.cons_append,Nat.mul_comm 3 (a+1),show 3+1+1+7=12 by decide] using
    join (join (join (join h0 h1) h2) h3) h4

-- Convert the triplet bank back, retaining both separated ones runs.
theorem exit (j n a b : Nat) (X Y : List Sym) :
    Reach base (boundary 4 false (U 3 (j+1) ++ trip133 n ++ S 1::(U 3 b ++ S 1::(U 3 a ++ X))) Y)
      (boundary 4 false X (U 1 (a+1) ++ S 5::(U 1 b ++ S 5::(trip115 n ++ U 1 j ++ Y)))) := by
  have h0 := prepSweep j n (S 1::(U 3 b ++ S 1::(U 3 a ++ X))) Y
  have h1 := cross b (S 1::(U 3 a ++ X)) (trip115 n ++ U 1 j ++ Y)
  have h2 := cross a X (U 1 b ++ S 5::(trip115 n ++ U 1 j ++ Y))
  simp only [U,List.replicate_succ,List.cons_append] at h0 h1 h2 ⊢
  exact Reach.trans (Reach.trans h0 ⟨_,h1⟩) ⟨_,h2⟩

def T (a b n : Nat) (s : Tail) : List Sym := U 1 a ++ S 5::(U 1 b ++ S 5::(trip115 n ++ tailWord s))
def K (k a b n : Nat) (s : Tail) (X : List Sym) : Prim := boundary 4 false (U 5 k ++ X) (T a b n s)

theorem advance (a b n : Nat) (s : Tail) (X : List Sym) :
    Reach base (K 1 a b n s X) (K 0 (a+1) b (n+extra s) (rho s) X) := by
  let Z := S 1::(U 3 b ++ S 1::(U 3 a ++ X))
  have h0 := collect a b X (trip115 n ++ tailWord s)
  have h1 := consumeTrips n Z (tailWord s)
  have h := Reach.trans (⟨_,h0⟩ : Reach base (K 1 a b n s X) (boundary 4 true (S 1::Z) (trip115 n ++ tailWord s))) ⟨_,h1⟩
  cases s with
  | t542 =>
    have h2 := prep542 (trip133 n ++ Z)
    have h3 := exit 1 n a b X [S 5,S 2]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h3
    simpa only [K,T,extra,rho,tailWord,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,Nat.add_zero,List.append_assoc] using Reach.trans (Reach.trans h ⟨_,h2⟩) h3
  | t152 =>
    have h2 := prep152 (trip133 n ++ Z)
    have h3 := exit 1 n a b X [S 1,S 2,S 1]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h3
    simpa only [K,T,extra,rho,tailWord,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,Nat.add_zero,List.append_assoc] using Reach.trans (Reach.trans h ⟨_,h2⟩) h3
  | t1121 =>
    have h2 := prep1121 (trip133 n ++ Z)
    have h3 := exit 0 n a b X [S 5,S 2,S 1,S 5]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h3
    simpa only [K,T,extra,rho,tailWord,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,Nat.add_zero,List.append_assoc] using Reach.trans (Reach.trans h ⟨_,h2⟩) h3
  | t5215 =>
    have h2 := prep5215 (trip133 n ++ Z)
    have h3 := exit 0 n a b X [S 1,S 1,S 5,S 5]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h3
    simpa only [K,T,extra,rho,tailWord,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,Nat.add_zero,List.append_assoc] using Reach.trans (Reach.trans h ⟨_,h2⟩) h3
  | t1155 =>
    have h2 := prep1155 (trip133 n ++ Z)
    have h3 := exit 2 n a b X [S 5,S 1,S 1]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h3
    simpa only [K,T,extra,rho,tailWord,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,Nat.add_zero,List.append_assoc] using Reach.trans (Reach.trans h ⟨_,h2⟩) h3
  | t11511 =>
    have h2 := prep11511 (trip133 n ++ Z)
    have h3 := exit 2 n a b X [S 5,S 5,S 4,S 2]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h3
    have h4 := Reach.trans (Reach.trans h ⟨_,h2⟩) h3
    simpa only [K,T,extra,rho,tailWord,trip115_snoc,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_assoc,List.nil_append] using h4

def iterate : Nat → Nat → Tail → Nat × Tail
  | 0,n,s => (n,s)
  | k+1,n,s => iterate k (n+extra s) (rho s)

theorem drain (k a b n : Nat) (s : Tail) (X : List Sym) :
    Reach base (K k a b n s X) (K 0 (a+k) b (iterate k n s).1 (iterate k n s).2 X) := by
  induction k generalizing a n s with
  | zero => simpa [iterate,K,U] using Reach.refl base (K 0 a b n s X)
  | succ k ih =>
    have h0 := advance a b n s (U 5 k ++ X)
    have h1 := ih (a+1) (n+extra s) (rho s)
    have h0' : Reach base (K (k+1) a b n s X) (K k (a+1) b (n+extra s) (rho s) X) := by
      have hnil : U 5 0 = [] := rfl
      have hone : U 5 1 = [S 5] := rfl
      simp only [K,hnil,hone,List.nil_append,List.cons_append] at h0
      simpa only [K,U,List.replicate_succ,List.cons_append] using h0
    simpa only [iterate,show a+1+k=a+(k+1) by omega] using Reach.trans h0' h1

#print axioms collect
#print axioms advance
#print axioms drain
end Raw140DoubleOnes
