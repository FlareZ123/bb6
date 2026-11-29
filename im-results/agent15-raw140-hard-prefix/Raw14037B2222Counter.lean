import Raw14037B2222Local
import Raw14037B2222Seed
import Raw14042Counter
namespace Raw14037B2222Counter
open BB6BlockFAR Raw140Orbit Raw140Double Raw14042Counter
open Raw14037B2222Local
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

def C (p k m n : Nat) (s : CTail) (X : List Sym) : Prim :=
  boundary 4 false (U 5 (2*k) ++ X)
    (U 1 p ++ S 5::(U 2 (m+2) ++ T n ++ cword s))

theorem pair (p m n : Nat) (s : CTail) (X : List Sym) :
    Reach base (C p 1 m n s X) (C (p+1) 0 (m+1) (n+ccarry s) (next s) X) := by
  let Y := T n ++ cword s
  let Z := S 5::(U 3 (p+2) ++ X)
  have h0 := first p (S 5::X) (U 2 m ++ Y)
  have h1 := secondEnter (p+2) X (U 2 m ++ Y)
  have h2 := scanTwo m Z Y
  have h3 := scanTrip n (U 6 m ++ Z) (cword s)
  have h4 := prep s (B n ++ U 6 m ++ Z)
  have h5 := backAll n m Z s
  have h6 := secondFinish (p+1) X (U 2 m ++ S 2::S 2::(T (n+ccarry s) ++ cword (next s)))
  simp only [Y,Z,List.append_assoc] at h0 h1 h2 h3 h4 h5 h6
  have hh0 : Reach base (C p 1 m n s X)
      (boundary 4 false (S 5::X) (U 1 (p+2) ++ S 2::S 3::(U 2 m ++ (T n ++ cword s)))) := by
    exact ⟨_,by simpa only [C,Nat.mul_zero,U,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,List.append_assoc] using h0⟩
  have hh1 : Reach base _ _ := ⟨_,h1⟩
  have hh6 : Reach base _ _ := ⟨_,h6⟩
  have h := Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans hh0 hh1) h2) h3) h4) h5) hh6
  rw [two_shift] at h
  simpa only [C,Nat.mul_zero,U,List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append,List.append_assoc] using h

theorem iterate (p k m n : Nat) (s : CTail) (X : List Sym) :
    Reach base (C p k m n s X)
      (C (p+k) 0 (m+k) (n+(Raw14042Counter.turn k s).1) (Raw14042Counter.turn k s).2 X) := by
  induction k generalizing p m n s with
  | zero => simpa only [Nat.add_zero,Raw14042Counter.turn] using Reach.refl base (C p 0 m n s X)
  | succ k ih =>
    have h0 := pair p m n s (U 5 (2*k) ++ X)
    have h1 := ih (p+1) (m+1) (n+ccarry s) (next s)
    simp only [C,Nat.mul_zero,U,List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append,List.append_assoc] at h0
    have h0' : Reach base (C p (k+1) m n s X) (C (p+1) k (m+1) (n+ccarry s) (next s) X) := by
      simpa only [C,show 2*(k+1)=2*k+2 by omega,Nat.mul_zero,U,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,List.append_assoc] using h0
    simpa only [Raw14042Counter.turn,show p+1+k=p+(k+1) by omega,show m+1+k=m+(k+1) by omega,Nat.add_assoc] using Reach.trans h0' h1

def SConfig (p m : Nat) (X Y : List Sym) : Prim :=
  boundary 4 false X (U 1 p ++ S 5::(U 2 (m+2) ++ Y))

/-- The transient tail step uses the same two homogeneous sweeps. -/
theorem seedPair (p m a : Nat) (X Y Y' : List Sym)
    (hp : ∀ Z, Reach base (boundary 4 true (S 2::Z) (S 3::Y))
      (boundary 1 false Z (S 2::(U 2 a ++ Y')))) :
    Reach base (SConfig p m (S 5::S 5::X) Y)
      (SConfig (p+1) (m+a) X Y') := by
  let Z := S 5::(U 3 (p+2) ++ X)
  have h0 := first p (S 5::X) (U 2 m ++ Y)
  have h1 := secondEnter (p+2) X (U 2 m ++ Y)
  have h2 := scanTwo m Z Y
  have h3 := hp (U 6 m ++ Z)
  have h4 := sweepL base 1 (S 6) (S 2) 3 m Z (S 2::(U 2 a ++ Y')) (by rfl)
  have h5 := secondFinish (p+1) X (U 2 m ++ S 2::(U 2 a ++ Y'))
  simp only [Z,List.append_assoc,Bool.false_eq_true,ite_false,ite_true] at h0 h1 h2 h3 h4 h5
  have hh0 : Reach base (SConfig p m (S 5::S 5::X) Y)
      (boundary 4 false (S 5::X) (U 1 (p+2) ++ S 2::S 3::(U 2 m ++ Y))) := by
    exact ⟨_,by simpa only [SConfig,U,List.replicate_succ,List.cons_append,List.append_assoc] using h0⟩
  have hh1 : Reach base _ _ := ⟨_,h1⟩
  have hh4 : Reach base _ _ := ⟨_,h4⟩
  have hh5 : Reach base _ _ := ⟨_,h5⟩
  have h := Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans hh0 hh1) h2) h3) hh4) hh5
  have he : S 2::(U 2 m ++ S 2::(U 2 a ++ Y')) = U 2 (m+a+2) ++ Y' := by
    rw [rep_cons]
    simp only [U,List.replicate_succ,List.cons_append]
    rw [merge]
  simpa only [SConfig,he] using h

/-- Ten left-bank symbols suffice to enter the periodic six-tail regime. -/
theorem seedCounter (p : Nat) (X : List Sym) :
    Reach base (SConfig p 2 (U 5 10 ++ X) [])
      (SConfig (p+5) 8 X (cword .c31)) := by
  have h0 := seedPair p 2 0 (U 5 8 ++ X) [] [S 1,S 5] (fun Z => ⟨_,Raw14037B2222Seed.empty Z⟩)
  have h1 := seedPair (p+1) 2 2 (U 5 6 ++ X) [S 1,S 5] [S 5] (fun Z => ⟨_,Raw14037B2222Seed.t15 Z⟩)
  have h2 := seedPair (p+2) 4 1 (U 5 4 ++ X) [S 5] [S 4,S 2] (fun Z => ⟨_,Raw14037B2222Seed.t5 Z⟩)
  have h3 := seedPair (p+3) 5 0 (U 5 2 ++ X) [S 4,S 2] [S 5,S 2,S 2,S 1] (fun Z => ⟨_,Raw14037B2222Seed.t42 Z⟩)
  have h4 := seedPair (p+4) 5 3 X [S 5,S 2,S 2,S 1] (cword .c31) (fun Z => ⟨_,Raw14037B2222Seed.t5221 Z⟩)
  exact Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 h4)))

#print axioms seedCounter
#print axioms pair
#print axioms iterate
end Raw14037B2222Counter
