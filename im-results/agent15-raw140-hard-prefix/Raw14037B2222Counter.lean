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
      (boundary 4 false (S 5::X) (U 1 (p+2) ++ S 2::S 3::(U 2 m ++ T n ++ cword s))) := by
    exact ⟨_,by simpa only [C,U,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,List.append_assoc] using h0⟩
  have hh1 : Reach base _ _ := ⟨_,h1⟩
  have hh6 : Reach base _ _ := ⟨_,h6⟩
  have h := Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans hh0 hh1) h2) h3) h4) h5) hh6
  rw [two_shift] at h
  simpa only [C,U,List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append,List.append_assoc] using h

theorem iterate (p k m n : Nat) (s : CTail) (X : List Sym) :
    Reach base (C p k m n s X)
      (C (p+k) 0 (m+k) (n+(Raw14042Counter.turn k s).1) (Raw14042Counter.turn k s).2 X) := by
  induction k generalizing p m n s with
  | zero => simpa only [Nat.add_zero,Raw14042Counter.turn] using Reach.refl base (C p 0 m n s X)
  | succ k ih =>
    have h0 := pair p m n s (U 5 (2*k) ++ X)
    have h1 := ih (p+1) (m+1) (n+ccarry s) (next s)
    simp only [C,U,List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append,List.append_assoc] at h0
    have h0' : Reach base (C p (k+1) m n s X) (C (p+1) k (m+1) (n+ccarry s) (next s) X) := by
      simpa only [C,show 2*(k+1)=2*k+2 by omega,U,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,List.append_assoc] using h0
    simpa only [Raw14042Counter.turn,show p+1+k=p+(k+1) by omega,show m+1+k=m+(k+1) by omega,Nat.add_assoc] using Reach.trans h0' h1

def SConfig (p m : Nat) (X Y : List Sym) : Prim :=
  boundary 4 false X (U 1 p ++ S 5::(U 2 (m+2) ++ Y))

#print axioms pair
#print axioms iterate
end Raw14037B2222Counter
