import Raw14037B2222Exit
import Raw14037DEntry
import Raw14037DPhase
import Raw140VariantTransfer
namespace Raw14037B2222ExitBridge
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
open Raw14037B2222Exit Raw14042Counter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

theorem onesMany (j a : Nat) (Y : List Sym) :
    Reach base (boundary 3 false [] (U 4 a ++ S 0::(U 1 (2*j) ++ Y)))
      (boundary 3 false [] (U 4 (a+4*j) ++ S 0::Y)) := by
  induction j generalizing a with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,U,List.replicate_zero,List.nil_append] using Reach.refl base (boundary 3 false [] (U 4 a ++ S 0::Y))
  | succ j ih =>
    have h0 : Reach base (boundary 3 false [] (U 4 a ++ S 0::(U 1 (2*(j+1)) ++ Y)))
        (boundary 3 false [] (U 4 (a+4) ++ S 0::(U 1 (2*j) ++ Y))) := by
      exact ⟨_,by simpa only [show 2*(j+1)=2*j+2 by omega,U,List.replicate_succ,List.cons_append] using onesPair a (U 1 (2*j) ++ Y)⟩
    simpa only [show a+4+4*j=a+4*(j+1) by omega] using Reach.trans h0 (ih (a+4))

theorem twosMany (j a : Nat) (Y : List Sym) :
    Reach base (boundary 3 false [] (U 4 a ++ U 2 (2*j+1) ++ Y))
      (boundary 3 false [] (U 4 (a+4*j) ++ S 2::Y)) := by
  induction j generalizing a with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,U,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,List.append_assoc] using Reach.refl base (boundary 3 false [] (U 4 a ++ S 2::Y))
  | succ j ih =>
    have h0 : Reach base (boundary 3 false [] (U 4 a ++ U 2 (2*(j+1)+1) ++ Y))
        (boundary 3 false [] (U 4 (a+4) ++ U 2 (2*j+1) ++ Y)) := by
      exact ⟨_,by simpa only [show 2*(j+1)+1=2*j+3 by omega,U,List.replicate_succ,List.cons_append,List.append_assoc] using twosPair a (U 2 (2*j) ++ Y)⟩
    simpa only [show a+4+4*j=a+4*(j+1) by omega] using Reach.trans h0 (ih (a+4))

theorem evenBanks (p m : Nat) (Y : List Sym) :
    Reach base (boundary 4 false [] (U 1 (2*p+2) ++ S 5::(U 2 (2*m+2) ++ Y)))
      (boundary 3 false [] (U 4 (8+4*p+4*m) ++ S 2::Y)) := by
  let R := S 5::(U 2 (2*m+2) ++ Y)
  have h0 : Reach base (boundary 4 false [] (U 1 (2*p+2) ++ R))
      (boundary 3 false [] (U 4 3 ++ S 0::(U 1 (2*p) ++ R))) :=
    ⟨48,by simpa only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using depleted (U 1 (2*p) ++ R)⟩
  have h1 := onesMany p 3 R
  have h2 : Reach base (boundary 3 false [] (U 4 (3+4*p) ++ S 0::R))
      (boundary 3 false [] (U 4 (3+4*p+5) ++ U 2 (2*m+1) ++ Y)) := by
    exact ⟨_,by simpa only [R,U,List.replicate_succ,List.cons_append,List.append_assoc] using zeroFive (3+4*p) (U 2 (2*m) ++ Y)⟩
  have h3 := twosMany m (3+4*p+5) Y
  simpa only [R,show 3+4*p+5+4*m=8+4*p+4*m by omega] using Reach.trans h0 (Reach.trans h1 (Reach.trans h2 h3))

theorem oneToD (a : Nat) (Y : List Sym) :
    Reach M37 (boundary 3 false [] (U 4 a ++ S 2::S 3::S 2::S 2::Y))
      (boundary 3 false (U 6 (a+2) ++ [S 4]) (S 4::S 4::S 2::Y)) := by
  let X := U 6 (a+2) ++ [S 4]
  have h0 := openD a (S 2::S 3::S 2::S 2::Y)
  have h1 := stepR base 0 4 false (S 2) (S 1) 3 (U 3 a ++ [S 2]) (S 3::S 2::S 2::Y) (by rfl)
  have h2 := eToC a (S 1::S 3::S 2::S 2::Y)
  have h3 := stepR base 2 2 true (S 1) (S 6) 3 (U 6 (a+1) ++ [S 4]) (S 3::S 2::S 2::Y) (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,Bool.false_eq_true,ite_false,ite_true] at h0 h1 h2 h3
  have h : Reach base (boundary 3 false [] (U 4 a ++ S 2::S 3::S 2::S 2::Y))
      (boundary 2 true X (S 3::S 2::S 2::Y)) := ⟨_,join (join (join h0 h1) h2) h3⟩
  have h4 : Reach M37 (boundary 2 true X (S 3::S 2::S 2::Y))
      (boundary 4 true (S 0::X) (S 2::S 2::Y)) :=
    ⟨3,stepR M37 2 4 true (S 3) (S 0) 3 X (S 2::S 2::Y) (by rfl)⟩
  have h5 : Reach base (boundary 4 true (S 0::X) (S 2::S 2::Y))
      (boundary 3 false X (S 4::S 4::S 2::Y)) :=
    ⟨28,Raw14037DEntry.suffix X Y⟩
  exact Reach.trans (Reach.ext (fill_extends _ _) h) (Reach.trans h4 (Reach.ext (fill_extends _ _) h5))

theorem toH (p m n : Nat) (s : CTail) :
    Reach M37 (boundary 4 false [] (U 1 (2*p+2) ++ S 5::(U 2 (2*m+2) ++ T (n+1) ++ cword s)))
      (Raw14037DPhase.H 2 n s (U 6 (10+4*p+4*m) ++ [S 4])) := by
  have h0 := evenBanks p m (T (n+1) ++ cword s)
  have h1 := oneToD (8+4*p+4*m) (T n ++ cword s)
  have h0' : Reach base (boundary 4 false [] (U 1 (2*p+2) ++ S 5::(U 2 (2*m+2) ++ T (n+1) ++ cword s)))
      (boundary 3 false [] (U 4 (8+4*p+4*m) ++ S 2::S 3::S 2::S 2::(T n ++ cword s))) := by
    simpa only [T,List.cons_append,List.append_assoc] using h0
  have hm : Reach M37 _ _ := Reach.ext (M := M37) (fill_extends _ _) h0'
  have h : Reach M37 _ _ := Reach.trans hm h1
  simpa only [Raw14037DPhase.H,U,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,
    show 8+4*p+4*m+2=10+4*p+4*m by omega] using h

#print axioms evenBanks
#print axioms oneToD
#print axioms toH
end Raw14037B2222ExitBridge
