import Raw14037G55Scan
import Raw14037GBank
import Raw14037BRight

namespace Raw14037G55Bridge
open BB6BlockFAR Raw140Orbit Raw140Double Raw14037G55Scan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

theorem bword_eq (n : Nat) : bword n = word (trips n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bword,trips,word_append,ih]; rfl

def r (s : Tail) : Nat :=
  match s with
  | .s62 => 1 | .s64 => 0 | .s6221 => 1
  | .s6421 => 1 | .s6405 => 0 | .s62542 => 2

def suffix (s : Tail) : List Sym :=
  match s with
  | .s62 => [] | .s64 => [S 2,S 2,S 1] | .s6221 => [S 2,S 1]
  | .s6421 => [S 0,S 5] | .s6405 => [S 2,S 5,S 4,S 2] | .s62542 => [S 6,S 2]

theorem flip (s : Tail) (X : List Sym) :
    Reach base (boundary 3 false (S 4::X) (S 6::tailWord s))
      (boundary 3 false (S 4::S 5::X) (S 4::(U 4 (r s) ++ suffix s))) := by
  cases s with
  | s62 => exact ⟨_,flip62 X⟩
  | s64 => exact ⟨_,flip64 X⟩
  | s6221 => exact ⟨_,flip6221 X⟩
  | s6421 => exact ⟨_,flip6421 X⟩
  | s6405 => exact ⟨_,flip6405 X⟩
  | s62542 => exact ⟨_,flip62542 X⟩

theorem tail_next (s : Tail) :
    S 6::(U 4 (r s) ++ suffix s) = word (trips (carry s)) ++ tailWord (rho s) := by
  cases s <;> rfl

/-- Uniform two-pass normalization for the previously unresolved 55 exit.
    One traversal reverses the carry word; the second restores it and
    increments its six-phase rank.  No unbounded concrete replay. -/
theorem normalize (w a n : Nat) (s : Tail) :
    Reach base
      (boundary 3 false (S 7::(U 3 (w+1) ++ [S 2]))
        (U 4 (a+2) ++ word (trips (n+1)) ++ tailWord s))
      (Raw14037BRight.B (w+a+13) (n+carry s) (rho s)) := by
  let Y := bword (n+1) ++ tailWord s
  let k := w+a+4
  have h0 : Reach base
      (boundary 3 false (S 7::(U 3 (w+1) ++ [S 2]))
        (U 4 (a+2) ++ word (trips (n+1)) ++ tailWord s))
      (boundary 3 false (S 4::U 5 (w+4)) (S 6::(U 4 a ++ Y))) := by
    exact ⟨_,by simpa only [Y,bword_eq,List.append_assoc] using seed w a Y⟩
  have h1 : Reach base (boundary 3 false (S 4::U 5 (w+4)) (S 6::(U 4 a ++ Y)))
      (boundary 3 false (S 4::U 5 k) (S 6::Y)) := by
    refine ⟨19*a,?_⟩
    simpa only [k,U,List.replicate_append_replicate,show a+(w+4)=w+a+4 by omega] using fours a (U 5 (w+4)) Y
  have h2 : Reach base (boundary 3 false (S 4::U 5 k) (S 6::Y))
      (boundary 3 false (S 4::(revword (n+1) ++ U 5 k)) (S 6::tailWord s)) :=
    ⟨_,triples (n+1) (U 5 k) (tailWord s)⟩
  have h3 := flip s (revword (n+1) ++ U 5 k)
  have h4 := backward n k (r s) (suffix s)
  rw [tail_next] at h4
  simp only [List.append_assoc] at h4
  have h5 : Reach base
      (boundary 3 false [] (U 4 (k+2) ++ (bword (n+1) ++ (word (trips (carry s)) ++ tailWord (rho s)))))
      (Raw14037BRight.B (w+a+13) (n+carry s) (rho s)) := by
    have he := eEven 1 (k+2) (word (trips (n+carry s)) ++ tailWord (rho s))
    simpa only [E,Raw14037BRight.B,bword_eq,trips,word_append,word,Raw140Double.triple,
      ite_true,ite_false,Bool.false_eq_true,trips_add,List.cons_append,List.append_assoc,List.nil_append,
      U,List.replicate_succ,List.replicate_zero,k,show w+a+4+2+4*1+3=w+a+13 by omega] using he
  exact Reach.trans h0 (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans ⟨_,h4⟩ h5))))

/-- Feed the entire 55 terminal into the ordinary B-right section. -/
theorem return55 (v w n : Nat) (s : Tail)
    (ht : turn v .s62 = (n+1,s)) :
    Reach base
      (Raw14037Counter.G (v+1) (U 3 (w+1) ++ [S 2]) [S 5,S 5])
      (Raw14037BRight.B (v+w+19) (n+carry s) (rho s)) := by
  have h0 := Raw14037GBank.convert55 v (U 3 (w+1) ++ [S 2])
  rw [ht] at h0
  have h1 := normalize w (v+6) n s
  have he : w+(v+6)+13=v+w+19 := by omega
  simpa only [he,List.append_assoc] using Reach.trans h0 h1

#print axioms return55
#print axioms normalize
end Raw14037G55Bridge
