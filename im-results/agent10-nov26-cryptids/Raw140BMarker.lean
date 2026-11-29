import Raw140SiblingBSeed
import Raw140ERSweep

namespace Raw140BMarker
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer Raw140SiblingBSeed
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

/-- The marker splits the odd bank into two independently growing runs. -/
def left (p q : Nat) (X : List Sym) : List Sym := U 3 (p+1) ++ S 1::(U 3 q ++ X)
def K (p q k n : Nat) (s : Tail) (X : List Sym) : Prim :=
  boundary 0 true (left p q (U 5 k ++ X)) (counter n s)

theorem start43 (X Y : List Sym) :
    run M43 9 (boundary 1 true X (S 6::S 4::S 4::Y)) =
      some (boundary 0 true (S 3::S 3::S 1::X) Y) :=
  Raw140Framed.execute_sound M43 true true 3 9
    ⟨1,true,[],[S 6,S 4,S 4]⟩ ⟨0,true,[S 3,S 3,S 1],[]⟩ X Y (by decide +kernel)

theorem start74 (X Y : List Sym) :
    run M74 11 (boundary 1 true X (S 6::S 4::S 4::Y)) =
      some (boundary 0 true (S 3::S 3::S 1::X) Y) :=
  Raw140Framed.execute_sound M74 true true 5 11
    ⟨1,true,[],[S 6,S 4,S 4]⟩ ⟨0,true,[S 3,S 3,S 1],[]⟩ X Y (by decide +kernel)

theorem collect (p q : Nat) (X Y : List Sym) :
    Reach base (boundary 0 true (left p q (S 5::X)) (S 6::Y))
      (boundary 4 true (S 1::S 1::(U 3 p ++ S 1::(U 3 (q+1) ++ X))) Y) := by
  let Z := U 3 q ++ S 5::X
  have h0 := stepR base 0 4 false (S 6) (S 5) 3 (left p q (S 5::X)) Y (by rfl)
  have h1 := sweepL base 4 (S 3) (S 1) 3 (p+1) (S 1::Z) (S 5::Y) (by rfl)
  have h2 := stepL base 4 3 true (S 1) (S 7) 3 Z (U 1 (p+1) ++ S 5::Y) (by rfl)
  have h3 := stepR base 3 4 false (S 1) (S 1) 1 (S 7::Z) (U 1 p ++ S 5::Y) (by rfl)
  have h4 := stepL base 4 4 true (S 7) (S 3) 1 Z (S 1::(U 1 p ++ S 5::Y)) (by rfl)
  have h5 := Raw140ERSweep.five (q+1) X (U 1 p ++ S 5::Y)
  have h6 := Raw140ERSweep.many p (S 1::(U 3 (q+1) ++ X)) (S 5::Y)
  have h7 := stepR base 4 4 true (S 5) (S 1) 7 (S 1::(U 3 p ++ S 1::(U 3 (q+1) ++ X))) Y (by rfl)
  simp only [left,Z,U,List.replicate_succ,List.cons_append,List.append_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  exact ⟨_,join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7⟩

theorem drop4 (p q : Nat) (X Y : List Sym) :
    Reach base (boundary 0 true (left p q (S 5::X)) (S 6::S 4::Y))
      (boundary 0 true (left (p+1) (q+1) X) (S 6::Y)) := by
  have h0 := collect p q X (S 4::Y)
  have h1 := Raw140Framed.execute_sound base true true 6 14
    ⟨4,true,[S 1,S 1],[S 4]⟩ ⟨0,true,[S 3,S 3],[S 6]⟩ (U 3 p ++ S 1::(U 3 (q+1) ++ X)) Y (by decide +kernel)
  simp only [left,U,List.replicate_succ,List.cons_append,List.append_assoc,Raw140Framed.prim,List.nil_append,ite_true] at h1 ⊢
  exact Reach.trans h0 ⟨_,h1⟩

private theorem enter (X R : List Sym) (hR : EvenStart R) :
    Reach base (boundary 4 true (S 1::S 1::X) (S 6::R))
      (boundary 2 true (S 4::S 5::S 1::X) R) := by
  rcases hR with ⟨Y,h|h⟩
  · subst R
    exact ⟨_,Raw140Framed.execute_sound base true true 5 9
      ⟨4,true,[S 1,S 1],[S 6,S 4]⟩ ⟨2,true,[S 4,S 5,S 1],[S 4]⟩ X Y (by decide +kernel)⟩
  · subst R
    exact ⟨_,Raw140Framed.execute_sound base true true 5 9
      ⟨4,true,[S 1,S 1],[S 6,S 6]⟩ ⟨2,true,[S 4,S 5,S 1],[S 6]⟩ X Y (by decide +kernel)⟩

theorem large (p q n : Nat) (s : Tail) (X : List Sym) :
    Reach base (boundary 0 true (left p q (S 5::X)) (S 6::S 6::S 4::S 4::counter n s))
      (boundary 0 true (left (p+4) (q+1) X) (counter (n+carry s) (rho s))) := by
  let Z := U 3 p ++ S 1::(U 3 (q+1) ++ X)
  let W := false::false::trips n
  let R := counter (n+carry s) (rho s)
  have h0 := collect p q X (S 6::word W ++ tailWord s)
  have h1 := enter Z (word W ++ tailWord s) (word_tail_even W s)
  have h2 := bounce W s (S 5::S 1::Z)
  have h3 := Raw140Framed.execute_sound base true true 7 21
    ⟨3,false,[S 5,S 5,S 1],[S 4,S 4]⟩ ⟨0,true,[S 3,S 3,S 3,S 3,S 3],[]⟩ Z R (by decide +kernel)
  simp only [W,word,trips_add,word_append,R,Z,List.cons_append,List.append_assoc,Raw140Framed.prim,List.nil_append,ite_true,Bool.false_eq_true,ite_false,counter] at h0 h1 h2 h3 ⊢
  have h := Reach.trans (Reach.trans (Reach.trans h0 h1) h2) ⟨_,h3⟩
  simpa only [left,U,List.replicate_succ,List.cons_append,List.append_assoc] using h

theorem advance (p q k n : Nat) (s : Tail) (X : List Sym) :
    Reach base (K p q (k+3) (n+2) s X) (K (p+6) (q+3) k (n+carry s) (rho s) X) := by
  let Y := counter n s
  have h0 := drop4 p q (S 5::S 5::(U 5 k ++ X)) (S 4::S 6::S 4::S 4::Y)
  have h1 := drop4 (p+1) (q+1) (S 5::(U 5 k ++ X)) (S 6::S 4::S 4::Y)
  have h2 := large (p+2) (q+2) n s (U 5 k ++ X)
  simpa only [K,Y,counter_succ,U,List.replicate_succ,List.cons_append,List.append_assoc,show p+2+4=p+6 by omega] using Reach.trans (Reach.trans h0 h1) h2

def tailOf (r : Nat) : Tail :=
  match r with
  | 0 => .s62 | 1 => .s64 | 2 => .s6221 | 3 => .s6421 | 4 => .s6405 | _ => .s62542

theorem tailOf_rank (s : Tail) : tailOf (rank s) = s := by cases s <;> rfl
theorem rank_tailOf (r : Nat) (h : r < 6) : rank (tailOf r) = r := by
  have h' : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem balance (n : Nat) (s : Tail) :
    6*(n+carry s)+rank (rho s)=6*(n+2)+rank s-11 := by
  cases s <;> simp [rank,carry,rho] <;> omega

theorem iterate (j p q n k : Nat) (s : Tail) (X : List Sym)
    (hz : j=0 ∨ 11*j<6*n+rank s) (hk : 3*j≤k) :
    Reach base (K p q k n s X)
      (K (p+6*j) (q+3*j) (k-3*j) ((6*n+rank s-11*j)/6)
        (tailOf ((6*n+rank s-11*j)%6)) X) := by
  induction j generalizing p q n k s with
  | zero =>
    have hr := rank_lt s
    have hq : (6*n+rank s)/6=n := by omega
    have hm : (6*n+rank s)%6=rank s := by omega
    simpa [hq,hm,tailOf_rank] using Reach.refl base (K p q k n s X)
  | succ j ih =>
    have hr := rank_lt s
    have hn : n-2+2=n := by omega
    have hk' : k-3+3=k := by omega
    have h0 := advance p q (k-3) (n-2) s X
    rw [hn,hk'] at h0
    have hbal := balance (n-2) s
    rw [hn] at hbal
    have h1 := ih (p+6) (q+3) (n-2+carry s) (k-3) (rho s) (by omega) (by omega)
    have hsum := Reach.trans h0 h1
    have he : 6*(n-2+carry s)+rank (rho s)-11*j=6*n+rank s-11*(j+1) := by omega
    simpa only [he,show p+6+6*j=p+6*(j+1) by omega,show q+3+3*j=q+3*(j+1) by omega,
      show k-3-3*j=k-3*(j+1) by omega] using hsum

def rounds (n : Nat) (s : Tail) : Nat := (6*n+rank s-1)/11

theorem drain (p q n k : Nat) (s : Tail) (X : List Sym)
    (hk : 3*rounds n s≤k) :
    ∃ n' s', n'<2 ∧ 6*n'+rank s'=6*n+rank s-11*rounds n s ∧
      Reach base (K p q k n s X)
        (K (p+6*rounds n s) (q+3*rounds n s) (k-3*rounds n s) n' s' X) := by
  have hz : rounds n s=0 ∨ 11*rounds n s<6*n+rank s := by unfold rounds; omega
  let z := 6*n+rank s-11*rounds n s
  have hlt : z<12 := by unfold z rounds; omega
  refine ⟨z/6,tailOf (z%6),by omega,?_,iterate (rounds n s) p q n k s X hz hk⟩
  rw [rank_tailOf _ (by omega)]
  omega

/-- The whole high-B phase, from a variant-sensitive seed to a low counter. -/
theorem high43 (p n : Nat) (s : Tail) (X : List Sym) (h : 3*rounds n s ≤ p) :
    ∃ n' s', n'<2 ∧ 6*n'+rank s'=6*n+rank s-11*rounds n s ∧
      Reach M43 (boundary 1 true (U 5 p ++ X) (counter (n+1) s))
        (K (1+6*rounds n s) (3*rounds n s) (p-3*rounds n s) n' s' X) := by
  obtain ⟨n',s',h0,h1,h2⟩ := drain 1 0 n p s X h
  refine ⟨n',s',h0,h1,?_⟩
  have h3 : Reach M43 (boundary 1 true (U 5 p ++ X) (counter (n+1) s)) (K 1 0 p n s X) :=
    ⟨_, start43 _ _⟩
  exact Reach.trans h3 (Reach.ext (fill_extends _ _) (by simpa only [Nat.zero_add] using h2))

theorem high74 (p n : Nat) (s : Tail) (X : List Sym) (h : 3*rounds n s ≤ p) :
    ∃ n' s', n'<2 ∧ 6*n'+rank s'=6*n+rank s-11*rounds n s ∧
      Reach M74 (boundary 1 true (U 5 p ++ X) (counter (n+1) s))
        (K (1+6*rounds n s) (3*rounds n s) (p-3*rounds n s) n' s' X) := by
  obtain ⟨n',s',h0,h1,h2⟩ := drain 1 0 n p s X h
  refine ⟨n',s',h0,h1,?_⟩
  have h3 : Reach M74 (boundary 1 true (U 5 p ++ X) (counter (n+1) s)) (K 1 0 p n s X) :=
    ⟨_, start74 _ _⟩
  exact Reach.trans h3 (Reach.ext (fill_extends _ _) (by simpa only [Nat.zero_add] using h2))

#print axioms high43
#print axioms high74
#print axioms drain
#print axioms start43
#print axioms start74
#print axioms collect
#print axioms advance
end Raw140BMarker
