import Raw14042Counter
import Raw140DoubleOnes
import Raw140Framed

namespace Raw140ACWord
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer
open Raw140Double (Reach)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

/-- Arbitrary word in the 2/3 alphabet, stored in forward order. -/
def word : List Bool → List Sym
  | [] => []
  | b::W => (if b then S 3 else S 2)::word W

def bank : List Bool → List Sym
  | [] => []
  | b::W => bank W ++ [if b then S 2 else S 6]

theorem word_append (W V : List Bool) : word (W++V)=word W++word V := by
  induction W with
  | nil => rfl
  | cons b W ih => simp only [word,List.cons_append,ih]

theorem word_two (n : Nat) : word (List.replicate n false)=U 2 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [word,U,List.replicate_succ,ih,Bool.false_eq_true,ite_false]

theorem forward3 (X Y : List Sym) :
    run base 7 (boundary 4 true (S 2::X) (S 3::S 3::Y)) =
      some (boundary 4 true (S 2::S 2::X) (S 3::Y)) := by
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 3 7
      ⟨4,true,[S 2],[S 3,S 3]⟩ ⟨4,true,[S 2,S 2],[S 3]⟩ X Y (by decide +kernel)

theorem back2 (X Y : List Sym) :
    run base 15 (boundary 1 false (S 2::X) (S 2::S 2::Y)) =
      some (boundary 1 false X (S 2::S 2::S 3::Y)) := by
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 5 15
      ⟨1,false,[S 2],[S 2,S 2]⟩ ⟨1,false,[],[S 2,S 2,S 3]⟩ X Y (by decide +kernel)

theorem scan (W : List Bool) (X Y : List Sym) :
    Reach base (boundary 4 true (S 2::X) (S 3::(word W++Y)))
      (boundary 4 true (S 2::(bank W++X)) (S 3::Y)) := by
  induction W generalizing X with
  | nil => exact Reach.refl base _
  | cons b W ih =>
    cases b
    · have h0 := Raw14042CounterLocal.forwardOne X (word W++Y)
      have h1 := ih (S 6::X)
      simpa only [word,bank,Bool.false_eq_true,ite_false,List.cons_append,List.append_assoc,List.nil_append,Raw140VariantTransfer.Mbase] using
        Reach.trans ⟨_,h0⟩ h1
    · have h0 := forward3 X (word W++Y)
      have h1 := ih (S 2::X)
      simpa only [word,bank,ite_true,List.cons_append,List.append_assoc,List.nil_append] using
        Reach.trans ⟨_,h0⟩ h1

theorem back (W : List Bool) (X Y : List Sym) :
    Reach base (boundary 1 false (bank W++X) (S 2::S 2::Y))
      (boundary 1 false X (S 2::S 2::(word W++Y))) := by
  induction W generalizing X Y with
  | nil => exact Reach.refl base _
  | cons b W ih =>
    cases b
    · have h0 := ih (S 6::X) Y
      have h1 := stepL base 1 1 false (S 6) (S 2) 3 X (S 2::S 2::(word W++Y)) (by rfl)
      simpa only [word,bank,Bool.false_eq_true,ite_false,List.cons_append,List.append_assoc,List.nil_append,Raw140VariantTransfer.Mbase] using
        Reach.trans h0 ⟨_,h1⟩
    · have h0 := ih (S 2::X) Y
      have h1 := back2 X (word W++Y)
      simpa only [word,bank,ite_true,List.cons_append,List.append_assoc,List.nil_append] using
        Reach.trans h0 ⟨_,h1⟩

/-- A suffix transduction is valid with every possible left context. -/
def Prepared (Y Z : List Sym) : Prop := ∀ X : List Sym,
  Reach base (boundary 4 true (S 2::X) (S 3::Y))
    (boundary 1 false X (S 2::S 2::Z))

def K (k : Nat) (W : List Bool) (Y : List Sym) : Prim :=
  boundary 4 true (S 2::S 7::(U 3 k ++ [S 2])) (S 3::(word W++Y))

/-- Transport any suffix transduction through any mixed 2/3 word and consume a bank block. -/
theorem stepWord (k : Nat) (W : List Bool) {Y Z : List Sym} (h : Prepared Y Z) :
    Reach base (K (k+1) W Y) (K k (false::W) Z) := by
  let X := S 7::S 3::(U 3 k ++ [S 2])
  have h0 := scan W X Y
  have h1 := h (bank W++X)
  have h2 := back W X Z
  have h3 := Raw14042CounterLocal.finishStep (U 3 k ++ [S 2]) (word W++Z)
  have h4 := Reach.trans (Reach.trans (Reach.trans h0 h1) h2) ⟨_,h3⟩
  simpa only [K,X,U,List.replicate_succ,List.cons_append,word,Bool.false_eq_true,ite_false] using h4

/-- Consume a single 1 from the unconverted A suffix, without any lookahead. -/
theorem prepOne (Y : List Sym) : Prepared (S 1::Y) (S 2::Y) := by
  intro X
  refine ⟨32,?_⟩
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 10 32
      ⟨4,true,[S 2],[S 3,S 1]⟩ ⟨1,false,[],[S 2,S 2,S 2]⟩ X Y (by decide +kernel)

theorem shiftWord (k : Nat) (W V : List Bool) (Y : List Sym) :
    K k W (word V++Y) = K k (W++V) Y := by
  simp only [K,word_append,List.append_assoc]

theorem oneStep (k : Nat) (W : List Bool) (Y : List Sym) :
    Reach base (K (k+1) W (S 1::Y)) (K k (false::W++[false]) Y) := by
  have h := stepWord k W (prepOne Y)
  have e := shiftWord k (false::W) [false] Y
  exact e ▸ h

/-- Six-state C-tail rotations also operate on arbitrary mixed prefix words. -/
theorem prepC (s : Raw14042Counter.CTail) :
    Prepared (Raw14042Counter.cword s)
      (Raw14042Counter.T (Raw14042Counter.ccarry s) ++ Raw14042Counter.cword (Raw14042Counter.next s)) :=
  Raw14042Counter.prep s

/-- Reuse the existing triplet transfer and the six suffix returns. -/
theorem bounceTrips (n : Nat) (s : Raw140ERSuffix.Tail) (X : List Sym) :
    Reach base (boundary 4 true (S 1::X) (Raw140ERExit.trip115 n ++ Raw140ERSuffix.tailWord s))
      (boundary 4 false X (S 1::(Raw140ERExit.trip115 (n+Raw140ERExit.extra s) ++ Raw140ERSuffix.tailWord (Raw140ERSuffix.rho s)))) := by
  have h0 := Raw140DoubleOnes.consumeTrips n X (Raw140ERSuffix.tailWord s)
  cases s with
  | t542 =>
    have h1 := Raw140ERSuffixLocal.prep542 (Raw140ERExit.trip133 n++X)
    have h2 := Raw140DoubleOnes.prepSweep 1 n X [S 5,S 2]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h2
    simpa only [Raw140ERSuffix.tailWord,Raw140ERSuffix.rho,Raw140ERExit.extra,Nat.add_zero] using Reach.trans (Reach.trans ⟨_,h0⟩ ⟨_,h1⟩) h2
  | t152 =>
    have h1 := Raw140ERSuffixLocal.prep152 (Raw140ERExit.trip133 n++X)
    have h2 := Raw140DoubleOnes.prepSweep 1 n X [S 1,S 2,S 1]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h2
    simpa only [Raw140ERSuffix.tailWord,Raw140ERSuffix.rho,Raw140ERExit.extra,Nat.add_zero] using Reach.trans (Reach.trans ⟨_,h0⟩ ⟨_,h1⟩) h2
  | t1121 =>
    have h1 := Raw140ERSuffixLocal.prep1121 (Raw140ERExit.trip133 n++X)
    have h2 := Raw140DoubleOnes.prepSweep 0 n X [S 5,S 2,S 1,S 5]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h2
    simpa only [Raw140ERSuffix.tailWord,Raw140ERSuffix.rho,Raw140ERExit.extra,Nat.add_zero] using Reach.trans (Reach.trans ⟨_,h0⟩ ⟨_,h1⟩) h2
  | t5215 =>
    have h1 := Raw140ERSuffixLocal.prep5215 (Raw140ERExit.trip133 n++X)
    have h2 := Raw140DoubleOnes.prepSweep 0 n X [S 1,S 1,S 5,S 5]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h2
    simpa only [Raw140ERSuffix.tailWord,Raw140ERSuffix.rho,Raw140ERExit.extra,Nat.add_zero] using Reach.trans (Reach.trans ⟨_,h0⟩ ⟨_,h1⟩) h2
  | t1155 =>
    have h1 := Raw140ERSuffixLocal.prep1155 (Raw140ERExit.trip133 n++X)
    have h2 := Raw140DoubleOnes.prepSweep 2 n X [S 5,S 1,S 1]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h2
    simpa only [Raw140ERSuffix.tailWord,Raw140ERSuffix.rho,Raw140ERExit.extra,Nat.add_zero] using Reach.trans (Reach.trans ⟨_,h0⟩ ⟨_,h1⟩) h2
  | t11511 =>
    have h1 := Raw140ERSuffixLocal.prep11511 (Raw140ERExit.trip133 n++X)
    have h2 := Raw140DoubleOnes.prepSweep 2 n X [S 5,S 5,S 4,S 2]
    simp only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h2
    simpa only [Raw140ERSuffix.tailWord,Raw140ERSuffix.rho,Raw140ERExit.extra,Raw140ERExit.trip115_snoc,List.cons_append,List.append_assoc,List.nil_append] using Reach.trans (Reach.trans ⟨_,h0⟩ ⟨_,h1⟩) h2

/-- A separator followed by at least one complete 115 token triggers a tail rotation
    and converts the next complete token into four 2s. -/
theorem prepFive (n : Nat) (s : Raw140ERSuffix.Tail) :
    Prepared (S 5::(Raw140ERExit.trip115 (n+1) ++ Raw140ERSuffix.tailWord s))
      (U 2 4 ++ Raw140ERExit.trip115 (n+Raw140ERExit.extra s) ++ Raw140ERSuffix.tailWord (Raw140ERSuffix.rho s)) := by
  intro X
  let Y := Raw140ERExit.trip115 (n+1) ++ Raw140ERSuffix.tailWord s
  let Z := Raw140ERExit.trip115 (n+Raw140ERExit.extra s) ++ Raw140ERSuffix.tailWord (Raw140ERSuffix.rho s)
  have h0 := Raw140Framed.execute_sound base true true 4 14
    ⟨4,true,[S 2],[S 3,S 5]⟩ ⟨4,true,[S 1,S 2,S 2],[]⟩ X Y (by decide +kernel)
  have h1 := bounceTrips (n+1) s (S 2::S 2::X)
  have h2 := Raw140Framed.execute_sound base true true 12 36
    ⟨4,false,[S 2,S 2],[S 1,S 1,S 1,S 5]⟩ ⟨1,false,[],[S 2,S 2,S 2,S 2,S 2,S 2]⟩ X Z (by decide +kernel)
  simp only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append,Y,Z] at h0 h2
  have h1' : Reach base (boundary 4 true (S 1::S 2::S 2::X) Y)
      (boundary 4 false (S 2::S 2::X) (S 1::S 1::S 1::S 5::Z)) := by
    simpa only [Y,Z,show n+1+Raw140ERExit.extra s=(n+Raw140ERExit.extra s)+1 by omega,Raw140ERExit.trip115,List.cons_append] using h1
  have h := Reach.trans (Reach.trans ⟨_,h0⟩ h1') ⟨_,h2⟩
  simpa only [Y,Z,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] using h

theorem fiveStep (k n : Nat) (W : List Bool) (s : Raw140ERSuffix.Tail) :
    Reach base (K (k+1) W (S 5::(Raw140ERExit.trip115 (n+1) ++ Raw140ERSuffix.tailWord s)))
      (K k (false::W++List.replicate 4 false) (Raw140ERExit.trip115 (n+Raw140ERExit.extra s) ++ Raw140ERSuffix.tailWord (Raw140ERSuffix.rho s))) := by
  have h := stepWord k W (prepFive n s)
  have e := shiftWord k (false::W) (List.replicate 4 false) (Raw140ERExit.trip115 (n+Raw140ERExit.extra s) ++ Raw140ERSuffix.tailWord (Raw140ERSuffix.rho s))
  rw [word_two] at e
  exact e ▸ (by simpa only [List.append_assoc] using h)

theorem pairA (k n : Nat) (W : List Bool) (s : Raw140ERSuffix.Tail) :
    Reach base (K (k+3) W (Raw140ERExit.trip115 (n+2) ++ Raw140ERSuffix.tailWord s))
      (K k (false::false::false::(W++[false,false,false,false,false,false]))
        (Raw140ERExit.trip115 (n+Raw140ERExit.extra s) ++ Raw140ERSuffix.tailWord (Raw140ERSuffix.rho s))) := by
  have h0 := oneStep (k+2) W (S 1::S 5::(Raw140ERExit.trip115 (n+1) ++ Raw140ERSuffix.tailWord s))
  have h1 := oneStep (k+1) (false::W++[false]) (S 5::(Raw140ERExit.trip115 (n+1) ++ Raw140ERSuffix.tailWord s))
  have h2 := fiveStep k n (false::(false::W++[false])++[false]) s
  have h := Reach.trans (Reach.trans h0 h1) h2
  simpa only [Raw140ERExit.trip115,List.cons_append,List.append_assoc,List.nil_append,List.replicate_succ,List.replicate_zero] using h

/-- Every three 3-blocks convert two A tokens into nine mixed-prefix blocks,
    leaving at most one A token. The total bank-plus-word mass is conserved. -/
theorem drainA (k n : Nat) (W : List Bool) (s : Raw140ERSuffix.Tail) (hk : 3*n+7≤k) :
    ∃ k' W' n' s', n'<2 ∧ 7≤k' ∧ W'.length+3*k'=W.length+3*k ∧
      Reach base (K k W (Raw140ERExit.trip115 n ++ Raw140ERSuffix.tailWord s))
        (K k' W' (Raw140ERExit.trip115 n' ++ Raw140ERSuffix.tailWord s')) := by
  by_cases hn : n<2
  · exact ⟨k,W,n,s,hn,by omega,rfl,Reach.refl base _⟩
  · have he : Raw140ERExit.extra s≤1 := by cases s <;> decide
    have h := pairA (k-3) (n-2) W s
    rw [show k-3+3=k by omega,show n-2+2=n by omega] at h
    let V := false::false::false::(W++[false,false,false,false,false,false])
    have hv : V.length=W.length+9 := by simp [V]
    obtain ⟨k',W',n',s',hn',hk',hm,hr⟩ := drainA (k-3) (n-2+Raw140ERExit.extra s) V (Raw140ERSuffix.rho s) (by omega)
    exact ⟨k',W',n',s',hn',hk',by omega,Reach.trans h hr⟩
termination_by n

#print axioms fiveStep
#print axioms pairA
#print axioms drainA
#print axioms scan
#print axioms back
#print axioms stepWord
#print axioms prepOne
#print axioms bounceTrips
#print axioms prepFive
end Raw140ACWord
