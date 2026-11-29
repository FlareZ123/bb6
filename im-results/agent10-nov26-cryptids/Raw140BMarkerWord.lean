import Raw140BMarker

namespace Raw140BMarkerWord
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
open Raw140BMarker (left drop4 collect)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

/-- A token carries any positive even number of 4-blocks. -/
def tokens : List Nat → List Bool
  | [] => []
  | a::W => true::(List.replicate (2*a+2) false ++ tokens W)
def enc (W : List Nat) : List Sym := word (tokens W)
def suffix (W : List Nat) (s : Tail) : List Sym := enc W ++ tailWord s

theorem enc_cons (a : Nat) (W : List Nat) :
    enc (a::W) = S 6::(U 4 (2*a+2) ++ enc W) := by
  simp only [enc,tokens,word,ite_true,word_append,word_four]

theorem tokens_append (W V : List Nat) : tokens (W++V)=tokens W++tokens V := by
  induction W with
  | nil => rfl
  | cons a W ih => simp only [tokens,List.cons_append,List.append_assoc,ih]

def extraToken (s : Tail) : List Nat := if carry s=1 then [0] else []

theorem carry_tokens (s : Tail) : tokens (extraToken s)=trips (carry s) := by
  cases s <;> rfl

def weight (W : List Nat) : Nat := (tokens W).length

theorem weight_cons (a : Nat) (W : List Nat) : weight (a::W)=2*a+3+weight W := by
  simp [weight,tokens]; omega

theorem weight_append (W V : List Nat) : weight (W++V)=weight W+weight V := by
  simp [weight,tokens_append]

theorem weight_extra (s : Tail) : weight (extraToken s) ≤ 3 := by cases s <;> decide

/-- Generalize the existing large certificate from triplets to an arbitrary
    word of 4/6 blocks, followed by the same six-state tail counter. -/
theorem largeWord (p q : Nat) (W : List Bool) (s : Tail) (X : List Sym) :
    Reach base (boundary 0 true (left p q (S 5::X)) (S 6::S 6::S 4::S 4::(word W ++ tailWord s)))
      (boundary 0 true (left (p+4) (q+1) X) (word (W++trips (carry s)) ++ tailWord (rho s))) := by
  let Z := U 3 p ++ S 1::(U 3 (q+1) ++ X)
  let R := word (W++trips (carry s)) ++ tailWord (rho s)
  have h0 := collect p q X (S 6::S 4::S 4::(word W ++ tailWord s))
  have h1 := Raw140Framed.execute_sound base true true 5 9
      ⟨4,true,[S 1,S 1],[S 6,S 4]⟩ ⟨2,true,[S 4,S 5,S 1],[S 4]⟩ Z (S 4::(word W ++ tailWord s)) (by decide +kernel)
  have h2 := bounce (false::false::W) s (S 5::S 1::Z)
  have h3 := Raw140Framed.execute_sound base true true 7 21
    ⟨3,false,[S 5,S 5,S 1],[S 4,S 4]⟩ ⟨0,true,[S 3,S 3,S 3,S 3,S 3],[]⟩ Z R (by decide +kernel)
  simp only [word,word_append,R,Z,List.cons_append,List.append_assoc,Raw140Framed.prim,List.nil_append,ite_true,Bool.false_eq_true,ite_false] at h0 h1 h2 h3 ⊢
  have h := Reach.trans (Reach.trans (Reach.trans h0 ⟨_,h1⟩) h2) ⟨_,h3⟩
  simpa only [left,U,List.replicate_succ,List.cons_append,List.append_assoc] using h

/-- Repeatedly consume a leading 4 while retaining the preceding 6 and arbitrary right frame. -/
theorem dropMany (j p q k : Nat) (X Y : List Sym) :
    Reach base (boundary 0 true (left p q (U 5 (j+k) ++ X)) (S 6::(U 4 j ++ Y)))
      (boundary 0 true (left (p+j) (q+j) (U 5 k ++ X)) (S 6::Y)) := by
  induction j generalizing p q with
  | zero => simpa [U] using Reach.refl base (boundary 0 true (left p q (U 5 k ++ X)) (S 6::Y))
  | succ j ih =>
    have h0 := drop4 p q (U 5 (j+k) ++ X) (U 4 j ++ Y)
    have h1 := ih (p+1) (q+1)
    simpa only [show j+1+k=j+k+1 by omega,U,List.replicate_succ,List.cons_append,
      show p+1+j=p+(j+1) by omega,show q+1+j=q+(j+1) by omega] using Reach.trans h0 h1

/-- Sweep an arbitrary remainder of a 4-bank into the leading 3-bank. -/
theorem sweepFour (j p q : Nat) (X Y : List Sym) :
    Reach base (boundary 0 true (left p q X) (U 4 j ++ Y))
      (boundary 0 true (left (p+j) q X) Y) := by
  have h := sweepR base 0 (S 4) (S 3) 3 j (left p q X) Y (by rfl)
  refine ⟨j*3,?_⟩
  simpa only [left,merge,show j+(p+1)=p+j+1 by omega] using h

def K (p q k : Nat) (W : List Nat) (s : Tail) (X : List Sym) : Prim :=
  boundary 0 true (left p q (U 5 k ++ X)) (suffix W s)

/-- The pair rule consumes two variable-length tokens, rotating the tail and
    possibly appending one minimal token. It strictly decreases token mass. -/
theorem pair (a b p q k : Nat) (W : List Nat) (s : Tail) (X : List Sym) :
    Reach base (K p q (k+2*a+3) (a::b::W) s X)
      (K (p+2*a+2*b+6) (q+2*a+3) k (W++extraToken s) (rho s) X) := by
  let Z := U 5 k ++ X
  let Y := U 4 (2*b) ++ suffix W s
  have h0 := dropMany (2*a+2) p q (k+1) X (S 6::S 4::S 4::Y)
  have h0' : Reach base (K p q (k+2*a+3) (a::b::W) s X)
      (boundary 0 true (left (p+(2*a+2)) (q+(2*a+2)) (S 5::Z)) (S 6::S 6::S 4::S 4::Y)) := by
    simpa only [K,suffix,enc_cons,Y,Z,U,List.replicate_succ,List.cons_append,List.append_assoc,
      show 2*a+2+(k+1)=k+2*a+3 by omega] using h0
  have h1 := largeWord (p+(2*a+2)) (q+(2*a+2)) (List.replicate (2*b) false ++ tokens W) s Z
  have h1' : Reach base (boundary 0 true (left (p+(2*a+2)) (q+(2*a+2)) (S 5::Z)) (S 6::S 6::S 4::S 4::Y))
      (boundary 0 true (left (p+2*a+6) (q+2*a+3) Z) (U 4 (2*b) ++ suffix (W++extraToken s) (rho s))) := by
    simpa only [Y,suffix,enc,word_append,word_four,List.append_assoc,tokens_append,carry_tokens,
      show p+(2*a+2)+4=p+2*a+6 by omega,show q+(2*a+2)+1=q+2*a+3 by omega] using h1
  have h2 := sweepFour (2*b) (p+2*a+6) (q+2*a+3) Z (suffix (W++extraToken s) (rho s))
  simpa only [K,Z,show p+2*a+6+2*b=p+2*a+2*b+6 by omega] using Reach.trans (Reach.trans h0' h1') h2

/-- Reduce an arbitrary variable-token word to zero or one minimal token.
    Reserve seven 5-blocks for the existing twelve low routes. -/
theorem drain (p q k : Nat) (W : List Nat) (s : Tail) (X : List Sym)
    (hp : 0 < p) (hk : weight W + 7 ≤ k) :
    ∃ p' q' k' W' s', 0 < p' ∧ 7 ≤ k' ∧ (W'=[] ∨ W'=[0]) ∧
      p' % 2 = p % 2 ∧ q'+k'=q+k ∧
      Reach base (K p q k W s X) (K p' q' k' W' s' X) := by
  -- Each pair removes two tokens and adds at most one.
  cases W with
  | nil => exact ⟨p,q,k,[],s,hp,by simpa [weight,tokens] using hk,Or.inl rfl,rfl,rfl,Reach.refl base _⟩
  | cons a W =>
    cases W with
    | nil =>
      have h0 := dropMany (2*a) p q (k-2*a) X (S 4::S 4::tailWord s)
      have h1 : Reach base (K p q k [a] s X) (K (p+2*a) (q+2*a) (k-2*a) [0] s X) := by
        have hk' : 2*a+(k-2*a)=k := by simp [weight_cons,weight,tokens] at hk; omega
        simpa only [K,suffix,enc_cons,enc,tokens,word,word_four,ite_true,Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil,List.nil_append,hk',U,rep_cons,
          show 2*a+2=2*a+1+1 by omega,List.replicate_succ,List.cons_append] using h0
      exact ⟨p+2*a,q+2*a,k-2*a,[0],s,by omega,by simp [weight_cons,weight,tokens] at hk; omega,Or.inr rfl,by omega,by simp [weight_cons,weight,tokens] at hk; omega,h1⟩
    | cons b W =>
      have hW : weight W+weight (extraToken s)+7≤k-(2*a+3) := by
        have hh := weight_extra s
        simp only [weight_cons] at hk
        omega
      have hW' : (W++extraToken s).length < (a::b::W).length := by
        cases s <;> simp [extraToken,carry] <;> omega
      have h0 := pair a b p q (k-(2*a+3)) W s X
      have hk' : k-(2*a+3)+2*a+3=k := by simp only [weight_cons] at hk; omega
      rw [hk'] at h0
      obtain ⟨p',q',k',W',s',hp',hk'',hW'',hpar,hbal,hr⟩ := drain (p+2*a+2*b+6) (q+2*a+3) (k-(2*a+3)) (W++extraToken s) (rho s) X (by omega) (by simpa only [weight_append] using hW)
      exact ⟨p',q',k',W',s',hp',hk'',hW'',by omega,by simp only [weight_cons] at hk; omega,Reach.trans h0 hr⟩
termination_by W.length
decreasing_by
  subst_vars
  simpa only [List.length_append,List.length_cons] using hW'

/-- Enter the variable-word drain from the actual variant-sensitive BR6 seed. -/
theorem start43 (a k : Nat) (W : List Nat) (s : Tail) (X : List Sym) :
    Reach M43 (boundary 1 true (U 5 k ++ X) (suffix (a::W) s)) (K (1+2*a) 0 k W s X) := by
  have h0 := Raw140BMarker.start43 (U 5 k ++ X) (U 4 (2*a) ++ suffix W s)
  have h1 := sweepFour (2*a) 1 0 (U 5 k ++ X) (suffix W s)
  have h0' : Reach M43 (boundary 1 true (U 5 k ++ X) (suffix (a::W) s))
      (boundary 0 true (left 1 0 (U 5 k ++ X)) (U 4 (2*a) ++ suffix W s)) := by
    refine ⟨9,?_⟩
    simpa only [suffix,enc_cons,left,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc,
      show 2*a+2=2*a+1+1 by omega] using h0
  exact Reach.trans h0' (Reach.ext (fill_extends _ _) h1)

theorem start74 (a k : Nat) (W : List Nat) (s : Tail) (X : List Sym) :
    Reach M74 (boundary 1 true (U 5 k ++ X) (suffix (a::W) s)) (K (1+2*a) 0 k W s X) := by
  have h0 := Raw140BMarker.start74 (U 5 k ++ X) (U 4 (2*a) ++ suffix W s)
  have h1 := sweepFour (2*a) 1 0 (U 5 k ++ X) (suffix W s)
  have h0' : Reach M74 (boundary 1 true (U 5 k ++ X) (suffix (a::W) s))
      (boundary 0 true (left 1 0 (U 5 k ++ X)) (U 4 (2*a) ++ suffix W s)) := by
    refine ⟨11,?_⟩
    simpa only [suffix,enc_cons,left,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc,
      show 2*a+2=2*a+1+1 by omega] using h0
  exact Reach.trans h0' (Reach.ext (fill_extends _ _) h1)

theorem high43 (a k : Nat) (W : List Nat) (s : Tail) (X : List Sym) (hk : weight W + 7 ≤ k) :
    ∃ p' q' k' W' s', 0 < p' ∧ 7 ≤ k' ∧ (W'=[] ∨ W'=[0]) ∧
      p'%2=1 ∧ q'+k'=k ∧
      Reach M43 (boundary 1 true (U 5 k ++ X) (suffix (a::W) s)) (K p' q' k' W' s' X) := by
  obtain ⟨p',q',k',W',s',hp,hk',hW,hpar,hbal,hr⟩ := drain (1+2*a) 0 k W s X (by omega) hk
  exact ⟨p',q',k',W',s',hp,hk',hW,by omega,by omega,Reach.trans (start43 a k W s X) (Reach.ext (fill_extends _ _) hr)⟩

theorem high74 (a k : Nat) (W : List Nat) (s : Tail) (X : List Sym) (hk : weight W + 7 ≤ k) :
    ∃ p' q' k' W' s', 0 < p' ∧ 7 ≤ k' ∧ (W'=[] ∨ W'=[0]) ∧
      p'%2=1 ∧ q'+k'=k ∧
      Reach M74 (boundary 1 true (U 5 k ++ X) (suffix (a::W) s)) (K p' q' k' W' s' X) := by
  obtain ⟨p',q',k',W',s',hp,hk',hW,hpar,hbal,hr⟩ := drain (1+2*a) 0 k W s X (by omega) hk
  exact ⟨p',q',k',W',s',hp,hk',hW,by omega,by omega,Reach.trans (start74 a k W s X) (Reach.ext (fill_extends _ _) hr)⟩

#print axioms pair
#print axioms drain
#print axioms high43
#print axioms high74
end Raw140BMarkerWord
