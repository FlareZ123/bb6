import Raw140CDLow
namespace Raw140CDReturn
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140CDConversion Raw140BLConversion Raw140VariantTransfer
open Raw14042Counter (CTail cword ccarry next T)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary
set_option linter.unusedSimpArgs false

def crank : CTail → Nat
  | .c31 => 0 | .c32 => 1 | .c315 => 2 | .c325 => 3 | .c3242 => 4 | .c35221 => 5

def ctail : Nat → CTail
  | 0 => .c31 | 1 => .c32 | 2 => .c315 | 3 => .c325 | 4 => .c3242 | _ => .c35221

theorem crank_lt (s : CTail) : crank s < 6 := by cases s <;> decide
theorem ctail_crank (s : CTail) : ctail (crank s) = s := by cases s <;> rfl

def Cphase (k a b n : Nat) (s : CTail) : Prim := D k (F a b) (U 2 3++T n++cword s)

theorem balance (n : Nat) (s : CTail) :
    6*(n+ccarry s)+crank (next s)=6*(n+2)+crank s-11 := by
  cases s <;> simp [crank,ccarry,next] <;> omega

theorem iterateC (j k a b n : Nat) (s : CTail)
    (hz : j=0 ∨ 11*j<6*n+crank s) (hk : 3*j≤k) :
    Reach base (Cphase k a b n s)
      (Cphase (k-3*j) (a+3*j) (b+6*j) ((6*n+crank s-11*j)/6)
        (ctail ((6*n+crank s-11*j)%6))) := by
  induction j generalizing k a b n s with
  | zero =>
    have hr := crank_lt s
    have hq : (6*n+crank s)/6=n := by omega
    have hm : (6*n+crank s)%6=crank s := by omega
    simpa [hq,hm,ctail_crank] using Reach.refl base (Cphase k a b n s)
  | succ j ih =>
    have hr := crank_lt s
    have hn : n-2+2=n := by omega
    have hk' : k-3+3=k := by omega
    have h0 := pairF (k-3) (n-2) a b s
    rw [hn,hk'] at h0
    have h0' : Reach base (Cphase k a b n s) (Cphase (k-3) (a+3) (b+6) (n-2+ccarry s) (next s)) := h0
    have hbal := balance (n-2) s
    rw [hn] at hbal
    have h1 := ih (k-3) (a+3) (b+6) (n-2+ccarry s) (next s) (by omega) (by omega)
    have he : 6*(n-2+ccarry s)+crank (next s)-11*j=6*n+crank s-11*(j+1) := by omega
    simpa only [he,show a+3+3*j=a+3*(j+1) by omega,show b+6+6*j=b+6*(j+1) by omega,
      show k-3-3*j=k-3*(j+1) by omega] using Reach.trans h0' h1

def ordinary : Nat → CTail → Option (Nat × Nat)
  | 0,.c32 => some (5,5)
  | 0,.c315 => some (8,7)
  | 0,.c325 => some (7,7)
  | 0,.c3242 => some (7,7)
  | 0,.c35221 => some (6,7)
  | 1,.c31 => some (10,9)
  | 1,.c315 => some (11,11)
  | 1,.c325 => some (11,11)
  | _,_ => none

theorem ordinaryLow (k a b n l t : Nat) (s : CTail) (h : ordinary n s = some (l,t)) :
    Reach base (Cphase (k+l) a b n s) (D k (F (a+l) (b+t)) (tailWord .s62)) := by
  cases n with
  | zero =>
    cases s <;> simp only [ordinary,Option.some.injEq,reduceCtorEq] at h
    all_goals rcases h with ⟨rfl,rfl⟩
    all_goals unfold Cphase
    · have e := F_extend a b 5 5; rw [Nat.add_comm 5 a] at e; rw [←e]; exact Raw140CDLow.low0_32 k (F a b)
    · have e := F_extend a b 8 7; rw [Nat.add_comm 8 a] at e; rw [←e]; exact Raw140CDLow.low0_315 k (F a b)
    · have e := F_extend a b 7 7; rw [Nat.add_comm 7 a] at e; rw [←e]; exact Raw140CDLow.low0_325 k (F a b)
    · have e := F_extend a b 7 7; rw [Nat.add_comm 7 a] at e; rw [←e]; exact Raw140CDLow.low0_3242 k (F a b)
    · have e := F_extend a b 6 7; rw [Nat.add_comm 6 a] at e; rw [←e]; exact Raw140CDLow.low0_35221 k (F a b)
  | succ n =>
    cases n with
    | zero =>
      cases s <;> simp only [ordinary,Option.some.injEq,reduceCtorEq] at h
      all_goals rcases h with ⟨rfl,rfl⟩
      all_goals unfold Cphase
      · have e := F_extend a b 10 9; rw [Nat.add_comm 10 a] at e; rw [←e]; exact Raw140CDLow.low1_31 k (F a b)
      · have e := F_extend a b 11 11; rw [Nat.add_comm 11 a] at e; rw [←e]; exact Raw140CDLow.low1_315 k (F a b)
      · have e := F_extend a b 11 11; rw [Nat.add_comm 11 a] at e; rw [←e]; exact Raw140CDLow.low1_325 k (F a b)
    | succ n => simp [ordinary] at h

theorem drainD (k a b p : Nat) (s : Tail) (h : k+a=2*p+1) :
    Reach base (D k (F a b) (tailWord s))
      (boundary 1 true (U 5 (4*p+4))
        (S 6::(U 4 b++word (trips (turn k s).1)++tailWord (turn k s).2))) := by
  let Y := S 6::(U 4 b++word (trips (turn k s).1)++tailWord (turn k s).2)
  have h0 := dIter k [S 4] (F a b) s
  have h0' : Reach base (D k (F a b) (tailWord s)) (boundary 3 false [S 4] (U 4 (2*p+1)++Y)) := by
    have e : U 4 k ++ U 4 a = U 4 (2*p+1) := by
      simp only [U,List.replicate_append_replicate,h]
    simp only [F,word_append,word_four,word,ite_true,List.cons_append,List.append_assoc] at h0
    rw [←List.append_assoc (U 4 k) (U 4 a),e] at h0
    simpa only [D,F,Y,word_append,word_four,word,ite_true,List.cons_append,List.append_assoc] using h0
  have h1 := dEndE (2*p) Y
  have h2 := eEven p 1 Y
  simpa only [show 1+4*p+3=4*p+4 by omega,Y] using Reach.trans h0' (Reach.trans h1 h2)

def input (m b n : Nat) (s : CTail) : Prim := BL (U 2 (2*m)++S 3::(U 2 (b+1)++T (n+1)++cword s))

theorem entry43 (m b n : Nat) (s : CTail) : Reach M43 (input m b n s) (Cphase (4*m) 1 b n s) := by
  let Y := S 2::S 2::(T n++cword s)
  have h0 := convertTwos m 0 (S 3::(U 2 (b+1)++T (n+1)++cword s))
  have h1 := enter43 (4*m) (U 2 (b+1)++T (n+1)++cword s)
  have h2 := seedD b (U 6 (4*m)++[S 4]) Y
  have h2' : Reach base (boundary 1 true (S 4::(U 6 (4*m)++[S 4])) (U 2 (b+1)++T (n+1)++cword s))
      (Cphase (4*m) 1 b n s) := by
    simp only [Cphase,D,F,T,Y,word_append,word_four,word,ite_true,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h2 ⊢
    exact h2
  simp only [Nat.zero_add] at h0
  exact Reach.trans (Reach.ext (fill_extends _ _) h0) (Reach.trans h1 (Reach.ext (fill_extends _ _) h2'))

theorem entry74 (m b n : Nat) (s : CTail) : Reach M74 (input m b n s) (Cphase (4*m) 1 b n s) := by
  let Y := S 2::S 2::(T n++cword s)
  have h0 := convertTwos m 0 (S 3::(U 2 (b+1)++T (n+1)++cword s))
  have h1 := enter74 (4*m) (U 2 (b+1)++T (n+1)++cword s)
  have h2 := seedD b (U 6 (4*m)++[S 4]) Y
  have h2' : Reach base (boundary 1 true (S 4::(U 6 (4*m)++[S 4])) (U 2 (b+1)++T (n+1)++cword s))
      (Cphase (4*m) 1 b n s) := by
    simp only [Cphase,D,F,T,Y,word_append,word_four,word,ite_true,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] at h2 ⊢
    exact h2
  simp only [Nat.zero_add] at h0
  exact Reach.trans (Reach.ext (fill_extends _ _) h0) (Reach.trans h1 (Reach.ext (fill_extends _ _) h2'))

/-- An entire ordinary C section, with no iteration over primitive time. -/
theorem ordinaryReturnBase (m b n j l t : Nat) (s : CTail)
    (hz : j=0 ∨ 11*j<6*n+crank s) (hk : 3*j+l≤4*m)
    (hl : ordinary ((6*n+crank s-11*j)/6) (ctail ((6*n+crank s-11*j)%6)) = some (l,t)) :
    Reach base (Cphase (4*m) 1 b n s)
      (boundary 1 true (U 5 (8*m+4))
        (S 6::(U 4 (b+6*j+t)++word (trips (turn (4*m-3*j-l) .s62).1)++tailWord (turn (4*m-3*j-l) .s62).2))) := by
  have h0 := iterateC j (4*m) 1 b n s hz (by omega)
  have h1 := ordinaryLow (4*m-3*j-l) (1+3*j) (b+6*j) _ l t _ hl
  rw [show 4*m-3*j-l+l=4*m-3*j by omega] at h1
  have h2 := drainD (4*m-3*j-l) (1+3*j+l) (b+6*j+t) (2*m) .s62 (by omega)
  simpa only [show 4*(2*m)+4=8*m+4 by omega] using Reach.trans h0 (Reach.trans h1 h2)

#print axioms ordinaryReturnBase
#print axioms iterateC
#print axioms ordinaryLow
#print axioms drainD
#print axioms entry43
#print axioms entry74
end Raw140CDReturn
