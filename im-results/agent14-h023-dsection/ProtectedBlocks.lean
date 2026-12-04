import GuardedPath

namespace H023.Frontier

theorem SafePath.join {c c₁ c₂ : Cfg} {n n₁ n₂ t u : Nat}
    (a : SafePath c n t c₁ n₁) (b : SafePath c₁ n₁ u c₂ n₂) :
    SafePath c n (t+u) c₂ n₂ := by
  induction a with
  | nil => simpa using b
  | @cons c c₁ c₂ n t n₂ ok hs rest ih =>
    rw [show t+1+u=(t+u)+1 by omega]
    exact .cons ok hs (ih b)

theorem safe_d01 (l r : Stream) (b : Bool) (n : Nat) :
    SafePath (D l false (cons true (cons b r))) n 2
      (D (cons false (cons true l)) b r) (n+2) := by
  apply guardedRun_sound
  rfl

theorem safe_d11 (l r : Stream) (b a : Bool) (n : Nat) :
    SafePath (D (cons b (cons a l)) true (cons true r)) (n+2) 4
      (D l a (cons (!b) (cons false (cons true r)))) n := by
  apply guardedRun_sound
  cases b <;> rfl

theorem safe_sweepRight (k n : Nat) (l r : Stream) :
    SafePath (D l false (pair true false k r)) n (2*k)
      (D (pair false true k l) false r) (n+2*k) := by
  induction k generalizing n l with
  | zero => simp; exact .nil _ _
  | succ k ih =>
    have h := SafePath.join (safe_d01 l (pair true false k r) false n)
      (ih (n+2) (cons false (cons true l)))
    rw [show 2+2*k=2*(k+1) by omega,show n+2+2*k=n+2*(k+1) by omega] at h
    have he : pair false true k (cons false (cons true l)) = pair false true (k+1) l := pair_append false true k 1 l
    rw [he] at h
    exact h

theorem safe_sweepLeft (k n : Nat) (l r : Stream) :
    SafePath (D (pair false true k l) true (cons true r)) (n+2*k)
      (4*k) (D l true (cons true (pair false true k r))) n := by
  induction k generalizing r with
  | zero => simp; exact .nil _ _
  | succ k ih =>
    have h := SafePath.join
      (safe_d11 (pair false true k l) r false true (n+2*k))
      (ih (cons false (cons true r)))
    rw [show n+2*k+2=n+2*(k+1) by omega,show 4+4*k=4*(k+1) by omega] at h
    have he : pair false true k (cons false (cons true r)) = pair false true (k+1) r := pair_append false true k 1 r
    rw [he] at h
    exact h

theorem safe_triple (p n : Nat) (l v : Stream) :
    SafePath (D l false (pair true false p (cons true (cons true (cons true v))))) n (6*p+6)
      (D l true (pair true false (p+1) (cons true v))) n := by
  have h1 := safe_sweepRight p n l (cons true (cons true (cons true v)))
  have h2 := safe_d01 (pair false true p l) (cons true v) true (n+2*p)
  have h3 := safe_sweepLeft (p+1) n l v
  rw [show n+2*(p+1)=n+2*p+2 by omega] at h3
  have h2' : SafePath (D (pair false true p l) false (cons true (cons true (cons true v)))) (n+2*p) 2
      (D (pair false true (p+1) l) true (cons true v)) (n+2*p+2) := h2
  have h := SafePath.join h1 (SafePath.join h2' h3)
  rw [pair_slide] at h
  simpa only [show 2*p+(2+4*(p+1))=6*p+6 by omega] using h

theorem safe_zero_round (p n : Nat) (l v : Stream) :
    SafePath (D (cons false (cons false l)) false
      (pair true false p (cons true (cons true (cons true v))))) (n+2) (6*p+10)
      (D l false (pair true false (p+2) (cons true v))) n := by
  have h1 := safe_triple p (n+2) (cons false (cons false l)) v
  have h2 := safe_d11 l (cons false (pair true false p (cons true v))) false false n
  have h := SafePath.join h1 h2
  simpa only [pair_succ, Bool.not_false,show 6*p+6+4=6*p+10 by omega] using h

theorem safe_zero_block (h p n : Nat) (l v : Stream) :
    SafePath (D (pair false false h l) false
      (pair true false p (rep true (2*h+1) v))) (n+2*h)
      (6*h*h+(6*p+4)*h)
      (D l false (pair true false (p+2*h) (cons true v))) n := by
  induction h generalizing p with
  | zero => simp; exact .nil _ _
  | succ h ih =>
    have h1 := safe_zero_round p (n+2*h) (pair false false h l) (rep true (2*h) v)
    have h2 := ih (p+2)
    have he : 2*(h+1)+1 = 2*h+1+1+1 := by omega
    have hc : 6*(h+1)*(h+1)+(6*p+4)*(h+1) =
        6*p+10+(6*h*h+(6*(p+2)+4)*h) := by
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    have h3 := SafePath.join h1 h2
    simpa only [he,hc,pair_succ false false,rep_succ,
      show n+2*(h+1)=n+2*h+2 by omega,show p+2+2*h=p+2*(h+1) by omega] using h3

theorem safe_first_contact_C (p n : Nat) (b : Bool) (l v : Stream) :
    SafePath (D (cons b l) false
      (pair true false p (cons true (cons true (cons true v))))) (n+1)
      (6*p+9)
      (⟨.C,l,b,cons false (pair true false (p+1) (cons true v))⟩ : Cfg) n := by
  have h := safe_triple p (n+1) (cons b l) v
  have h' : SafePath (D (cons b l) true (pair true false (p+1) (cons true v))) (n+1) 3
      (⟨.C,l,b,cons false (pair true false (p+1) (cons true v))⟩ : Cfg) n := by
    apply guardedRun_sound
    rfl
  simpa only [show 6*p+6+3=6*p+9 by omega] using SafePath.join h h'

/-- Exact guarded prefix to the first cell of any later zero pair.
The path never reads beyond this cell, and every count is symbolic. -/
theorem first_C_boundary (h p : Nat) (l v : Stream) :
    SafePath (D (pair false false h (cons false l)) false
      (pair true false p (rep true (2*h+3) v))) (2*h+1)
      (6*h*h+(6*p+4)*h+6*(p+2*h)+9)
      (⟨.C,l,false,cons false (pair true false (p+2*h+1) (cons true v))⟩ : Cfg) 0 := by
  have h1 := safe_zero_block h p 1 (cons false l) (cons true (cons true v))
  have hr : rep true (2*h+1) (cons true (cons true v)) = rep true (2*h+3) v := by
    simpa only [rep_succ,rep_zero,show 2*h+1+2=2*h+3 by omega] using rep_append true (2*h+1) 2 v
  rw [hr] at h1
  have h2 := safe_first_contact_C (p+2*h) 0 false l v
  have hh := SafePath.join h1 h2
  simpa only [show 1+2*h=2*h+1 by omega,show 0+1=1 by rfl,Nat.add_assoc] using hh

theorem SafePath.addDepth {c c' : Cfg} {n t m : Nat}
    (path : SafePath c n t c' m) (k : Nat) :
    SafePath c (n+k) t c' (m+k) := by
  induction path with
  | nil => exact .nil _ _
  | @cons c c₁ c₂ n t n₂ ok hs rest ih =>
    have ok' : canMove c (n+k) := by
      rcases ok with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have e : nextDepth c (n+k) = nextDepth c n + k := by
      unfold nextDepth canMove at *
      split <;> simp_all <;> omega
    exact .cons ok' hs (e.symm ▸ ih)

theorem safe_precontact_C (p n : Nat) (l v : Stream) :
    SafePath (D l false (pair true false p (cons true (cons true (cons true v))))) n
      (6*p+8)
      (⟨.B,l,false,pair true false (p+1) (cons true v)⟩ : Cfg) n := by
  have h := safe_triple p n l v
  have h' : SafePath (D l true (pair true false (p+1) (cons true v))) n 2
      (⟨.B,l,false,pair true false (p+1) (cons true v)⟩ : Cfg) n := by
    apply guardedRun_sound
    rfl
  simpa only [show 6*p+6+2=6*p+8 by omega] using SafePath.join h h'

/-- Stop immediately BEFORE first contact with the next cell. The
protected suffix starts at that cell, and can be replaced arbitrarily. -/
theorem pre_C_boundary (h p : Nat) (l v : Stream) :
    SafePath (D (pair false false h l) false
      (pair true false p (rep true (2*h+3) v))) (2*h)
      (6*h*h+(6*p+4)*h+6*(p+2*h)+8)
      (⟨.B,l,false,pair true false (p+2*h+1) (cons true v)⟩ : Cfg) 0 := by
  have h1 := safe_zero_block h p 0 l (cons true (cons true v))
  have hr : rep true (2*h+1) (cons true (cons true v)) = rep true (2*h+3) v := by
    simpa only [rep_succ,rep_zero,show 2*h+1+2=2*h+3 by omega] using rep_append true (2*h+1) 2 v
  rw [hr] at h1
  have h2 := safe_precontact_C (p+2*h) 0 l v
  simpa only [Nat.zero_add,Nat.add_assoc] using SafePath.join h1 h2

/-- Transplant the exact prefix up to the C1 marker. No assumption on
the unvisited tail is needed. This is the guarded first-contact version
of the block formula. -/
theorem C_marker_boundary (h p : Nat) (l v tail : Stream) :
    run (6*h*h+(6*p+4)*h+6*(p+2*h)+9)
      (cfgPatch (D (pair false false h l) false
        (pair true false p (rep true (2*h+3) v))) (2*h) (cons true tail)) =
      some (⟨.C,tail,true,cons false (pair true false (p+2*h+1) (cons true v))⟩ : Cfg) := by
  have h1 := (pre_C_boundary h p l v).run_patch (cons true tail)
  rw [show 6*h*h+(6*p+4)*h+6*(p+2*h)+9 =
    (6*h*h+(6*p+4)*h+6*(p+2*h)+8)+1 by omega,run_add,h1]
  rfl

/-- Analogous transplant for the second cell of a zero pair. -/
theorem D_marker_boundary (h p : Nat) (l v tail : Stream) :
    run (6*h*h+(6*p+4)*h+6*(p+2*h)+10)
      (cfgPatch (D (pair false false h (cons false l)) false
        (pair true false p (rep true (2*h+3) v))) (2*h+1) (cons true tail)) =
      some (D tail true (pair true false (p+2*h+2) (cons true v))) := by
  have h1 := (first_C_boundary h p l v).run_patch (cons true tail)
  rw [show 6*h*h+(6*p+4)*h+6*(p+2*h)+10 =
    (6*h*h+(6*p+4)*h+6*(p+2*h)+9)+1 by omega,run_add,h1]
  rfl

#print axioms SafePath.addDepth
#print axioms C_marker_boundary
#print axioms D_marker_boundary

#print axioms safe_zero_block
#print axioms first_C_boundary
end H023.Frontier
