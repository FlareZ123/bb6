import ProtectedBlocks

namespace H023.Frontier

/-- Left-ray substitution preserves the exact guarded path, even when
    the new protected boundary lies strictly beyond the substitution. -/
theorem SafePath.patchDepth {c c' : Cfg} {n t m : Nat}
    (path : SafePath c n t c' m) (tail : Stream) (k : Nat) :
    SafePath (cfgPatch c n tail) (n+k) t (cfgPatch c' m tail) (m+k) := by
  induction path with
  | nil => exact .nil _ _
  | @cons c c₁ c₂ n t n₂ ok hs rest ih =>
    have hd : leftward (cfgPatch c n tail)=leftward c := by cases c; rfl
    have ok' : canMove (cfgPatch c n tail) (n+k) := by
      unfold canMove at *
      rw [hd]
      rcases ok with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hn : nextDepth (cfgPatch c n tail) (n+k)=nextDepth c n+k := by
      unfold nextDepth canMove at *
      rw [hd]
      cases he : leftward c <;> simp_all <;> omega
    have hh := step_patch c n tail ok
    rw [hs] at hh
    exact .cons ok' hh (hn.symm ▸ ih)

/-- Only the newly read cell and its unvisited suffix can change on a
    first contact. The arrival state and the entire right ray are fixed. -/
theorem left_contact_step {c c' : Cfg} (hl : leftward c=true)
    (hs : step c=some c') (tail : Stream) :
    step (cfgPatch c 0 tail) = some ⟨c'.q,tl tail,hd tail,c'.r⟩ := by
  rcases c with ⟨q,l,a,r⟩
  cases q <;> cases a <;>
    simp_all [leftward,step,cfgPatch,left,right,patch_zero]
  all_goals subst c'; exact ⟨rfl,rfl⟩

/-- i is the number of cells before the first-contact cell (depth i+1);
    t is the number of successful moves BEFORE the arrival step. -/
def FirstContact (i t : Nat) (q : Q) (r : Stream) : Prop :=
  ∃ pre : Cfg, SafePath S i t pre 0 ∧ leftward pre=true ∧
    step pre=some ⟨q,zero,false,r⟩

/-- A historical first-contact certificate is reusable in every
    alternating buffer, and proves protection of an arbitrary deeper suffix. -/
theorem FirstContact.replay_guarded {i t : Nat} {q : Q} {r : Stream}
    (h : FirstContact i t q r) (tail : Stream) (k : Nat) :
    SafePath (cfgPatch S i (cons true tail)) (i+k+1) (t+1)
      ⟨q,tail,true,r⟩ k := by
  obtain ⟨pre,hp,hl,hs⟩ := h
  have hh := hp.patchDepth (cons true tail) (k+1)
  have he : step (cfgPatch pre 0 (cons true tail)) = some ⟨q,tail,true,r⟩ := by
    simpa only [tl_cons,hd_cons] using left_contact_step hl hs (cons true tail)
  have hd : leftward (cfgPatch pre 0 (cons true tail))=true := by
    cases pre
    exact hl
  have hlast : SafePath (cfgPatch pre 0 (cons true tail)) (k+1) 1
      ⟨q,tail,true,r⟩ k := by
    have ok : canMove (cfgPatch pre 0 (cons true tail)) (k+1) := Or.inr (by omega)
    have hn : nextDepth (cfgPatch pre 0 (cons true tail)) (k+1)=k := by
      simp [nextDepth,hd]
    exact .cons ok he (hn.symm ▸ SafePath.nil _ _)
  have ht := SafePath.join hh (by simpa only [Nat.zero_add] using hlast)
  simpa only [Nat.add_assoc] using ht

theorem pair_zero_cells (h : Nat) : pair false false h zero = zero := by
  induction h with
  | zero => rfl
  | succ h ih => simp [ih]

/-- A root certificate captures the full genuine source chronology
    without storing a tape or one proof node for each visited cell. -/
def RootAt (F t : Nat) (w : Stream) : Prop :=
  SafePath S F t (root w) 0

/-- Extend a chronological root certificate by any guarded segment
    whose final configuration is a new root k cells to the left. -/
theorem RootAt.extend {F t k u : Nat} {w v : Stream}
    (h : RootAt F t w) (path : SafePath (root w) k u (root v) 0) :
    RootAt (F+k) (t+u) v := by
  unfold RootAt at *
  have hp := h.addDepth k
  exact SafePath.join (by simpa only [Nat.zero_add] using hp) path

def zeroCost (p h : Nat) : Nat := 6*h*h+(6*p+4)*h

/-- The guarded zero-block identity in arithmetic length coordinates. -/
theorem safe_root_block (p m h : Nat) (hm : 2*h+1≤m) :
    SafePath (root (unary p m)) (2*h) (zeroCost p h)
      (root (unary (p+2*h) (m-2*h))) 0 := by
  let a := m-(2*h+1)
  have he : 2*h+1+a=m := by omega
  have hf : a+1=m-2*h := by omega
  have hp := safe_zero_block h p 0 zero (rep true a zero)
  simpa only [Nat.zero_add,pair_zero_cells,rep_append,he,←rep_succ,hf,
    root,unary,zeroCost] using hp

theorem RootAt.zero_block {F t p m : Nat} (h : RootAt F t (unary p m))
    (i : Nat) (hm : 2*i+1≤m) :
    RootAt (F+2*i) (t+zeroCost p i) (unary (p+2*i) (m-2*i)) :=
  h.extend (safe_root_block p m i hm)

/-- Every newly born C label of a zero block has a genuine chronological
    first-contact certificate, with its exact primitive arrival clock. -/
theorem RootAt.C_contact {F t p m : Nat} (h : RootAt F t (unary p m))
    (i : Nat) (hm : 2*i+3≤m) :
    FirstContact (F+2*i) (t+zeroCost p i+6*(p+2*i)+8) .C
      (cons false (unary (p+2*i+1) (m-2*i-2))) := by
  let a := m-(2*i+3)
  have he : 2*i+3+a=m := by omega
  have hf : a+1=m-2*i-2 := by omega
  have hp := pre_C_boundary i p zero (rep true a zero)
  have hp' : SafePath (root (unary p m)) (2*i)
      (zeroCost p i+6*(p+2*i)+8)
      (⟨.B,zero,false,unary (p+2*i+1) (m-2*i-2)⟩ : Cfg) 0 := by
    simpa only [root,unary,zeroCost,pair_zero_cells,rep_append,he,←rep_succ,hf] using hp
  have hh := SafePath.join (by simpa only [Nat.zero_add] using h.addDepth (2*i)) hp'
  refine ⟨⟨.B,zero,false,unary (p+2*i+1) (m-2*i-2)⟩,?_,rfl,rfl⟩
  simpa only [Nat.add_assoc] using hh

/-- Every second cell of a zero block has the corresponding D label. -/
theorem RootAt.D_contact {F t p m : Nat} (h : RootAt F t (unary p m))
    (i : Nat) (hm : 2*i+3≤m) :
    FirstContact (F+2*i+1) (t+zeroCost p i+6*(p+2*i)+9) .D
      (unary (p+2*i+2) (m-2*i-2)) := by
  let a := m-(2*i+3)
  have he : 2*i+3+a=m := by omega
  have hf : a+1=m-2*i-2 := by omega
  have hp := first_C_boundary i p zero (rep true a zero)
  have hp' : SafePath (root (unary p m)) (2*i+1)
      (zeroCost p i+6*(p+2*i)+9)
      (⟨.C,zero,false,cons false (unary (p+2*i+1) (m-2*i-2))⟩ : Cfg) 0 := by
    simpa only [root,unary,zeroCost,zero_cons,pair_zero_cells,rep_append,he,←rep_succ,hf] using hp
  have hh := SafePath.join (by simpa only [Nat.zero_add] using h.addDepth (2*i+1)) hp'
  refine ⟨⟨.C,zero,false,cons false (unary (p+2*i+1) (m-2*i-2))⟩,?_,rfl,?_⟩
  · simpa only [Nat.add_assoc] using hh
  · simp [step,left,unary,pair_succ]

#print axioms SafePath.patchDepth
#print axioms FirstContact.replay_guarded
#print axioms RootAt.C_contact
#print axioms RootAt.D_contact
#print axioms RootAt.zero_block
end H023.Frontier
