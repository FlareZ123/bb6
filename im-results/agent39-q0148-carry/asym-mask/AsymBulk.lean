import AsymMask
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent39AsymMask
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent13BitPacked (bitmap bitmap_mem)

theorem subset_complete {x y : Nat} (h : ∀ i, x.testBit i = true → y.testBit i = true) : subset x y = true := by
  simp only [subset,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hx : x.testBit i
  · simp
  · simp [h i hx]

def unionPop (s : Stack) (b : Bool) : List Nat → Nat
  | [] => 0
  | i::is => (s.pop i).mask b ||| unionPop s b is

theorem unionPop_contains {s : Stack} {b : Bool} {xs : List Nat} {i j : Nat}
    (hi : i ∈ xs) (hj : s.edge i b j = true) : (unionPop s b xs).testBit j = true := by
  induction xs with
  | nil => simp at hi
  | cons k ks ih =>
    simp only [unionPop,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hi with h|h
    · subst k; exact Or.inl hj
    · exact Or.inr (ih h)

def unionDenseOK (c : Cert) (s : Stack) (q : Fin 6) (i : Nat) (xs : List Nat) : Bool :=
  subset (unionPop s false xs) (group c q false i).mask &&
  subset (unionPop s true xs) (group c q true i).mask

theorem unionDenseOK_sound {c s q i xs j} (h : unionDenseOK c s q i xs = true) (hj : j ∈ xs) :
    denseOK c (s.pop j) q i = true := by
  simp only [unionDenseOK,Bool.and_eq_true] at h
  simp only [denseOK,Bool.and_eq_true]
  constructor
  · apply subset_complete
    intro k hk
    exact subset_sound h.1 (unionPop_contains hj hk)
  · apply subset_complete
    intro k hk
    exact subset_sound h.2 (unionPop_contains hj hk)

/-- The intersection of all successor masks is represented with none meaning the universal set. -/
def inter (x y : Option Nat) : Option Nat :=
  match x,y with
  | none,y => y
  | x,none => x
  | some a,some b => some (a &&& b)

def allows (x : Option Nat) (i : Nat) : Bool :=
  match x with | none => true | some m => m.testBit i

theorem inter_sound {x y : Option Nat} {i : Nat} (h : allows (inter x y) i = true) :
    allows x i = true ∧ allows y i = true := by
  cases x <;> cases y <;> simp_all [inter,allows,Nat.testBit_and,Bool.and_eq_true]

def intersectGroups (c : Cert) (q : Fin 6) (b : Bool) : List Nat → Option Nat
  | [] => none
  | i::is => inter (some (group c q b i).mask) (intersectGroups c q b is)

theorem intersectGroups_sound {c q b xs j i} (h : allows (intersectGroups c q b xs) j = true)
    (hi : i ∈ xs) : (group c q b i).mask.testBit j = true := by
  induction xs with
  | nil => simp at hi
  | cons k ks ih =>
    have hh := inter_sound h
    rcases List.mem_cons.mp hi with he|he
    · subst k; exact hh.1
    · exact ih hh.2 he

def sparseTargets (c : Cert) (q : Fin 6) (p : Pop) : Option Nat :=
  match p with
  | .dense _ _ => some 0
  | .sparse z o => inter (intersectGroups c q false z) (intersectGroups c q true o)

def isSparse : Pop → Bool
  | .sparse _ _ => true
  | .dense _ _ => false

theorem sparseTargets_sound {c q p j} (hs : isSparse p = true)
    (h : allows (sparseTargets c q p) j = true) (flip : Bool) (hf : c.flip = flip) :
    p.checkSparse (fun b k => if flip then stateOK c q b j k else stateOK c q b k j) = true := by
  cases p with
  | dense z o => simp [isSparse] at hs
  | sparse z o =>
    have hh := inter_sound h
    simp only [Pop.checkSparse,Bool.and_eq_true,List.all_eq_true]
    constructor
    · intro k hk
      have hmem := intersectGroups_sound hh.1 hk
      cases flip <;> simp_all only [stateOK, Bool.false_eq_true, ite_false, ite_true]
    · intro k hk
      have hmem := intersectGroups_sound hh.2 hk
      cases flip <;> simp_all only [stateOK, Bool.false_eq_true, ite_false, ite_true]

def pushOK (s : Stack) (w : Bool) (f : Nat → Bool) (i : Nat) : Bool :=
  let j := s.push i w
  decide (j < s.size) && s.edge j w i && f j

def denseGroupOK (c : Cert) (low high : Stack) (mv : Move) (i : Nat) (xs : List Nat) : Bool :=
  pushOK low mv.write (fun j => unionDenseOK c high mv.next j xs) i

def sparseGroupOK (c : Cert) (low high : Stack) (mv : Move) (i : Nat) (xs : List Nat) : Bool :=
  let popped := low.pop i
  let targets := sparseTargets c mv.next popped
  isSparse popped && xs.all (pushOK high mv.write (allows targets))

def bulkGroupOK (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (i : Nat) : Bool :=
  let g := group c q a i
  g.valid && (if g.indices.isEmpty then true else
    match p (q,a) with
    | some (some mv) =>
      if c.flip then
        if mv.right then sparseGroupOK c c.right c.left mv i g.indices
        else denseGroupOK c c.right c.left mv i g.indices
      else
        if mv.right then denseGroupOK c c.left c.right mv i g.indices
        else sparseGroupOK c c.left c.right mv i g.indices
    | _ => false)

theorem bulkGroup_sound {p c q a i} (h : bulkGroupOK p c q a i = true) : groupOK p c q a i = true := by
  simp only [bulkGroupOK,Bool.and_eq_true] at h
  simp only [groupOK,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro j hj
  have hempty : (group c q a i).indices.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by intro he; rw [he] at hj; simp at hj)
  simp only [hempty,Bool.false_eq_true,ite_false] at h
  cases hm : p (q,a) with
  | none => simp only [hm,Bool.false_eq_true] at h; exact h.2.elim
  | some op =>
    cases op with
    | none => simp only [hm,Bool.false_eq_true] at h; exact h.2.elim
    | some mv =>
      cases hf : c.flip <;> cases hd : mv.right
      · simp only [hm,hf,hd,Bool.false_eq_true,ite_false,sparseGroupOK,Bool.and_eq_true,List.all_eq_true,pushOK] at h
        have hh := h.2.2 j hj
        simp only [hf,hd,Bool.false_eq_true,ite_false,stateStepOK,hm,leftOK,Bool.and_eq_true]
        exact ⟨hh.1, by simpa only [Bool.false_eq_true,ite_false] using sparseTargets_sound h.2.1 hh.2 false hf⟩
      · simp only [hm,hf,hd,Bool.false_eq_true,ite_false,ite_true,denseGroupOK,pushOK,Bool.and_eq_true] at h
        simp only [hf,hd,Bool.false_eq_true,ite_false,ite_true,stateStepOK,hm,rightOK,Bool.and_eq_true]
        exact ⟨h.2.1, unionDenseOK_sound h.2.2 hj⟩
      · simp only [hm,hf,hd,Bool.false_eq_true,ite_false,ite_true,denseGroupOK,pushOK,Bool.and_eq_true] at h
        simp only [hf,hd,Bool.false_eq_true,ite_false,ite_true,stateStepOK,hm,leftOK,Bool.and_eq_true]
        exact ⟨h.2.1, unionDenseOK_sound h.2.2 hj⟩
      · simp only [hm,hf,hd,ite_true,sparseGroupOK,Bool.and_eq_true,List.all_eq_true,pushOK] at h
        have hh := h.2.2 j hj
        simp only [hf,hd,ite_true,stateStepOK,hm,rightOK,Bool.and_eq_true]
        exact ⟨hh.1, by simpa only [ite_true] using sparseTargets_sound h.2.1 hh.2 true hf⟩

#print axioms bulkGroup_sound
end BB6.Agent39AsymMask
