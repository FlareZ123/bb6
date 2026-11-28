import BitPackedStack
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent39AsymMask
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent13BitPacked (bitmap bitmap_mem)

/-- Dense masks for the side with many predecessors; sparse lists for the other.
    Both representations have exactly the same bit-membership semantics. -/
inductive Pop where
  | sparse (zero one : List Nat)
  | dense (zero one : Nat)

def Pop.mask : Pop → Bool → Nat
  | .sparse z o, b => bitmap (if b then o else z)
  | .dense z o, b => if b then o else z

def Pop.checkSparse (p : Pop) (f : Bool → Nat → Bool) : Bool :=
  match p with
  | .sparse z o => z.all (f false) && o.all (f true)
  | .dense _ _ => false

theorem Pop.checkSparse_sound {p : Pop} {f : Bool → Nat → Bool} {b : Bool} {i : Nat}
    (h : p.checkSparse f = true) (hi : (p.mask b).testBit i = true) : f b i = true := by
  cases p with
  | dense z o => simp [Pop.checkSparse] at h
  | sparse z o =>
    simp only [Pop.checkSparse, Bool.and_eq_true, List.all_eq_true] at h
    cases b
    · exact h.1 i ((bitmap_mem z i).mp hi)
    · exact h.2 i ((bitmap_mem o i).mp hi)

def subset (x y : Nat) : Bool := (x &&& y) == x

theorem subset_sound {x y i : Nat} (h : subset x y = true)
    (hi : x.testBit i = true) : y.testBit i = true := by
  have he : x &&& y = x := by simpa only [subset, beq_iff_eq] using h
  have hb := congrArg (fun n : Nat => n.testBit i) he
  simpa only [Nat.testBit_and, hi, Bool.true_and] using hb

structure Stack where
  size : Nat
  pops : Array Pop
  pushes : Array (Nat × Nat)

def Stack.pop (s : Stack) (i : Nat) : Pop := s.pops.getD i (.sparse [] [])
def Stack.push (s : Stack) (i : Nat) (b : Bool) : Nat :=
  if b then (s.pushes.getD i (0,0)).2 else (s.pushes.getD i (0,0)).1

def Stack.edge (s : Stack) (j : Nat) (b : Bool) (i : Nat) : Bool :=
  (s.pop j |>.mask b).testBit i

def Stack.Tape (s : Stack) : List Bool → Nat → Prop
  | [], i => i < s.size ∧ i = 0
  | b::t, j => j < s.size ∧ ∃ i, s.Tape t i ∧ s.edge j b i = true

theorem Stack.bound {s : Stack} {t : List Bool} {i : Nat} (h : s.Tape t i) : i < s.size := by
  cases t <;> exact h.1

theorem Stack.pop_sound {s : Stack} {t : List Bool} {j : Nat}
    (hb : s.edge 0 false 0 = true) (h : s.Tape t j) :
    ∃ i, s.Tape t.tail i ∧ s.edge j (t.headD false) i = true := by
  cases t with
  | nil =>
    obtain ⟨h, rfl⟩ := h
    exact ⟨0,⟨h,rfl⟩,hb⟩
  | cons b t => exact h.2

structure Group where
  indices : List Nat
  mask : Nat

def Group.valid (g : Group) : Bool := g.mask == bitmap g.indices

theorem Group.mem {g : Group} (h : g.valid = true) {i : Nat} (hi : g.mask.testBit i = true) : i ∈ g.indices := by
  have he : g.mask = bitmap g.indices := by simpa only [Group.valid, beq_iff_eq] using h
  rw [he] at hi
  exact (bitmap_mem _ _).mp hi

/-- flip=false groups by left index, so right-pop is a dense subset check.
    flip=true groups by right index, so left-pop is a dense subset check. -/
structure Cert where
  left : Stack
  right : Stack
  flip : Bool
  rows : Array (Array Group)

def group (c : Cert) (q : Fin 6) (a : Bool) (i : Nat) : Group :=
  (c.rows.getD (2*q.val+a.toNat) #[]).getD i ⟨[],0⟩
def smallSize (c : Cert) : Nat := if c.flip then c.right.size else c.left.size

def stateOK (c : Cert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  if c.flip then (group c q a r).mask.testBit l else (group c q a l).mask.testBit r

def denseOK (c : Cert) (p : Pop) (q : Fin 6) (i : Nat) : Bool :=
  subset (p.mask false) (group c q false i).mask &&
  subset (p.mask true) (group c q true i).mask

theorem denseOK_sound {c : Cert} {p : Pop} {q : Fin 6} {i j : Nat} {a : Bool}
    (h : denseOK c p q i = true) (hj : (p.mask a).testBit j = true) :
    (group c q a i).mask.testBit j = true := by
  simp only [denseOK, Bool.and_eq_true] at h
  cases a
  · exact subset_sound h.1 hj
  · exact subset_sound h.2 hj

def rightOK (c : Cert) (mv : Move) (l r : Nat) : Bool :=
  let j := c.left.push l mv.write
  decide (j < c.left.size) && c.left.edge j mv.write l &&
    if c.flip then (c.right.pop r).checkSparse (fun b k => stateOK c mv.next b j k)
    else denseOK c (c.right.pop r) mv.next j

def leftOK (c : Cert) (mv : Move) (l r : Nat) : Bool :=
  let j := c.right.push r mv.write
  decide (j < c.right.size) && c.right.edge j mv.write r &&
    if c.flip then denseOK c (c.left.pop l) mv.next j
    else (c.left.pop l).checkSparse (fun b k => stateOK c mv.next b k j)

def stateStepOK (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  match p (q,a) with
  | some (some mv) => if mv.right then rightOK c mv l r else leftOK c mv l r
  | _ => false

theorem rightOK_sound {c : Cert} {mv : Move} {l r : Nat} (h : rightOK c mv l r = true) :
    let j := c.left.push l mv.write
    j < c.left.size ∧ c.left.edge j mv.write l = true ∧
      ∀ b k, c.right.edge r b k = true → stateOK c mv.next b j k = true := by
  simp only [rightOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro b k hk
  cases hf : c.flip
  · simp only [hf, Bool.false_eq_true, ite_false] at h
    simpa only [stateOK,hf,Bool.false_eq_true,ite_false] using denseOK_sound h.2 hk
  · simp only [hf, ite_true] at h
    exact Pop.checkSparse_sound h.2 hk

theorem leftOK_sound {c : Cert} {mv : Move} {l r : Nat} (h : leftOK c mv l r = true) :
    let j := c.right.push r mv.write
    j < c.right.size ∧ c.right.edge j mv.write r = true ∧
      ∀ b k, c.left.edge l b k = true → stateOK c mv.next b k j = true := by
  simp only [leftOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro b k hk
  cases hf : c.flip
  · simp only [hf, Bool.false_eq_true, ite_false] at h
    exact Pop.checkSparse_sound h.2 hk
  · simp only [hf, ite_true] at h
    simpa only [stateOK,hf,ite_true] using denseOK_sound h.2 hk

def groupOK (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (i : Nat) : Bool :=
  let g := group c q a i
  g.valid && g.indices.all (fun j => if c.flip then stateStepOK p c q a j i else stateStepOK p c q a i j)

structure Checked (p : PartialMachine) (c : Cert) : Prop where
  left_pos : 0 < c.left.size
  right_pos : 0 < c.right.size
  left_zero : c.left.edge 0 false 0 = true
  right_zero : c.right.edge 0 false 0 = true
  start : stateOK c 0 false 0 0 = true
  groups : ∀ (q : Fin 6) (a : Bool) (i : Nat), i < smallSize c → groupOK p c q a i = true

theorem state_checked {p c q a l r} (h : Checked p c)
    (hl : l < c.left.size) (hr : r < c.right.size) (hs : stateOK c q a l r = true) :
    stateStepOK p c q a l r = true := by
  cases hf : c.flip
  · have hg := h.groups q a l (by simpa only [smallSize,hf,Bool.false_eq_true,ite_false] using hl)
    simp only [groupOK, hf, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true] at hg
    have hm : r ∈ (group c q a l).indices := Group.mem hg.1 (by simpa only [stateOK,hf,Bool.false_eq_true,ite_false] using hs)
    exact hg.2 r hm
  · have hg := h.groups q a r (by simpa only [smallSize,hf,ite_true] using hr)
    simp only [groupOK, hf, ite_true, Bool.and_eq_true, List.all_eq_true] at hg
    have hm : l ∈ (group c q a r).indices := Group.mem hg.1 (by simpa only [stateOK,hf,ite_true] using hs)
    exact hg.2 l hm

def Inv (c : Cert) (z : Z0) : Prop :=
  ∃ l r, c.left.Tape z.l.tail l ∧ c.right.Tape z.r r ∧ stateOK c z.q (z.l.headD false) l r = true

theorem inv_start {p c} (h : Checked p c) : Inv c ⟨0,[],[]⟩ :=
  ⟨0,0,⟨h.left_pos,rfl⟩,⟨h.right_pos,rfl⟩,h.start⟩

theorem inv_step {p c z} (hc : Checked p c) (hz : Inv c z) :
    ∃ t, step0 p z = some t ∧ Inv c t := by
  obtain ⟨q,l,r⟩ := z
  obtain ⟨i,j,hl,hr,hs⟩ := hz
  change c.left.Tape l.tail i at hl
  change c.right.Tape r j at hr
  change stateOK c q (l.headD false) i j = true at hs
  have h := state_checked hc (Stack.bound hl) (Stack.bound hr) hs
  cases hm : p (q,l.headD false) with
  | none => simp only [stateStepOK,hm,Bool.false_eq_true] at h
  | some op =>
    cases op with
    | none => simp only [stateStepOK,hm,Bool.false_eq_true] at h
    | some mv =>
      refine ⟨move0 mv ⟨q,l,r⟩, by simp only [step0,hm,Option.bind_some,id_eq,Option.map_some], ?_⟩
      cases hd : mv.right with
      | false =>
        simp only [stateStepOK,hm,hd,Bool.false_eq_true,ite_false] at h
        have hh := leftOK_sound h
        obtain ⟨k,hk,he⟩ := Stack.pop_sound hc.left_zero hl
        have hp : c.right.Tape (mv.write::r) (c.right.push j mv.write) := ⟨hh.1,j,hr,hh.2.1⟩
        have hs' := hh.2.2 _ _ he
        simpa only [Inv,move0,hd,Bool.false_eq_true,ite_false] using
          (show ∃ a b, c.left.Tape l.tail.tail a ∧ c.right.Tape (mv.write::r) b ∧ stateOK c mv.next (l.tail.headD false) a b = true from ⟨k,_,hk,hp,hs'⟩)
      | true =>
        simp only [stateStepOK,hm,hd,ite_true] at h
        have hh := rightOK_sound h
        obtain ⟨k,hk,he⟩ := Stack.pop_sound hc.right_zero hr
        have hp : c.left.Tape (mv.write::l.tail) (c.left.push i mv.write) := ⟨hh.1,i,hl,hh.2.1⟩
        have hs' := hh.2.2 _ _ he
        simpa only [Inv,move0,hd,ite_true,List.tail_cons,List.headD_cons] using
          (show ∃ a b, c.left.Tape (mv.write::l.tail) a ∧ c.right.Tape r.tail b ∧ stateOK c mv.next (r.headD false) a b = true from ⟨_,k,hp,hk,hs'⟩)

theorem live {p c z} (hc : Checked p c) (hz : Inv c z) (n : Nat) :
    ∃ t, run0 p n z = some t ∧ Inv c t := by
  induction n generalizing z with
  | zero => exact ⟨z,rfl,hz⟩
  | succ n ih =>
    obtain ⟨t,ht,hi⟩ := inv_step hc hz
    obtain ⟨u,hu,hj⟩ := ih hi
    exact ⟨u,by rw [run0,ht]; exact hu,hj⟩

theorem never (p : PartialMachine) (c : Cert) (hc : Checked p c)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,_⟩ := live hc (inv_start hc) n
  have hz : (BB6Coverage.Agent50Zipper.zrun p n start).map project = some t :=
    (run_project p n start).trans ht
  cases h : BB6Coverage.Agent50Zipper.zrun p n start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound p m hm n start z h
    rw [start_embed] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some _ => rfl

#print axioms state_checked
#print axioms never
end BB6.Agent39AsymMask
