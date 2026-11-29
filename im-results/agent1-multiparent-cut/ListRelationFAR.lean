import TwoSidedAutomata
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Automata.ListRelation
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent1NGram (mem_bits mem_states bits)
open BB6.Agent4Automata (Stack)

/-- A finite safe relation indexed by the machine slot and left-stack state.
    The right-stack list is enumerated directly, eliminating binary-trie
    construction and division/modulo from every successor check. -/
structure Cert where
  left : Stack
  right : Stack
  states : Array (Array (List Nat))

def row (c : Cert) (q : Fin 6) (a : Bool) (l : Nat) : List Nat :=
  (c.states.getD (2*q.val+a.toNat) #[]).getD l []

def stateOK (c : Cert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  (row c q a l).contains r

def stateStepOK (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  match p (q,a) with
  | some (some mv) =>
    if mv.right then
      let j := c.left.push l mv.write
      decide (j < c.left.edges.size) && (c.left.pop j).contains (mv.write,l) &&
        (c.right.pop r).all (fun e => stateOK c mv.next e.1 j e.2)
    else
      let j := c.right.push r mv.write
      decide (j < c.right.edges.size) && (c.right.pop j).contains (mv.write,r) &&
        (c.left.pop l).all (fun e => stateOK c mv.next e.1 e.2 j)
  | _ => false

def check (p : PartialMachine) (c : Cert) : Bool :=
  decide (0 < c.left.edges.size) && decide (0 < c.right.edges.size) &&
  (c.left.pop 0).contains (false,0) && (c.right.pop 0).contains (false,0) &&
  stateOK c 0 false 0 0 && (List.finRange 6).all (fun q => bits.all (fun a =>
    (List.range c.left.edges.size).all (fun l =>
      (row c q a l).all (fun r => stateStepOK p c q a l r))))

def initCheck (c : Cert) : Bool :=
  decide (0 < c.left.edges.size) && decide (0 < c.right.edges.size) &&
  (c.left.pop 0).contains (false,0) && (c.right.pop 0).contains (false,0) &&
  stateOK c 0 false 0 0

/-- Independently check eight consecutive left-stack indices in one slot. -/
def sliceOK (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (j : Nat) : Bool :=
  (List.range 8).all (fun i =>
    (row c q a (8*j+i)).all (fun r => stateStepOK p c q a (8*j+i) r))

theorem check_of_slices {p c N}
    (hi : initCheck c = true)
    (hN : c.left.edges.size ≤ 8*N)
    (hs : ∀ q a (j : Fin N), sliceOK p c q a j.val = true) : check p c = true := by
  change (initCheck c && _) = true
  simp only [Bool.and_eq_true]
  refine ⟨hi, ?_⟩
  apply List.all_eq_true.mpr
  intro q _
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro l hl
  have hlt := List.mem_range.mp hl
  have hj : l / 8 < N := by omega
  have h := List.all_eq_true.mp (hs q a ⟨l/8,hj⟩) (l%8) (List.mem_range.mpr (by omega))
  have he : 8 * (l/8) + l%8 = l := by omega
  simpa only [he] using h

def Inv (c : Cert) (z : Z0) : Prop :=
  ∃ l r, c.left.Tape z.l.tail l ∧ c.right.Tape z.r r ∧ stateOK c z.q (z.l.headD false) l r = true

theorem inv_start {p c} (h : check p c = true) : Inv c ⟨0,[],[]⟩ := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨0,0,⟨h.1.1.1.1.1,rfl⟩,⟨h.1.1.1.1.2,rfl⟩,h.1.2⟩

theorem state_checked {p c q a l r} (h : check p c = true)
    (hl : l < c.left.edges.size) (hs : stateOK c q a l r = true) :
    stateStepOK p c q a l r = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact h.2 q (mem_states q) a (mem_bits a) l (List.mem_range.mpr hl) r
    (List.contains_iff_mem.mp hs)

theorem inv_step {p c z} (hc : check p c = true) (hz : Inv c z) :
    ∃ t, step0 p z = some t ∧ Inv c t := by
  obtain ⟨q,l,r⟩ := z
  obtain ⟨i,j,hl,hr,hs⟩ := hz
  change c.left.Tape l.tail i at hl
  change c.right.Tape r j at hr
  change stateOK c q (l.headD false) i j = true at hs
  have h := state_checked hc (Stack.bound hl) hs
  have hb := hc
  simp only [check,Bool.and_eq_true,List.contains_iff_mem] at hb
  cases hm : p (q,l.headD false) with
  | none => simp only [stateStepOK,hm,Bool.false_eq_true] at h
  | some op =>
    cases op with
    | none => simp only [stateStepOK,hm,Bool.false_eq_true] at h
    | some mv =>
      refine ⟨move0 mv ⟨q,l,r⟩, by simp only [step0,hm,Option.bind_some,id_eq,Option.map_some], ?_⟩
      cases hd : mv.right with
      | false =>
        simp only [stateStepOK,hm,hd,Bool.false_eq_true,ite_false,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
        obtain ⟨k,hk,he⟩ := Stack.pop_sound hb.1.1.1.2 hl
        have hp : c.right.Tape (mv.write::r) (c.right.push j mv.write) := ⟨h.1.1,j,hr,h.1.2⟩
        have hs' := h.2 (l.tail.headD false,k) he
        simpa only [Inv,move0,hd,Bool.false_eq_true,ite_false] using (show ∃ a b, c.left.Tape l.tail.tail a ∧ c.right.Tape (mv.write::r) b ∧ stateOK c mv.next (l.tail.headD false) a b = true from ⟨k,_,hk,hp,hs'⟩)
      | true =>
        simp only [stateStepOK,hm,hd,ite_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
        obtain ⟨k,hk,he⟩ := Stack.pop_sound hb.1.1.2 hr
        have hp : c.left.Tape (mv.write::l.tail) (c.left.push i mv.write) := ⟨h.1.1,i,hl,h.1.2⟩
        have hs' := h.2 (r.headD false,k) he
        simpa only [Inv,move0,hd,ite_true,List.tail_cons,List.headD_cons] using (show ∃ a b, c.left.Tape (mv.write::l.tail) a ∧ c.right.Tape r.tail b ∧ stateOK c mv.next (r.headD false) a b = true from ⟨_,k,hp,hk,hs'⟩)

theorem live {p c z} (hc : check p c = true) (hz : Inv c z) (n : Nat) :
    ∃ t, run0 p n z = some t ∧ Inv c t := by
  induction n generalizing z with
  | zero => exact ⟨z,rfl,hz⟩
  | succ n ih =>
    obtain ⟨t,ht,hi⟩ := inv_step hc hz
    obtain ⟨u,hu,hj⟩ := ih hi
    exact ⟨u,by rw [run0,ht]; exact hu,hj⟩

theorem never (p : PartialMachine) (c : Cert) (hc : check p c = true)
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

#print axioms check_of_slices
#print axioms live
#print axioms never
end BB6.Agent4Automata.ListRelation
