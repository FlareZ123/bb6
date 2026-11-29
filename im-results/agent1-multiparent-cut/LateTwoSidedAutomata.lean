import TwoSidedAutomata
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Automata.Late
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4Automata
open BB6.Agent1NGram (Trie mem_bits mem_states bits)

/-- Check closure of the finite relation independently of its initial state. -/
def coreCheck (p : PartialMachine) (c : Cert) : Bool :=
  decide (0 < c.left.edges.size) && decide (0 < c.right.edges.size) &&
  (c.left.pop 0).contains (false,0) && (c.right.pop 0).contains (false,0) &&
  (List.finRange 6).all (fun q => bits.all (fun a =>
    (row c q a).all (fun i => stateStepOK p c q a (i/c.right.edges.size) (i%c.right.edges.size))))

theorem state_checked {p c q a l r} (h : coreCheck p c = true)
    (hr : r < c.right.edges.size) (hs : stateOK c q a l r = true) :
    stateStepOK p c q a l r = true := by
  simp only [coreCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have ha := h.2 q (mem_states q) a (mem_bits a)
  have H := Trie.all_sound ha hs
  change stateStepOK p c q a ((r+c.right.edges.size*l)/c.right.edges.size) ((r+c.right.edges.size*l)%c.right.edges.size) = true at H
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < c.right.edges.size),Nat.div_eq_of_lt hr,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at H
  exact H

theorem inv_step {p c z} (hc : coreCheck p c = true) (hz : Inv c z) :
    ∃ t, step0 p z = some t ∧ Inv c t := by
  obtain ⟨q,l,r⟩ := z
  obtain ⟨i,j,hl,hr,hs⟩ := hz
  change c.left.Tape l.tail i at hl
  change c.right.Tape r j at hr
  change stateOK c q (l.headD false) i j = true at hs
  have h := state_checked hc (Stack.bound hr) hs
  have hb := hc
  simp only [coreCheck,Bool.and_eq_true,List.contains_iff_mem] at hb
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
        obtain ⟨k,hk,he⟩ := Stack.pop_sound hb.1.1.2 hl
        have hp : c.right.Tape (mv.write::r) (c.right.push j mv.write) := ⟨h.1.1,j,hr,h.1.2⟩
        have hs' := h.2 (l.tail.headD false,k) he
        simpa only [Inv,move0,hd,Bool.false_eq_true,ite_false] using (show ∃ a b, c.left.Tape l.tail.tail a ∧ c.right.Tape (mv.write::r) b ∧ stateOK c mv.next (l.tail.headD false) a b = true from ⟨k,_,hk,hp,hs'⟩)
      | true =>
        simp only [stateStepOK,hm,hd,ite_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
        obtain ⟨k,hk,he⟩ := Stack.pop_sound hb.1.2 hr
        have hp : c.left.Tape (mv.write::l.tail) (c.left.push i mv.write) := ⟨h.1.1,i,hl,h.1.2⟩
        have hs' := h.2 (r.headD false,k) he
        simpa only [Inv,move0,hd,ite_true,List.tail_cons,List.headD_cons] using (show ∃ a b, c.left.Tape (mv.write::l.tail) a ∧ c.right.Tape r.tail b ∧ stateOK c mv.next (r.headD false) a b = true from ⟨_,k,hp,hk,hs'⟩)

theorem live {p c z} (hc : coreCheck p c = true) (hz : Inv c z) (n : Nat) :
    ∃ t, run0 p n z = some t ∧ Inv c t := by
  induction n generalizing z with
  | zero => exact ⟨z,rfl,hz⟩
  | succ n ih =>
    obtain ⟨t,ht,hi⟩ := inv_step hc hz
    obtain ⟨u,hu,hj⟩ := ih hi
    exact ⟨u,by rw [run0,ht]; exact hu,hj⟩

/-- Construct a checked inverse-edge witness for one concrete stack. -/
def seed (s : Stack) : List Bool → Option Nat
  | [] => if 0 < s.edges.size then some 0 else none
  | b::t => do
    let i ← seed s t
    let j := s.push i b
    if j < s.edges.size && (s.pop j).contains (b,i) then some j else none

theorem seed_sound {s : Stack} {t : List Bool} {j : Nat}
    (h : seed s t = some j) : s.Tape t j := by
  induction t generalizing j with
  | nil =>
    unfold seed at h
    split at h
    · rename_i hp
      simp only [Option.some.injEq] at h
      subst j
      exact ⟨hp,rfl⟩
    · contradiction
  | cons b t ih =>
    simp only [seed] at h
    cases he : seed s t with
    | none => simp [he] at h
    | some i =>
      simp only [he] at h
      change (if _ then _ else _) = some j at h
      split at h
      · rename_i hp
        simp only [Option.some.injEq] at h
        subst j
        simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hp
        exact ⟨hp.1,i,ih he,hp.2⟩
      · contradiction

def seedCheck (p : PartialMachine) (c : Cert) (n : Nat) : Bool :=
  match run0 p n ⟨0,[],[]⟩ with
  | none => false
  | some z =>
    match seed c.left z.l.tail, seed c.right z.r with
    | some l, some r => stateOK c z.q (z.l.headD false) l r
    | _,_ => false

def checkFrom (p : PartialMachine) (c : Cert) (n : Nat) : Bool :=
  coreCheck p c && seedCheck p c n

theorem seed_inv {p c n} (h : seedCheck p c n = true) :
    ∃ z, run0 p n ⟨0,[],[]⟩ = some z ∧ Inv c z := by
  unfold seedCheck at h
  cases hz : run0 p n ⟨0,[],[]⟩ with
  | none => simp [hz] at h
  | some z =>
    simp only [hz] at h
    cases hl : seed c.left z.l.tail with
    | none => simp [hl] at h
    | some l =>
      cases hr : seed c.right z.r with
      | none => simp [hl,hr] at h
      | some r =>
        exact ⟨z,rfl,l,r,seed_sound hl,seed_sound hr,by simpa [hl,hr] using h⟩

theorem never (p : PartialMachine) (c : Cert) (entry : Nat)
    (hc : checkFrom p c entry = true) (m : Machine) (hm : compatible p m) : NeverHalts m := by
  simp only [checkFrom,Bool.and_eq_true] at hc
  obtain ⟨hcore,hseed⟩ := hc
  obtain ⟨z,hz,hi⟩ := seed_inv hseed
  intro n
  obtain ⟨t,ht,_⟩ := live hcore hi n
  have H := join0 hz ht
  have hzip : (BB6Coverage.Agent50Zipper.zrun p (entry+n) start).map project = some t :=
    (run_project p (entry+n) start).trans H
  cases he : BB6Coverage.Agent50Zipper.zrun p (entry+n) start with
  | none => simp [he] at hzip
  | some u =>
    have hs := BB6Coverage.Agent50Zipper.zrun_sound p m hm (entry+n) start u he
    rw [start_embed, Nat.add_comm entry n,run_append] at hs
    cases h : run m n blank with
    | none => simp [h] at hs
    | some _ => rfl

#print axioms never
end BB6.Agent4Automata.Late
