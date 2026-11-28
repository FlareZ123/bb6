import NGramCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6NGramMask
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram

/-- Each row represents the possible right windows for one state, scanned bit and left window. -/
structure Cert where
  n : Nat
  left : Nat
  right : Nat
  masks : Nat → Nat
  words : Nat → List Nat

def key (c : Cert) (q : Fin 6) (a : Bool) (l : Nat) : Nat :=
  (2*q.val+a.toNat)*2^(c.n+1)+l

def stateOK (c : Cert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  (c.masks (key c q a l)).testBit r

def maskOf : List Nat → Nat
  | [] => 0
  | x::xs => (2^x) ||| maskOf xs

theorem maskOf_sound (xs : List Nat) (r : Nat) (h : (maskOf xs).testBit r = true) : r ∈ xs := by
  induction xs with
  | nil => simp [maskOf] at h
  | cons x xs ih =>
    simp only [maskOf,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at h
    rcases h with h|h
    · have he : x = r := by simpa using h
      subst x
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

def stateStepOK (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (l r : Nat) : Bool :=
  match p (q,a) with
  | some (some mv) =>
    if mv.right then
      edgeOK c.left (push c.n mv.write l) (far c.n l) &&
        bits.all (fun e => !edgeOK c.right r e ||
          stateOK c mv.next (head r) (push c.n mv.write l) (pop c.n r e))
    else
      edgeOK c.right (push c.n mv.write r) (far c.n r) &&
        bits.all (fun e => !edgeOK c.left l e ||
          stateOK c mv.next (head l) (pop c.n l e) (push c.n mv.write r))
  | _ => false

def rowCheck (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (l : Nat) : Bool :=
  let k := key c q a l
  (c.masks k == maskOf (c.words k)) && (c.words k).all (stateStepOK p c q a l)

def startCheck (c : Cert) : Bool :=
  edgeOK c.left 0 false && edgeOK c.right 0 false && stateOK c 0 false 0 0

def Valid (p : PartialMachine) (c : Cert) : Prop :=
  startCheck c = true ∧ ∀ q a l, l < 2^(c.n+1) → rowCheck p c q a l = true

theorem state_checked {p c q a l r} (h : Valid p c)
    (hl : l < 2^(c.n+1)) (hs : stateOK c q a l r = true) :
    stateStepOK p c q a l r = true := by
  have H := h.2 q a l hl
  simp only [rowCheck,Bool.and_eq_true,beq_iff_eq] at H
  unfold stateOK at hs
  rw [H.1] at hs
  exact List.all_eq_true.mp H.2 r (maskOf_sound _ _ hs)

def Inv (c : Cert) (z : Z0) : Prop :=
  TapeOK c.n c.left z.l.tail ∧ TapeOK c.n c.right z.r ∧
    stateOK c z.q (z.l.headD false) (pref (c.n+1) z.l.tail) (pref (c.n+1) z.r) = true

theorem inv_start {p c} (h : Valid p c) : Inv c ⟨0,[],[]⟩ := by
  have H := h.1
  simp only [startCheck,Bool.and_eq_true] at H
  refine ⟨H.1.1,H.1.2,?_⟩
  change stateOK c 0 false (pref (c.n+1) []) (pref (c.n+1) []) = true
  simpa only [pref_nil] using H.2

theorem inv_step {p c z} (hc : Valid p c) (hz : Inv c z) :
    ∃ t, step0 p z = some t ∧ Inv c t := by
  obtain ⟨q,l,r⟩ := z
  obtain ⟨hl,hr,hs⟩ := hz
  change TapeOK c.n c.left l.tail at hl
  change TapeOK c.n c.right r at hr
  change stateOK c q (l.headD false) (pref (c.n+1) l.tail) (pref (c.n+1) r) = true at hs
  have h := state_checked hc (pref_lt (c.n+1) l.tail) hs
  cases hm : p (q,l.headD false) with
  | none => simp only [stateStepOK,hm,Bool.false_eq_true] at h
  | some op =>
    cases op with
    | none => simp only [stateStepOK,hm,Bool.false_eq_true] at h
    | some mv =>
      refine ⟨move0 mv ⟨q,l,r⟩, by simp only [step0,hm,Option.bind_some,id_eq,Option.map_some], ?_⟩
      cases hd : mv.right with
      | false =>
        simp only [stateStepOK,hm,hd,Bool.false_eq_true,ite_false,Bool.and_eq_true,List.all_eq_true] at h
        have hp := tape_push mv.write hr h.1
        have ht := tape_tail hl
        have he := h.2 (atBit (c.n+1) l.tail) (mem_bits _)
        rw [tape_top hl] at he
        simp only [Bool.not_true,Bool.false_or,pref_head,pref_pop,pref_push] at he
        simpa only [Inv,move0,hd,Bool.false_eq_true,ite_false] using And.intro ht (And.intro hp he)
      | true =>
        simp only [stateStepOK,hm,hd,ite_true,Bool.and_eq_true,List.all_eq_true] at h
        have hp := tape_push mv.write hl h.1
        have ht := tape_tail hr
        have he := h.2 (atBit (c.n+1) r) (mem_bits _)
        rw [tape_top hr] at he
        simp only [Bool.not_true,Bool.false_or,pref_head,pref_pop,pref_push] at he
        simpa only [Inv,move0,hd,ite_true,List.tail_cons,List.headD_cons] using And.intro hp (And.intro ht he)

theorem live {p c z} (hc : Valid p c) (hz : Inv c z) (n : Nat) :
    ∃ t, run0 p n z = some t ∧ Inv c t := by
  induction n generalizing z with
  | zero => exact ⟨z,rfl,hz⟩
  | succ n ih =>
    obtain ⟨t,ht,hi⟩ := inv_step hc hz
    obtain ⟨u,hu,hj⟩ := ih hi
    exact ⟨u,by rw [run0,ht]; exact hu,hj⟩

theorem never (p : PartialMachine) (c : Cert) (hc : Valid p c)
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

def rangeCheck (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (lo len : Nat) : Bool :=
  (List.range' lo len).all (rowCheck p c q a)

theorem rangeJoin (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (lo m n : Nat)
    (h1 : rangeCheck p c q a lo m = true) (h2 : rangeCheck p c q a (lo+m) n = true) :
    rangeCheck p c q a lo (m+n) = true := by
  unfold rangeCheck at *
  rw [← List.range'_append,List.all_append,h1,Nat.one_mul,h2]
  rfl

theorem rangeSound (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool)
    (h : rangeCheck p c q a 0 (2^(c.n+1)) = true) (l : Nat) (hl : l < 2^(c.n+1)) :
    rowCheck p c q a l = true :=
  List.all_eq_true.mp h l (by simp [List.mem_range',hl])

#print axioms never
end BB6.Agent6NGramMask
