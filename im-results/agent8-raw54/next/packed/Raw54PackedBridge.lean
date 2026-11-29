import Raw54PackedCore
import SweepPumping
import WeightedTNFCertificate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.Packed
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def encode (p : PartialMachine) : Table := fun q a =>
  ((p (q,a)).bind id).map (fun mv => ⟨mv.write,mv.right,mv.next⟩)

def summary (g : Graph) : List Bool → Nat
  | [] => 0
  | b::t => push g (summary g t) b

def TapeOK (g : Graph) : List Bool → Prop
  | [] => (false,0) ∈ preds g 0
  | b::t => (b,summary g t) ∈ preds g (summary g (b::t)) ∧ TapeOK g t

theorem tape_top {g : Graph} {t : List Bool} (h : TapeOK g t) :
    (t.headD false,summary g t.tail) ∈ preds g (summary g t) := by
  cases t with
  | nil => exact h
  | cons b t => exact h.1

theorem tape_tail {g : Graph} {t : List Bool} (h : TapeOK g t) : TapeOK g t.tail := by
  cases t with
  | nil => exact h
  | cons b t => exact h.2

theorem tape_push {g : Graph} {t : List Bool} (b : Bool) (h : TapeOK g t)
    (he : edgeOK g (push g (summary g t) b) b (summary g t) = true) : TapeOK g (b::t) :=
  ⟨of_decide_eq_true he,h⟩

def Inv (c : Cert) (z : Z0) : Prop :=
  TapeOK c.left z.l.tail ∧ TapeOK c.right z.r ∧
    stateOK c z.q (z.l.headD false) (summary c.left z.l.tail) (summary c.right z.r) = true

theorem inv_start {p : PartialMachine} {c : Cert} (h : check (encode p) c = true) : Inv c ⟨0,[],[]⟩ := by
  simp only [check,checkStart,Bool.and_eq_true] at h
  change (false,0) ∈ preds c.left 0 ∧ (false,0) ∈ preds c.right 0 ∧ stateOK c 0 false 0 0 = true
  exact ⟨of_decide_eq_true h.1.1.1,of_decide_eq_true h.1.1.2,h.1.2⟩

theorem inv_step {p : PartialMachine} {c : Cert} {z : Z0} (hc : check (encode p) c = true) (hz : Inv c z) :
    ∃ t, step0 p z = some t ∧ Inv c t := by
  obtain ⟨q,l,r⟩ := z
  obtain ⟨hl,hr,hs⟩ := hz
  change TapeOK c.left l.tail at hl
  change TapeOK c.right r at hr
  change stateOK c q (l.headD false) (summary c.left l.tail) (summary c.right r) = true at hs
  have hrows : checkRows (encode p) c = true := by
    simp only [check,Bool.and_eq_true] at hc
    exact hc.2
  have h := state_checked hrows hs
  cases hm : p (q,l.headD false) with
  | none => simp only [stateStepOK,encode,hm,Option.bind_none,Option.map_none,Bool.false_eq_true] at h
  | some op =>
    cases op with
    | none => simp only [stateStepOK,encode,hm,Option.bind_some,id_eq,Option.map_none,Bool.false_eq_true] at h
    | some mv =>
      refine ⟨move0 mv ⟨q,l,r⟩, by simp only [step0,hm,Option.bind_some,id_eq,Option.map_some],?_⟩
      cases hd : mv.right with
      | false =>
        simp only [stateStepOK,encode,hm,Option.bind_some,id_eq,Option.map_some,hd,Bool.false_eq_true,ite_false,Bool.and_eq_true,List.all_eq_true] at h
        have hp := tape_push mv.write hr h.1
        have ht := tape_tail hl
        have he := h.2 _ (tape_top hl)
        simpa only [Inv,move0,hd,Bool.false_eq_true,ite_false,summary] using And.intro ht (And.intro hp he)
      | true =>
        simp only [stateStepOK,encode,hm,Option.bind_some,id_eq,Option.map_some,hd,ite_true,Bool.and_eq_true,List.all_eq_true] at h
        have hp := tape_push mv.write hl h.1
        have ht := tape_tail hr
        have he := h.2 _ (tape_top hr)
        simpa only [Inv,move0,hd,ite_true,List.tail_cons,List.headD_cons,summary] using And.intro hp (And.intro ht he)

theorem live {p : PartialMachine} {c : Cert} {z : Z0} (hc : check (encode p) c = true) (hz : Inv c z) (n : Nat) :
    ∃ t, run0 p n z = some t ∧ Inv c t := by
  induction n generalizing z with
  | zero => exact ⟨z,rfl,hz⟩
  | succ n ih =>
    obtain ⟨t,ht,hi⟩ := inv_step hc hz
    obtain ⟨u,hu,hj⟩ := ih hi
    exact ⟨u,by rw [run0,ht]; exact hu,hj⟩

theorem never (p : PartialMachine) (c : Cert) (hc : check (encode p) c = true)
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

theorem cover (p : PartialMachine) (c : Cert) (hc : check (encode p) c = true) (B : Nat) :
    Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never p c hc m hm))
#print axioms cover
end BB6.Agent8Raw54.Packed
