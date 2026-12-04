import SweepPumping
import Lean.Elab.Tactic.Omega

/-! A recursive excursion safety certificate. No termination hypothesis is used:
an excursion may run forever; the certificate rules only summarize finite returns.
The type map reads the finite right word from the far blank tail toward the head.
-/
namespace BB6Coverage.Agent16.RecursiveExcursion
open BB6Coverage Agent31Pump

def typeOf {α : Type} (d : Bool → α → Option α) (z : α) : List Bool → Option α
  | [] => some z
  | x :: w => (typeOf d z w).bind (d x)

structure Cert {α : Type} (p : PartialMachine) (d : Bool → α → Option α) (z : α) where
  safe : Fin 6 → α → Prop
  ret : Fin 6 → α → Fin 6 → α → Prop
  root : Fin 6 → α → Prop
  blank : d false z = some z
  initial : root 0 z
  rootSafe : ∀ {q s}, root q s → safe q s
  rootNext : ∀ {q s b t}, root q s → ret q s b t →
    ∃ u, d false t = some u ∧ root b u
  defined : ∀ {q s x t}, safe q s → d x t = some s →
    ∃ mv, p (q,x) = some (some mv)
  left : ∀ {q s x t y a}, safe q s → d x t = some s →
    p (q,x) = some (some ⟨y,false,a⟩) →
    ∃ u, d y t = some u ∧ ret q s a u
  right : ∀ {q s x t y a}, safe q s → d x t = some s →
    p (q,x) = some (some ⟨y,true,a⟩) →
    safe a t ∧ ∀ {b u}, ret a t b u →
      ∃ v, d y u = some v ∧ safe b v ∧
        ∀ {c w}, ret b v c w → ret q s c w

def cfg (q : Fin 6) (w L : List Bool) : Z0 :=
  ⟨q,w.headD false :: L,w.tail⟩

theorem decompose {α : Type} {d : Bool → α → Option α} {z s : α}
    (hb : d false z = some z) {w : List Bool} (h : typeOf d z w = some s) :
    ∃ t, typeOf d z w.tail = some t ∧ d (w.headD false) t = some s := by
  cases w with
  | nil =>
    have e : z = s := Option.some.inj h
    subst s
    exact ⟨z,rfl,hb⟩
  | cons x w =>
    change (typeOf d z w).bind (d x) = some s at h
    cases e : typeOf d z w with
    | none => simp [e] at h
    | some t => exact ⟨t,e,by simpa [e] using h⟩

theorem stepLeft {p : PartialMachine} {q a : Fin 6} {y : Bool} {w L : List Bool}
    (h : p (q,w.headD false) = some (some ⟨y,false,a⟩)) :
    run0 p 1 (cfg q w L) = some ⟨a,L,y::w.tail⟩ := by
  cases w <;> simp_all [cfg,run0,step0,move0]

theorem stepRight {p : PartialMachine} {q a : Fin 6} {y : Bool} {w L : List Bool}
    (h : p (q,w.headD false) = some (some ⟨y,true,a⟩)) :
    run0 p 1 (cfg q w L) = some (cfg a w.tail (y::L)) := by
  cases w <;> simp_all [cfg,run0,step0,move0]

/-- Every safe typed excursion has arbitrarily long defined prefixes unless
it returns left in that budget with a certified output type.  The disjunction
does not assert that a first-left return ever occurs. -/
theorem excursionPrefix {α : Type} {p : PartialMachine} {d : Bool → α → Option α} {z : α}
    (C : Cert p d z) (n : Nat) (q : Fin 6) (s : α) (w L : List Bool)
    (ht : typeOf d z w = some s) (hs : C.safe q s) :
    (∃ f, run0 p n (cfg q w L) = some f) ∨
    (∃ k b v t, 0 < k ∧ k ≤ n ∧
      run0 p k (cfg q w L) = some ⟨b,L,v⟩ ∧
      typeOf d z v = some t ∧ C.ret q s b t) := by
  induction n using Nat.strongRecOn generalizing q s w L with
  | ind n ih =>
    cases n with
    | zero => exact Or.inl ⟨_,rfl⟩
    | succ n =>
      obtain ⟨t,htt,hd⟩ := decompose C.blank ht
      obtain ⟨mv,hm⟩ := C.defined hs hd
      rcases mv with ⟨y,dir,a⟩
      cases dir with
      | false =>
        obtain ⟨u,hu,hr⟩ := C.left hs hd hm
        refine Or.inr ⟨1,a,y::w.tail,u,by omega,by omega,stepLeft hm,?_,hr⟩
        simp [typeOf,htt,hu]
      | true =>
        obtain ⟨ha,hcont⟩ := C.right hs hd hm
        have h1 := stepRight (L:=L) hm
        rcases ih n (by omega) a t w.tail (y::L) htt ha with h | h
        · obtain ⟨f,hf⟩ := h
          exact Or.inl ⟨f,by simpa [Nat.add_comm] using join0 h1 hf⟩
        · obtain ⟨k,b,v,u,hk,hkn,hret,hv,hr⟩ := h
          obtain ⟨t',ht',hb,hout⟩ := hcont hr
          have h2 : run0 p (1+k) (cfg q w L) = some (cfg b (y::v) L) :=
            join0 h1 hret
          have hty : typeOf d z (y::v) = some t' := by simp [typeOf,hv,ht']
          rcases ih (n-k) (by omega) b t' (y::v) L hty hb with h | h
          · obtain ⟨f,hf⟩ := h
            exact Or.inl ⟨f,by simpa only [show 1+k+(n-k)=n+1 by omega] using join0 h2 hf⟩
          · obtain ⟨l,c,v',u',hl,hln,hret',hv',hr'⟩ := h
            exact Or.inr ⟨1+k+l,c,v',u',by omega,by omega,join0 h2 hret',hv',hout hr'⟩

/-- At the left frontier, [] and [false] give identical first steps.
This allows the exact original sparse zipper (without normalizing its lists)
to be used after each return. -/
theorem rootStep (p : PartialMachine) (q : Fin 6) (w : List Bool) :
    step0 p ⟨q,[],w⟩ = step0 p (cfg q (false::w) []) := by
  unfold step0 cfg
  cases h : (p (q,false)).bind id with
  | none => rfl
  | some mv => cases hr : mv.right <;> simp [h,move0,hr]

theorem rootRun (p : PartialMachine) (q : Fin 6) (w : List Bool) (n : Nat) :
    run0 p (n+1) ⟨q,[],w⟩ = run0 p (n+1) (cfg q (false::w) []) := by
  simp only [run0,rootStep]

theorem rootLive {α : Type} {p : PartialMachine} {d : Bool → α → Option α} {z : α}
    (C : Cert p d z) (n : Nat) (q : Fin 6) (s : α) (w : List Bool)
    (ht : typeOf d z (false::w) = some s) (hs : C.root q s) :
    ∃ f, run0 p n ⟨q,[],w⟩ = some f := by
  induction n using Nat.strongRecOn generalizing q s w with
  | ind n ih =>
    cases n with
    | zero => exact ⟨_,rfl⟩
    | succ n =>
      rcases excursionPrefix C (n+1) q s (false::w) [] ht (C.rootSafe hs) with h | h
      · obtain ⟨f,hf⟩ := h
        exact ⟨f,(rootRun p q w n).trans hf⟩
      · obtain ⟨k,b,v,t,hk,hkn,hr,hv,hrt⟩ := h
        obtain ⟨u,hu,hrs⟩ := C.rootNext hs hrt
        have ht' : typeOf d z (false::v) = some u := by simp [typeOf,hv,hu]
        have hr' : run0 p k ⟨q,[],w⟩ = some ⟨b,[],v⟩ := by
          cases k with
          | zero => omega
          | succ k => exact (rootRun p q w k).trans hr
        obtain ⟨f,hf⟩ := ih (n+1-k) (by omega) b u v ht' hrs
        exact ⟨f,by simpa only [show k+(n+1-k)=n+1 by omega] using join0 hr' hf⟩

theorem blankLive {α : Type} {p : PartialMachine} {d : Bool → α → Option α} {z : α}
    (C : Cert p d z) (n : Nat) : ∃ f, run0 p n ⟨0,[],[]⟩ = some f :=
  rootLive C n 0 z [] (by simp [typeOf,C.blank]) C.initial

structure Data (n : Nat) where
  z : Fin n
  d : Bool → Fin n → Option (Fin n)
  safe : Fin 6 → Fin n → Bool
  ret : Fin 6 → Fin n → List (Fin 6 × Fin n)
  root : Fin 6 → Fin n → Bool

def Data.rootOK {n : Nat} (D : Data n) (q : Fin 6) (s : Fin n) : Bool :=
  D.safe q s && (D.ret q s).all (fun (b,t) =>
    match D.d false t with
    | none => false
    | some u => D.root b u)

def Data.actionOK {n : Nat} (D : Data n) (p : PartialMachine)
    (q : Fin 6) (s : Fin n) (x : Bool) (t : Fin n) : Bool :=
  if D.d x t = some s then
  match p (q,x) with
  | some (some ⟨y,false,a⟩) =>
    match D.d y t with
    | none => false
    | some u => (D.ret q s).contains (a,u)
  | some (some ⟨y,true,a⟩) =>
    D.safe a t && (D.ret a t).all (fun (b,u) =>
      match D.d y u with
      | none => false
      | some v => D.safe b v && (D.ret b v).all ((D.ret q s).contains ·))
  | _ => false
  else true

def Data.check {n : Nat} (D : Data n) (p : PartialMachine) : Bool :=
  (D.d false D.z == some D.z) && D.root 0 D.z &&
    (List.finRange 6).all (fun q => (List.finRange n).all (fun s =>
      (if D.root q s then D.rootOK q s else true) &&
      (if D.safe q s then
        (List.finRange n).all (fun t => D.actionOK p q s false t && D.actionOK p q s true t)
        else true)))

theorem Data.rootOK_sound {n : Nat} {D : Data n} {q : Fin 6} {s : Fin n}
    (h : D.rootOK q s = true) :
    D.safe q s = true ∧
    ∀ {b t}, (b,t) ∈ D.ret q s →
      ∃ u, D.d false t = some u ∧ D.root b u = true := by
  simp only [Data.rootOK,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨h.1,?_⟩
  intro b t ht
  have H := h.2 (b,t) ht
  cases e : D.d false t with
  | none => simp [e] at H
  | some u => exact ⟨u,rfl,by simpa [e] using H⟩

theorem Data.actionOK_defined {n : Nat} {D : Data n} {p : PartialMachine}
    {q : Fin 6} {s t : Fin n} {x : Bool}
    (hd : D.d x t = some s) (h : D.actionOK p q s x t = true) :
    ∃ mv, p (q,x) = some (some mv) := by
  simp only [Data.actionOK,hd,ite_eq_left] at h
  cases e : p (q,x) with
  | none => simp [e] at h
  | some o =>
    cases o with
    | none => simp [e] at h
    | some mv => exact ⟨mv,rfl⟩

theorem Data.actionOK_left {n : Nat} {D : Data n} {p : PartialMachine}
    {q a : Fin 6} {s t : Fin n} {x y : Bool}
    (hd : D.d x t = some s) (hm : p (q,x) = some (some ⟨y,false,a⟩))
    (h : D.actionOK p q s x t = true) :
    ∃ u, D.d y t = some u ∧ (a,u) ∈ D.ret q s := by
  simp only [Data.actionOK,hd,ite_eq_left,hm] at h
  cases e : D.d y t with
  | none => simp [e] at h
  | some u => exact ⟨u,rfl,by simpa [e] using h⟩

theorem Data.actionOK_right {n : Nat} {D : Data n} {p : PartialMachine}
    {q a : Fin 6} {s t : Fin n} {x y : Bool}
    (hd : D.d x t = some s) (hm : p (q,x) = some (some ⟨y,true,a⟩))
    (h : D.actionOK p q s x t = true) :
    D.safe a t = true ∧ ∀ {b u}, (b,u) ∈ D.ret a t →
      ∃ v, D.d y u = some v ∧ D.safe b v = true ∧
        ∀ {c w}, (c,w) ∈ D.ret b v → (c,w) ∈ D.ret q s := by
  simp only [Data.actionOK,hd,ite_eq_left,hm,
    Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨h.1,?_⟩
  intro b u hu
  have H := h.2 (b,u) hu
  cases e : D.d y u with
  | none => simp [e] at H
  | some v =>
    simp [e,List.all_eq_true] at H
    exact ⟨v,rfl,H.1,fun {c w} h => H.2 c w h⟩

def Data.toCert {n : Nat} (D : Data n) (p : PartialMachine)
    (h : D.check p = true) : Cert p D.d D.z := by
  simp only [Data.check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have hr : ∀ q s, D.root q s = true → D.rootOK q s = true := by
    intro q s hroot
    have H := h.2 q (by simp) s (by simp)
    simpa [hroot] using H.1
  have ha : ∀ q s x t, D.safe q s = true → D.actionOK p q s x t = true := by
    intro q s x t hs
    have H := h.2 q (by simp) s (by simp)
    have H' := H.2
    simp [hs,List.all_eq_true] at H'
    cases x
    · exact (H' t).1
    · exact (H' t).2
  exact {
    safe := fun q s => D.safe q s = true
    ret := fun q s b t => (b,t) ∈ D.ret q s
    root := fun q s => D.root q s = true
    blank := h.1.1
    initial := h.1.2
    rootSafe := fun h => (Data.rootOK_sound (hr _ _ h)).1
    rootNext := fun h hret => (Data.rootOK_sound (hr _ _ h)).2 hret
    defined := fun hs hd => Data.actionOK_defined hd (ha _ _ _ _ hs)
    left := fun hs hd hm => Data.actionOK_left hd hm (ha _ _ _ _ hs)
    right := fun hs hd hm => Data.actionOK_right hd hm (ha _ _ _ _ hs)
  }

theorem Data.blankLive {n : Nat} (D : Data n) (p : PartialMachine)
    (h : D.check p = true) (k : Nat) : ∃ f, run0 p k ⟨0,[],[]⟩ = some f :=
  RecursiveExcursion.blankLive (D.toCert p h) k

open Agent50Zipper
theorem Data.never {n : Nat} (D : Data n) (p : PartialMachine)
    (h : D.check p = true) (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro k
  obtain ⟨f,hf⟩ := D.blankLive p h k
  have hz : (zrun p k Agent31Pump.start).map project = some f :=
    (run_project p k Agent31Pump.start).trans hf
  cases hrun : zrun p k Agent31Pump.start with
  | none => simp [hrun] at hz
  | some z =>
    have H := zrun_sound p m hm k Agent31Pump.start z hrun
    rw [start_embed] at H
    rw [H]
    rfl

#print axioms excursionPrefix
#print axioms rootLive
#print axioms blankLive
#print axioms Data.toCert
#print axioms Data.blankLive
#print axioms Data.never
end BB6Coverage.Agent16.RecursiveExcursion
