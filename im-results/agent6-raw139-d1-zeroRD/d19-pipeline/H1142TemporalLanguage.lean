import H1142PartialCrossing

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

theorem RCellPlan.append {b c e : Bool} {near far near' far' : List Pair} {v v' : Nat}
    (h : RCellPlan b near far c v) (g : RCellPlan c near' far' e v') :
    RCellPlan b (near++near') (far++far') e (v+v') := by
  induction h with
  | nil b => simpa using g
  | @near b c a z near far n ha hp ih =>
    simpa only [List.cons_append,show n+1+v'=n+v'+1 by omega] using RCellPlan.near ha (ih g)
  | @far b c a z x y near far n ha hp ih =>
    have H := ih g
    change RCellPlan (!b) ((y,z)::(near++near')) (far++far') e (n+v') at H
    rw [show n+1+v'=n+v'+1 by omega]
    exact RCellPlan.far ha H

/-- Prefix-closed regular language on temporal state pairs; undefined
edges reject and all defined states accept. -/
structure TemporalDFA (D : Type) where
  root : D
  step : D → Pair → Option D

def TemporalDFA.read {D : Type} (A : TemporalDFA D) (s : D) : List Pair → Option D
  | [] => some s
  | x::xs => (A.step s x).bind (fun t => A.read t xs)

def TemporalDFA.lang {D : Type} (A : TemporalDFA D) (w : List Pair) : Prop :=
  ∃ t, A.read A.root w = some t

theorem TemporalDFA.read_append {D : Type} (A : TemporalDFA D) (s : D) (u v : List Pair) :
    A.read s (u++v) = (A.read s u).bind (fun t => A.read t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,TemporalDFA.read]
    cases h : A.step s x <;> simp [h,ih]

/-- A finite proof of regular-language inclusion in a one-cell preimage.
A vertex records a set of possible far DFA states and current cell bits.
Only witnessed successors are needed: the set can be a strict subset of
all possible far behaviors. This is stronger than an online deterministic
strategy, because different near words may use different local plans. -/
structure TemporalInclusion {D E : Type} (A : TemporalDFA D) (B : TemporalDFA E) (b : Bool) (V : Type) where
  start : V
  near : V → D
  possible : V → List (Bool × E)
  near_start : near start = A.root
  initial : ∀ c t, (c,t) ∈ possible start → c=b ∧ t=B.root
  nonempty : ∀ v, possible v ≠ []
  next : V → Pair → V
  near_step : ∀ v x t, A.step (near v) x = some t → near (next v x) = t
  witness : ∀ v x t c e, A.step (near v) x = some t →
    (c,e) ∈ possible (next v x) →
    ∃ b' e' far n, (b',e') ∈ possible v ∧
      B.read e' far = some e ∧ RCellPlan b' [x] far c n

/-- The witness condition is a backward simulation of the reachable
subset construction. Induction on the *near word* obtains a compatible
far word for every member of each successor set. -/
theorem TemporalInclusion.extend {D E V : Type} {A : TemporalDFA D} {B : TemporalDFA E} {b : Bool}
    (C : TemporalInclusion A B b V) (w : List Pair) (v : V)
    (h : ∀ c t, (c,t) ∈ C.possible v →
      ∃ far n, B.read B.root far = some t ∧ RCellPlan b w far c n)
    (x : Pair) {t : D} (hs : A.step (C.near v) x = some t) :
    ∀ c e, (c,e) ∈ C.possible (C.next v x) →
      ∃ far n, B.read B.root far = some e ∧ RCellPlan b (w++[x]) far c n := by
  intro c e hm
  obtain ⟨b',e',far,n,hp,hr,hplan⟩ := C.witness v x t c e hs hm
  obtain ⟨pre,m,hpre,hpplan⟩ := h b' e' hp
  refine ⟨pre++far,m+n,?_,hpplan.append hplan⟩
  rw [B.read_append,hpre]; exact hr

theorem TemporalInclusion.run {D E V : Type} {A : TemporalDFA D} {B : TemporalDFA E} {b : Bool}
    (C : TemporalInclusion A B b V) (pre w : List Pair) (v : V) {t : D}
    (hr : A.read (C.near v) w = some t)
    (h : ∀ c e, (c,e) ∈ C.possible v →
      ∃ far n, B.read B.root far = some e ∧ RCellPlan b pre far c n) :
    ∃ far c n, B.lang far ∧ RCellPlan b (pre++w) far c n := by
  induction w generalizing v pre with
  | nil =>
    cases hp : C.possible v with
    | nil => exact False.elim (C.nonempty v hp)
    | cons ce xs =>
      obtain ⟨far,n,hfar,hplan⟩ := h ce.1 ce.2 (by simp [hp])
      exact ⟨far,ce.1,n,⟨ce.2,hfar⟩,by simpa using hplan⟩
  | cons x xs ih =>
    simp only [TemporalDFA.read] at hr
    cases hs : A.step (C.near v) x with
    | none => rw [hs] at hr; contradiction
    | some t' =>
      rw [hs] at hr
      have H : A.read (C.near (C.next v x)) xs = some t := by
        rw [C.near_step v x t' hs]; exact hr
      obtain ⟨far,c,n,hf,hp⟩ := ih (pre++[x]) (C.next v x) H (C.extend pre v h x hs)
      exact ⟨far,c,n,hf,by simpa only [List.append_assoc,List.singleton_append] using hp⟩

theorem TemporalInclusion.sound {D E V : Type} {A : TemporalDFA D} {B : TemporalDFA E} {b : Bool}
    (C : TemporalInclusion A B b V) (near : List Pair) (h : A.lang near) :
    ∃ far c n, B.lang far ∧ RCellPlan b near far c n := by
  obtain ⟨t,ht⟩ := h
  have hr : A.read (C.near C.start) near = some t := by rw [C.near_start]; exact ht
  have hinit : ∀ c e, (c,e) ∈ C.possible C.start →
      ∃ far n, B.read B.root far = some e ∧ RCellPlan b [] far c n := by
    intro c e hm
    obtain ⟨rfl,rfl⟩ := C.initial c e hm
    exact ⟨[],0,rfl,RCellPlan.nil _⟩
  simpa only [List.nil_append] using C.run [] near C.start hr hinit

theorem TemporalInclusion.blank_closed {D V : Type} {A : TemporalDFA D}
    (C : TemporalInclusion A A false V) : BlankClosed A.lang := C.sound

#print axioms TemporalInclusion.sound
#print axioms TemporalInclusion.blank_closed
end BB6.Agent6H1142.Interaction
