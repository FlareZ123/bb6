import BinaryGrowthCore

namespace BB6.Agent10F22P111WordSafety
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev W := List Bool

inductive Act where
  | ret (out : W)
  | call (out : W)
  | pushF (out : W) (f : Nat)
  | bad
  deriving DecidableEq, Repr

abbrev Rule := W × Act

def rules : List Rule := [
  ([false,false,false], .ret [false,false,true]),
  ([false,false,true], .ret [false,true,true]),
  ([false,true,false], .pushF [true] 2),
  ([false,true,true,false], .ret [false,true,false,false]),
  ([true,false,false,false], .ret [true,false,false,true]),
  ([true,false,false,true], .ret [true,false,true,true]),
  ([true,false,true,false], .pushF [true] 3),
  ([true,false,true,true,false], .ret [true,false,true,false,false]),
  ([true,true,false,false,false], .pushF [true,false,false,true] 4),
  ([true,true,false,false,true], .pushF [true,false,true,true] 4),
  ([true,true,false,true,false], .pushF [true] 7),
  ([true,true,false,true,true,false], .pushF [true,false,true,false,false] 4),
  ([true,true,true,false,false,false], .pushF [true,false,false,true] 8),
  ([true,true,true,false,false,true], .pushF [true,false,true,true] 8),
  ([true,true,true,false,true,false], .pushF [true] 9),
  ([true,true,true,false,true,true,false], .pushF [true,false,true,false,false] 8),
  ([false,true,true,true], .bad),
  ([true,false,true,true,true], .bad),
  ([true,true,false,true,true,true], .bad),
  ([true,true,true,false,true,true,true], .bad),
  ([true,true,true,true], .bad)]

def retAct : Nat → Act
  | 0 => .ret [false,true,false]
  | 1 => .ret [true,false,true,false]
  | 2 => .ret [false,false]
  | 3 => .ret [true,false,false]
  | 4 => .ret [false]
  | 5 => .ret [false,true,false,false]
  | 6 => .pushF [true] 5
  | 7 => .pushF [true,false,false] 4
  | 8 => .ret [true,false]
  | 9 => .pushF [true,false,false] 8
  | 10 => .call [true,false]
  | _ => .bad

structure Row where
  z : List Nat
  o : List Nat
  term : Bool
  deriving Inhabited

structure Cert where
  nfa : Nat → Row
  pops : Nat → List (Nat × Nat)
  pushes : Nat → Nat → Option Nat
  size : Nat
  blank : Nat

def row (c : Cert) (p : Nat) : Row := c.nfa p
def term (c : Cert) (p : Nat) : Bool := (row c p).term
def edge (c : Cert) (p : Nat) (b : Bool) : List Nat :=
  if b then (row c p).o else (row c p).z ++ (if term c p then [c.blank] else [])
def pop (c : Cert) (d : Nat) := c.pops d
def push (c : Cert) (d f : Nat) : Option Nat := c.pushes d f

def walk (c : Cert) (p : Nat) : W → List Nat
  | [] => [p]
  | b::w => (edge c p b).flatMap (fun q => walk c q w)

def Accept (c : Cert) (p : Nat) (w : W) : Prop :=
  ∃ q, q ∈ walk c p w ∧ term c q = true

def acceptB (c : Cert) (p : Nat) (w : W) : Bool :=
  (walk c p w).any (term c)

theorem accept_iff (c : Cert) (p : Nat) (w : W) :
    acceptB c p w = true ↔ Accept c p w := by
  exact List.any_eq_true

theorem walkAppend (c : Cert) (p : Nat) (u v : W) (q : Nat) :
    q ∈ walk c p (u++v) ↔ ∃ z, z ∈ walk c p u ∧ q ∈ walk c z v := by
  induction u generalizing p with
  | nil => simp [walk]
  | cons a u ih =>
    simp only [List.cons_append,walk,List.mem_flatMap]
    constructor
    · rintro ⟨y,hy,hq⟩
      obtain ⟨z,hz,hv⟩ := (ih y).mp hq
      exact ⟨z,⟨y,hy,hz⟩,hv⟩
    · rintro ⟨z,⟨y,hy,hz⟩,hv⟩
      exact ⟨y,hy,(ih y).mpr ⟨z,hz,hv⟩⟩

theorem acceptAppend (c : Cert) (p : Nat) (u v : W) :
    Accept c p (u++v) ↔ ∃ q ∈ walk c p u, Accept c q v := by
  constructor
  · rintro ⟨f,hf,ht⟩
    obtain ⟨q,hq,hv⟩ := (walkAppend c p u v f).mp hf
    exact ⟨q,hq,f,hv,ht⟩
  · rintro ⟨q,hq,f,hf,ht⟩
    exact ⟨f,(walkAppend c p u v f).mpr ⟨q,hq,hf⟩,ht⟩

def subset (c : Cert) (t s : Nat) : Bool :=
  (!(term c s) || term c t) &&
  ((edge c s false).all (fun q => (edge c t false).contains q)) &&
  ((edge c s true).all (fun q => (edge c t true).contains q))

theorem subset_sound {c : Cert} {t s : Nat} {w : W}
    (h : subset c t s = true) (ha : Accept c s w) : Accept c t w := by
  simp only [subset,Bool.and_eq_true] at h
  obtain ⟨⟨ht,hz⟩,ho⟩ := h
  cases w with
  | nil =>
    obtain ⟨q,hq,hf⟩ := ha
    simp [walk] at hq
    subst q
    simp [hf] at ht
    exact ⟨t,by simp [walk],ht⟩
  | cons b w =>
    obtain ⟨q,hq,hf⟩ := ha
    obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
    have he : p ∈ edge c t b := by
      cases b
      · exact List.contains_iff_mem.mp ((List.all_eq_true.mp hz) p hp)
      · exact List.contains_iff_mem.mp ((List.all_eq_true.mp ho) p hp)
    exact ⟨q,List.mem_flatMap.mpr ⟨p,he,hq⟩,hf⟩

def carry (c : Cert) (q : Nat) (out : W) (s : Nat) : Bool :=
  (walk c q out).any (fun t => subset c t s)

theorem carry_sound {c : Cert} {q s : Nat} {out w : W}
    (h : carry c q out s = true) (hw : Accept c s w) :
    Accept c q (out++w) := by
  obtain ⟨t,ht,hs⟩ := List.any_eq_true.mp h
  exact (acceptAppend c q out w).mpr ⟨t,ht,subset_sound hs hw⟩

def actionCheck (c : Cert) (d : Nat) (a : Act) (s : Nat) : Bool :=
  match a with
  | .ret out => carry c (3*d+1) out s
  | .call out => carry c (3*d) out s
  | .pushF out f =>
    match push c d f with
    | none => false
    | some e => (decide (e < c.size) && (pop c e).contains (f,d)) &&
                carry c (3*e) out s
  | .bad => false

def Post (c : Cert) (d : Nat) (a : Act) (w : W) : Prop :=
  match a with
  | .ret out => Accept c (3*d+1) (out++w)
  | .call out => Accept c (3*d) (out++w)
  | .pushF out f => ∃ e, e < c.size ∧ (f,d) ∈ pop c e ∧ Accept c (3*e) (out++w)
  | .bad => False

theorem action_sound {c : Cert} {d s : Nat} {a : Act} {w : W}
    (h : actionCheck c d a s = true) (hw : Accept c s w) : Post c d a w := by
  cases a with
  | ret out => exact carry_sound h hw
  | call out => exact carry_sound h hw
  | bad => contradiction
  | pushF out f =>
    unfold actionCheck at h
    cases hp : push c d f with
    | none => simp [hp] at h
    | some e =>
      simp only [hp,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
      exact ⟨e,h.1.1,h.1.2,carry_sound h.2 hw⟩

def checkCall (c : Cert) (d : Nat) (r : Rule) : Bool :=
  (walk c (3*d) r.1).all (actionCheck c d r.2)

def active (c : Cert) (p : Nat) : Bool :=
  term c p || !(edge c p false).isEmpty || !(edge c p true).isEmpty

theorem active_of_accept {c : Cert} {p : Nat} {w : W}
    (h : Accept c p w) : active c p = true := by
  obtain ⟨q,hq,ht⟩ := h
  cases w with
  | nil =>
    simp [walk] at hq
    subst q
    simp [active,ht]
  | cons b w =>
    obtain ⟨s,hs,_⟩ := List.mem_flatMap.mp hq
    have hn : (edge c p b).isEmpty = false := by
      cases he : edge c p b with
      | nil => simp [he] at hs
      | cons a l => rfl
    cases b <;> simp [active,hn]

def checkRet (c : Cert) (d : Nat) : Bool :=
  !active c (3*d+1) ||
    (pop c d).all (fun (f,e) => actionCheck c e (retAct f) (3*d+1))

def checkDesc (c : Cert) (d : Nat) : Bool :=
  rules.all (checkCall c d) && checkRet c d

def Checked (c : Cert) : Prop := ∀ d, d < c.size → checkDesc c d = true

theorem call_sound {c : Cert} {d : Nat} {r : Rule} {w : W}
    (hc : Checked c) (hd : d < c.size) (hr : r ∈ rules)
    (hw : Accept c (3*d) (r.1++w)) : Post c d r.2 w := by
  have hh := hc d hd
  have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).1 r hr
  obtain ⟨s,hs,h⟩ := (acceptAppend c (3*d) r.1 w).mp hw
  exact action_sound (List.all_eq_true.mp ha s hs) h

theorem ret_sound {c : Cert} {d f e : Nat} {w : W}
    (hc : Checked c) (hd : d < c.size) (hr : (f,e) ∈ pop c d)
    (hw : Accept c (3*d+1) w) : Post c e (retAct f) w := by
  have hh := (Bool.and_eq_true_iff.mp (hc d hd)).2
  simp only [checkRet,active_of_accept hw,Bool.not_true,Bool.false_or] at hh
  exact action_sound (List.all_eq_true.mp hh (f,e) hr) hw

theorem pad_accept {c : Cert} (hb : term c c.blank = true) {p : Nat} {w : W}
    (h : Accept c p w) (n : Nat) : Accept c p (w++List.replicate n false) := by
  obtain ⟨q,hq,ht⟩ := h
  apply (acceptAppend c p w _).mpr
  refine ⟨q,hq,?_⟩
  clear hq
  induction n generalizing q with
  | zero => exact ⟨q,by simp [walk],ht⟩
  | succ n ih =>
    have he : c.blank ∈ edge c q false := by simp [edge,ht]
    obtain ⟨s,hs,hs'⟩ := ih c.blank hb
    exact ⟨s,List.mem_flatMap.mpr ⟨c.blank,he,hs⟩,hs'⟩

#print axioms call_sound
#print axioms ret_sound
#print axioms pad_accept
end BB6.Agent10F22P111WordSafety
