import BB6Coverage
namespace BB6.RosterMerge
open BB6.Coverage
structure RelCfg where
  q : Fin 6
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr
def get (l : List Bool) (n : Nat) : Bool := l[n]?.getD false
def push (b : Bool) (l : List Bool) : List Bool :=
  if b = false ∧ l = [] then [] else b :: l
@[simp] theorem get_push_zero (b : Bool) (l : List Bool) : get (push b l) 0 = b := by
  cases b <;> cases l <;> rfl
@[simp] theorem get_push_succ (b : Bool) (l : List Bool) (n : Nat) :
    get (push b l) (n+1) = get l n := by
  cases b <;> cases l <;> simp [push,get]
@[simp] theorem get_tail (l : List Bool) (n : Nat) : get l.tail n = get l (n+1) := by
  cases l <;> simp [get]
def move (c : RelCfg) (w d : Bool) (q : Fin 6) : RelCfg :=
  if d then ⟨q,push w c.l,c.r.tail⟩
  else ⟨q,c.l.tail,push (get c.l 0) (push w c.r.tail)⟩
def step (m : SimpleMachine) (c : RelCfg) : Option RelCfg :=
  (m c.q (get c.r 0)).map fun (w,d,q) => move c w d q
def runR (m : SimpleMachine) (n : Nat) (c : Option RelCfg) : Option RelCfg :=
  match n with
  | 0 => c
  | n+1 => (runR m n c).bind (step m)
def root (q : Fin 6) : RelCfg := ⟨q,[],[]⟩
def leftPos (h : Int) (flip : Bool) (n : Nat) : Int :=
  if flip then h + (Int.ofNat n + 1) else h - (Int.ofNat n + 1)
def rightPos (h : Int) (flip : Bool) (n : Nat) : Int :=
  if flip then h - Int.ofNat n else h + Int.ofNat n
def agrees (f : Fin 6 → Fin 6) (flip : Bool) (c : BB6.Coverage.Config) (z : RelCfg) : Prop :=
  f c.state = z.q ∧
  (∀ n, c.tape (leftPos c.head flip n) = get z.l n) ∧
  (∀ n, c.tape (rightPos c.head flip n) = get z.r n)
def transform (f : Fin 6 → Fin 6) (flip : Bool) (i : SimpleInstruction) : SimpleInstruction :=
  i.map fun (w,d,q) => (w,d != flip,f q)
def conjugates (m t : SimpleMachine) (f : Fin 6 → Fin 6) (flip : Bool) : Prop :=
  ∀ q b, t (f q) b = transform f flip (m q b)
private theorem read_agrees (f : Fin 6 → Fin 6) (flip : Bool)
    (c : BB6.Coverage.Config) (z : RelCfg) (h : agrees f flip c z) :
    c.tape c.head = get z.r 0 := by
  have h0 := h.2.2 0
  cases flip <;> simpa [rightPos] using h0
private def physicalMove (c : BB6.Coverage.Config) (w d : Bool) (q : Fin 6) : BB6.Coverage.Config :=
  ⟨q, if d then c.head+1 else c.head-1,fun p => if p=c.head then w else c.tape p⟩
private theorem move_agrees (f : Fin 6 → Fin 6) (flip : Bool)
    (c : BB6.Coverage.Config) (z : RelCfg) (w d : Bool) (q : Fin 6)
    (h : agrees f flip c z) :
    agrees f flip (physicalMove c w d q) (move z w (d != flip) (f q)) := by
  rcases h with ⟨hq,hl,hr⟩
  cases flip <;> cases d <;> constructor
  all_goals try rfl
  all_goals constructor
  all_goals intro n
  all_goals cases n <;> simp [physicalMove,move,leftPos,rightPos] at *
  all_goals try split <;> try omega
  all_goals try (rename_i n hne; cases n <;> simp at *)
  all_goals first
    | rfl
    | omega
    | (rw [← hl] <;> congr 1 <;> omega)
    | (rw [← hr] <;> congr 1 <;> omega)
def OptionAgrees (f : Fin 6 → Fin 6) (flip : Bool)
    (c : Option BB6.Coverage.Config) (z : Option RelCfg) : Prop :=
  match c,z with
  | none, none => True
  | some c, some z => agrees f flip c z
  | _,_ => False
private theorem step_agrees (m t : SimpleMachine) (f : Fin 6 → Fin 6) (flip : Bool)
    (hconj : conjugates m t f flip)
    (c : BB6.Coverage.Config) (z : RelCfg) (h : agrees f flip c z) :
    OptionAgrees f flip (tick m c) (step t z) := by
  have he := hconj c.state (c.tape c.head)
  rw [h.1,read_agrees f flip c z h] at he
  unfold tick step
  rw [read_agrees f flip c z h, he]
  cases hm : m c.state (get z.r 0) with
  | none => trivial
  | some i =>
    rcases i with ⟨w,d,q⟩
    exact move_agrees f flip c z w d q h
theorem run_agrees (m t : SimpleMachine) (f : Fin 6 → Fin 6) (flip : Bool)
    (hconj : conjugates m t f flip) (n : Nat) :
    OptionAgrees f flip (BB6.Coverage.run (tick m) n) (runR t n (some (root (f 0)))) := by
  induction n with
  | zero =>
    change agrees f flip BB6.Coverage.blank (root (f 0))
    exact ⟨rfl,fun n => by cases n <;> rfl,fun n => by cases n <;> rfl⟩
  | succ n ih =>
    rw [BB6.Coverage.run,runR]
    cases hc : BB6.Coverage.run (tick m) n <;>
      cases hz : runR t n (some (root (f 0))) <;>
      rw [hc,hz] at ih <;> try contradiction
    · trivial
    · exact step_agrees m t f flip hconj _ _ ih
theorem same_live (m t : SimpleMachine) (f : Fin 6 → Fin 6) (flip : Bool)
    (hconj : conjugates m t f flip) (n : Nat) :
    (BB6.Coverage.run (tick m) n).isSome = (runR t n (some (root (f 0)))).isSome := by
  have h := run_agrees m t f flip hconj n
  cases hc : BB6.Coverage.run (tick m) n <;>
    cases hz : runR t n (some (root (f 0))) <;> rw [hc,hz] at h <;> simp [OptionAgrees] at h <;> rfl
theorem runR_add (t : SimpleMachine) (a b : Nat) (c : Option RelCfg) :
    runR t (a+b) c = runR t b (runR t a c) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,runR,runR,ih]
@[simp] theorem runR_none (t : SimpleMachine) (a : Nat) : runR t a none = none := by
  induction a with
  | zero => rfl
  | succ a ih => simp [runR,ih]
theorem prefix_live (t : SimpleMachine) (a k : Nat) (c : Option RelCfg) (z : RelCfg)
    (h : runR t a c = some z) (hk : k≤a) : (runR t k c).isSome = true := by
  cases e : runR t k c with
  | some z => rfl
  | none =>
    have hsum : a=k+(a-k) := by omega
    rw [hsum,runR_add,e,runR_none] at h
    contradiction
def RHalt (t : SimpleMachine) (c : Option RelCfg) (n : Nat) : Prop :=
  (runR t n c).isSome = false ∧ ∀ k<n, (runR t k c).isSome = true
theorem source_halt_iff (m t : SimpleMachine) (f : Fin 6 → Fin 6) (flip : Bool)
    (hconj : conjugates m t f flip) (n : Nat) :
    HaltsAt (tick m) n ↔ RHalt t (some (root (f 0))) n := by
  have same := same_live m t f flip hconj
  unfold HaltsAt RHalt
  have hn : (BB6.Coverage.run (tick m) n).isNone = true ↔
      (runR t n (some (root (f 0)))).isSome = false := by
    rw [← same n]
    cases BB6.Coverage.run (tick m) n <;> simp
  rw [hn]
  constructor
  · intro h
    exact ⟨h.1,fun k hk => (same k).symm.trans (h.2 k hk)⟩
  · intro h
    exact ⟨h.1,fun k hk => (same k).trans (h.2 k hk)⟩
theorem halt_after_prefix (t : SimpleMachine) (c : Option RelCfg) (a : Nat) (z : RelCfg)
    (h : runR t a c = some z) (n : Nat) :
    RHalt t c (a+n) ↔ RHalt t (some z) n := by
  unfold RHalt
  rw [runR_add,h]
  constructor
  · intro hh
    refine ⟨hh.1,fun k hk => ?_⟩
    have e := hh.2 (a+k) (by omega)
    rw [runR_add,h] at e
    exact e
  · intro hh
    refine ⟨hh.1,fun k hk => ?_⟩
    by_cases hka : k≤a
    · exact prefix_live t a k c z h hka
    · have e : k=a+(k-a) := by omega
      rw [e,runR_add,h]
      exact hh.2 (k-a) (by omega)
theorem merge_halt (m₁ m₂ t : SimpleMachine) (f₁ f₂ : Fin 6 → Fin 6) (flip₁ flip₂ : Bool)
    (hc₁ : conjugates m₁ t f₁ flip₁) (hc₂ : conjugates m₂ t f₂ flip₂)
    (a b : Nat) (z : RelCfg)
    (h₁ : runR t a (some (root (f₁ 0))) = some z)
    (h₂ : runR t b (some (root (f₂ 0))) = some z)
    (n : Nat) :
    HaltsAt (tick m₁) (a+n) ↔ HaltsAt (tick m₂) (b+n) :=
  (source_halt_iff m₁ t f₁ flip₁ hc₁ _).trans
    ((halt_after_prefix t _ a z h₁ n).trans
      ((halt_after_prefix t _ b z h₂ n).symm.trans
        (source_halt_iff m₂ t f₂ flip₂ hc₂ _).symm))
theorem merge_dominates (m₁ m₂ t : SimpleMachine) (f₁ f₂ : Fin 6 → Fin 6)
    (flip₁ flip₂ : Bool) (hc₁ : conjugates m₁ t f₁ flip₁) (hc₂ : conjugates m₂ t f₂ flip₂)
    (a b : Nat) (z : RelCfg)
    (h₁ : runR t a (some (root (f₁ 0))) = some z)
    (h₂ : runR t b (some (root (f₂ 0))) = some z)
    (n : Nat) (hh : HaltsAt (tick m₁) n) :
    ∃ k, HaltsAt (tick m₂) k ∧ (k : Int) - n = (b : Int) - a := by
  have hna : a < n := by
    by_cases hlt : a < n
    · exact hlt
    · have alive := prefix_live t a n _ z h₁ (by omega)
      have dead := ((source_halt_iff m₁ t f₁ flip₁ hc₁ n).mp hh).1
      simp [alive] at dead
  have he : n=a+(n-a) := by omega
  refine ⟨b+(n-a),?_,by omega⟩
  apply (merge_halt m₁ m₂ t f₁ f₂ flip₁ flip₂ hc₁ hc₂ a b z h₁ h₂ (n-a)).mp
  rwa [← he]
#print axioms merge_halt
#print axioms merge_dominates
end BB6.RosterMerge
