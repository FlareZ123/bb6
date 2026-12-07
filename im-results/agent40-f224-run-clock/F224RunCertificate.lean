import Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent40F224Runs

def toggleN : Nat → Bool → Bool
  | 0,g => g
  | n+1,g => !toggleN n g

def alt : Nat → Bool → List Bool
  | 0,_ => []
  | n+1,g => toggleN n g :: alt n g

def runWord : List Nat → List Bool
  | [] => []
  | a::as => List.replicate a true ++ false :: runWord as

/-- Completed zero-terminated runs and the unfinished count of ones. -/
def emit (p : Nat) : List Bool → List Nat × Nat
  | [] => ([],p)
  | true::xs => emit (p+1) xs
  | false::xs => let (w,q) := emit 0 xs; (p::w,q)

def blankOut (a : Nat) : List Nat :=
  let (w,p) := emit 0 (alt a true)
  w ++ [p,3]

def turn1Out (a b : Nat) : List Nat :=
  let (w,p) := emit 0 (alt a false)
  w ++ [p+3,b-2]

def turn2Out (a c : Nat) : List Nat :=
  let (w,p) := emit 0 (alt a true)
  w ++ [p,1,c]

def scanPrefix (a f : Nat) : List Nat :=
  let (w,p) := emit 0 (alt a false)
  w ++ [p+3+f]

def scanOut (a : Nat) (v : List Nat) : List Nat :=
  scanPrefix a (v.headD 0) ++ v.tail

/-- The complete run-level grammar, without an alphabet bound. `none`
    denotes the D1 query; short inputs include implicit blank padding. -/
inductive Eval : List Nat → Option (List Nat) → Prop
  | empty : Eval [] (some [0,3])
  | short1 (a : Nat) : Eval [a] (some (blankOut a))
  | short2 (a : Nat) : Eval [a,0] (some (blankOut a))
  | short3 (a : Nat) : Eval [a,0,0] (some (blankOut a))
  | turn1 (a b : Nat) (w : List Nat) (hb : 2 ≤ b) :
      Eval (a::b::w) (some (turn1Out a b ++ w))
  | turn2 (a c : Nat) (w : List Nat) (hc : 0 < c) :
      Eval (a::0::c::w) (some (turn2Out a c ++ w))
  | turn3 (a : Nat) (w : List Nat) :
      Eval (a::0::0::0::w) (some (blankOut a ++ w))
  | stop (a d : Nat) (w : List Nat) (hd : 0 < d) :
      Eval (a::0::0::d::w) none
  | scanBad (a : Nat) {w} : Eval w none → Eval (a::1::w) none
  | scanGood (a : Nat) {w v} : Eval w (some v) →
      Eval (a::1::w) (some (scanOut a v))

theorem eval_total (w : List Nat) : ∃ o, Eval w o := by
  match w with
  | [] => exact ⟨_,.empty⟩
  | [a] => exact ⟨_,.short1 a⟩
  | a::1::w =>
    obtain ⟨o,h⟩ := eval_total w
    cases o with
    | none => exact ⟨_,.scanBad a h⟩
    | some v => exact ⟨_,.scanGood a h⟩
  | a::(b+2)::w => exact ⟨_,.turn1 a (b+2) w (by omega)⟩
  | [a,0] => exact ⟨_,.short2 a⟩
  | a::0::(c+1)::w => exact ⟨_,.turn2 a (c+1) w (by omega)⟩
  | [a,0,0] => exact ⟨_,.short3 a⟩
  | a::0::0::0::w => exact ⟨_,.turn3 a w⟩
  | a::0::0::(d+1)::w => exact ⟨_,.stop a (d+1) w (by omega)⟩
termination_by w.length

theorem eval_nonempty {w v} (h : Eval w (some v)) : v ≠ [] := by
  cases h <;> simp [blankOut,turn1Out,turn2Out,scanOut,scanPrefix]

def Bounded (M : Nat) (w : List Nat) : Prop := ∀ x ∈ w, x ≤ M

@[simp] theorem bounded_nil (M : Nat) : Bounded M [] := by simp [Bounded]
@[simp] theorem bounded_cons (M a : Nat) (w : List Nat) :
    Bounded M (a::w) ↔ a ≤ M ∧ Bounded M w := by
  simp only [Bounded,List.mem_cons]
  constructor
  · intro h
    exact ⟨h a (.inl rfl),fun x hx => h x (.inr hx)⟩
  · rintro ⟨ha,hw⟩ x (rfl|hx)
    · exact ha
    · exact hw x hx

@[simp] theorem bounded_append (M : Nat) (u v : List Nat) :
    Bounded M (u++v) ↔ Bounded M u ∧ Bounded M v := by
  simp only [Bounded,List.mem_append]
  constructor
  · intro h
    exact ⟨fun x hx => h x (.inl hx),fun x hx => h x (.inr hx)⟩
  · rintro ⟨hu,hv⟩ x (hx|hx)
    · exact hu x hx
    · exact hv x hx

structure DFA (k : Nat) where
  start : Fin k
  next : Fin k → Nat → Fin k
  final : Fin k → Bool

/-- Read a run word right-to-left. -/
def DFA.read (d : DFA k) : List Nat → Fin k → Fin k
  | [],q => q
  | x::xs,q => d.next (d.read xs q) x

theorem DFA.read_append (d : DFA k) (u v : List Nat) (q : Fin k) :
    d.read (u++v) q = d.read u (d.read v q) := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [DFA.read,ih]

def DFA.state (d : DFA k) (w : List Nat) : Fin k := d.read w d.start
def DFA.accept (d : DFA k) (w : List Nat) : Prop := d.final (d.state w) = true

/-- `rel q f t` summarizes a successful output with first run f and
    reverse-DFA tail state t. `bad q` overapproximates either a D1 query
    or an output leaving the chosen finite alphabet. -/
structure Certificate (k : Nat) where
  rel : Fin k → Nat → Fin k → Bool
  bad : Fin k → Bool

def summarized (d : DFA k) (c : Certificate k) (M : Nat)
    (q : Fin k) (pref : List Nat) (t : Fin k) : Prop :=
  c.bad q = true ∨
    match pref with
    | [] => False
    | f::v => Bounded M (f::v) ∧ c.rel q f (d.read v t) = true

/-- Appending an arbitrary bounded tail to a summarized prefix is exact:
    the same tail state is used in each local obligation. -/
theorem summarized_append (d : DFA k) (c : Certificate k) (M : Nat)
    (q : Fin k) (pref w : List Nat)
    (h : summarized d c M q pref (d.state w))
    (hw : Bounded M w) :
    summarized d c M q (pref++w) d.start := by
  rcases h with hb | hg
  · exact .inl hb
  · cases pref with
    | nil => exact False.elim hg
    | cons f v =>
      right
      simp only [List.cons_append]
      exact ⟨(bounded_append M (f::v) w).2 ⟨hg.1,hw⟩,by
        rw [DFA.read_append]
        exact hg.2⟩

/-- Every quantifier in Valid ranges over finite indices. `summarized`
    checks the explicit finite prefix, not any unbounded tape word. -/
structure Valid (d : DFA k) (c : Certificate k) (M : Nat) : Prop where
  alphabet : 3 ≤ M
  seed : d.accept [3]
  reject : ∀ q, c.bad q = true → d.final q = false
  preserve : ∀ q t (f : Fin (M+1)), c.rel q f.val t = true →
    d.final q = true → d.final (d.next t f.val) = true
  empty : summarized d c M d.start [0,3] d.start
  short1 : ∀ a : Fin (M+1), summarized d c M (d.state [a.val]) (blankOut a.val) d.start
  short2 : ∀ a : Fin (M+1), summarized d c M (d.state [a.val,0]) (blankOut a.val) d.start
  short3 : ∀ a : Fin (M+1), summarized d c M (d.state [a.val,0,0]) (blankOut a.val) d.start
  turn1 : ∀ (a b : Fin (M+1)) (q : Fin k), 2 ≤ b.val →
    summarized d c M (d.read [a.val,b.val] q) (turn1Out a.val b.val) q
  turn2 : ∀ (a b : Fin (M+1)) (q : Fin k), 0 < b.val →
    summarized d c M (d.read [a.val,0,b.val] q) (turn2Out a.val b.val) q
  turn3 : ∀ (a : Fin (M+1)) (q : Fin k),
    summarized d c M (d.read [a.val,0,0,0] q) (blankOut a.val) q
  stop : ∀ (a b : Fin (M+1)) (q : Fin k), 0 < b.val →
    c.bad (d.read [a.val,0,0,b.val] q) = true
  scanBad : ∀ (a : Fin (M+1)) (q : Fin k), c.bad q = true →
    c.bad (d.read [a.val,1] q) = true
  scanGood : ∀ (a f : Fin (M+1)) (q t : Fin k), c.rel q f.val t = true →
    summarized d c M (d.read [a.val,1] q) (scanPrefix a.val f.val) t

def evalSummary (d : DFA k) (c : Certificate k) (M : Nat)
    (w : List Nat) (o : Option (List Nat)) : Prop :=
  match o with
  | none => c.bad (d.state w) = true
  | some v => summarized d c M (d.state w) v d.start

theorem eval_summary {d : DFA k} {c : Certificate k} {M}
    (h : Valid d c M) {w o} (he : Eval w o) (hw : Bounded M w) :
    evalSummary d c M w o := by
  induction he with
  | empty => exact h.empty
  | short1 a =>
    simp at hw
    exact h.short1 ⟨a,by omega⟩
  | short2 a =>
    simp at hw
    exact h.short2 ⟨a,by omega⟩
  | short3 a =>
    simp at hw
    exact h.short3 ⟨a,by omega⟩
  | turn1 a b w hb =>
    simp at hw
    exact summarized_append d c M _ _ w
      (h.turn1 ⟨a,by omega⟩ ⟨b,by omega⟩ (d.state w) hb) hw.2.2
  | turn2 a b w hb =>
    simp at hw
    exact summarized_append d c M _ _ w
      (h.turn2 ⟨a,by omega⟩ ⟨b,by omega⟩ (d.state w) hb) hw.2.2
  | turn3 a w =>
    simp at hw
    exact summarized_append d c M _ _ w
      (h.turn3 ⟨a,by omega⟩ (d.state w)) hw.2
  | stop a b w hb =>
    simp at hw
    exact h.stop ⟨a,by omega⟩ ⟨b,by omega⟩ (d.state w) hb
  | @scanBad a w he ih =>
    simp at hw
    exact h.scanBad ⟨a,by omega⟩ _ (ih hw.2.2)
  | @scanGood a w v he ih =>
    simp at hw
    have hs := ih hw.2.2
    change summarized d c M (d.state w) v d.start at hs
    rcases hs with hb | hg
    · exact .inl (h.scanBad ⟨a,by omega⟩ _ hb)
    · cases v with
      | nil => exact False.elim hg
      | cons f v =>
        have hf : f ≤ M := (bounded_cons M f v).1 hg.1 |>.1
        have hv : Bounded M v := (bounded_cons M f v).1 hg.1 |>.2
        exact summarized_append d c M _ _ v
          (h.scanGood ⟨a,by omega⟩ ⟨f,by omega⟩ _ _ hg.2) hv

/-- A valid finite certificate gives a total safe successor on every
    accepted bounded run word, with the original unbounded evaluation. -/
theorem accepted_successor {d : DFA k} {c : Certificate k} {M}
    (h : Valid d c M) {w} (hw : Bounded M w) (ha : d.accept w) :
    ∃ v, Eval w (some v) ∧ Bounded M v ∧ d.accept v := by
  obtain ⟨o,he⟩ := eval_total w
  have hs := eval_summary h he hw
  have hn : c.bad (d.state w) ≠ true := by
    intro hb
    have hf := h.reject _ hb
    have ht : d.final (d.state w) = true := ha
    rw [hf] at ht
    contradiction
  cases o with
  | none => exact False.elim (hn hs)
  | some v =>
    change summarized d c M (d.state w) v d.start at hs
    rcases hs with hb | hg
    · exact False.elim (hn hb)
    · cases v with
      | nil => exact False.elim hg
      | cons f v =>
        have hf : f ≤ M := (bounded_cons M f v).1 hg.1 |>.1
        exact ⟨_,he,hg.1,h.preserve _ _ ⟨f,by omega⟩ hg.2 ha⟩


theorem runWord_append (u v : List Nat) : runWord (u++v) = runWord u ++ runWord v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [runWord,ih,List.append_assoc]

theorem rep_add (a b : Nat) :
    List.replicate (a+b) true = List.replicate a true ++ List.replicate b true := by
  induction a with
  | zero => simp
  | succ a ih => simp only [Nat.succ_add,List.replicate_succ,List.cons_append,ih]

theorem emit_sound (p : Nat) (bs : List Bool) :
    runWord (emit p bs).1 ++ List.replicate (emit p bs).2 true =
      List.replicate p true ++ bs := by
  induction bs generalizing p with
  | nil => simp [emit,runWord]
  | cons b bs ih =>
    cases b with
    | false =>
      simpa [emit,runWord,List.append_assoc] using
        congrArg (fun w => List.replicate p true ++ false :: w) (ih 0)
    | true =>
      simpa [emit,rep_add,List.append_assoc] using ih (p+1)

theorem runWord_blankOut (a : Nat) :
    runWord (blankOut a) = alt a true ++ [false,true,true,true,false] := by
  have h := emit_sound 0 (alt a true)
  cases he : emit 0 (alt a true) with
  | mk w p =>
    simp [he] at h
    rw [blankOut,he]
    simp [runWord_append,runWord,List.append_assoc,←h]

theorem runWord_turn1Out (a b : Nat) (w : List Nat) :
    runWord (turn1Out a b ++ w) =
      alt a false ++ [true,true,true,false] ++ runWord ((b-2)::w) := by
  have h := emit_sound 0 (alt a false)
  cases he : emit 0 (alt a false) with
  | mk u p =>
    simp [he] at h
    rw [turn1Out,he]
    simp [runWord_append,runWord,List.append_assoc,←h,rep_add]

theorem runWord_turn2Out (a c : Nat) (w : List Nat) :
    runWord (turn2Out a c ++ w) =
      alt a true ++ [false,true,false] ++ runWord (c::w) := by
  have h := emit_sound 0 (alt a true)
  cases he : emit 0 (alt a true) with
  | mk u p =>
    simp [he] at h
    rw [turn2Out,he]
    simp [runWord_append,runWord,List.append_assoc,←h]

theorem runWord_scanOut (a f : Nat) (v : List Nat) :
    runWord (scanOut a (f::v)) =
      alt a false ++ [true,true,true] ++ runWord (f::v) := by
  have h := emit_sound 0 (alt a false)
  cases he : emit 0 (alt a false) with
  | mk u p =>
    simp [he] at h
    simp only [scanOut,List.headD_cons,List.tail_cons,scanPrefix,he]
    simp [runWord_append,runWord,List.append_assoc,←h,rep_add]

#print axioms eval_total
#print axioms eval_summary
#print axioms accepted_successor
end BB6.Agent40F224Runs
