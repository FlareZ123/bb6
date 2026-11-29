import CrossingHistoryCore
import ScanInvariant

/-!
Finite domain/image certificates for crossing-history transducers.
Domain rows may contain a subset of reachable histories: every member
of the selected next row need only have one predecessor in the current
row. Image rows, in contrast, must include every possible local edge.
This asymmetry is essential to soundness.
-/
namespace BB6Coverage.Agent35.CrossingRegular
open BB6Coverage Agent35.CrossingHistory Agent35.ScanInvariant

abbrev Word := List Bool

structure Edge where
  src : Nat
  x : Bool
  y : Bool
  dst : Nat
  deriving DecidableEq, Repr

/-- A path consumes one input bit and emits one output bit per edge. -/
inductive Path (es : List Edge) : Nat → List Bool → List Bool → Nat → Prop
  | nil (s : Nat) : Path es s [] [] s
  | cons (e : Edge) {u v : List Bool} {t : Nat}
      (he : e ∈ es) (hp : Path es e.dst u v t) :
      Path es e.src (e.x::u) (e.y::v) t

theorem path_chain {p : PartialMachine} {es : List Edge}
    (hist : Nat → History)
    (localValid : ∀ e ∈ es, Cell p (hist e.src) e.x (hist e.dst) e.y)
    {s t : Nat} {u v : List Bool} (hp : Path es s u v t) :
    hist t = [] → Chain p (hist s) u v := by
  induction hp with
  | nil s =>
    intro h
    rw [h]
    exact Chain.nil
  | cons e he hp ih =>
    intro h
    exact Chain.cons (localValid e he) (ih h)

structure DomainRow where
  q : Nat
  states : List Nat
  deriving DecidableEq, Repr

def hasPred (es : List Edge) (states : List Nat) (b : Bool) (t : Nat) : Bool :=
  es.any fun e => decide (e.src ∈ states ∧ e.x = b ∧ e.dst = t)

def domainOK (d : DFA) (es : List Edge) (finals : List Nat)
    (rows : List DomainRow) (r : DomainRow) : Bool :=
  (if d.ok r.q then r.states.any (fun s => decide (s ∈ finals)) else true) &&
  [false,true].all (fun b =>
    let i := d.step r.q b
    if i == 0 then true else
      rows.any (fun s => s.q == i && s.states.all (hasPred es r.states b)))

/-- Reverse induction on the remaining input is sufficient for the
existential domain obligation. No determinization theorem is needed. -/
theorem domain_suffix (d : DFA) (es : List Edge) (finals : List Nat)
    (rows : List DomainRow) (terminal : Nat)
    (zeroFinal : ∀ s ∈ finals, ∃ n out,
      Path es s (List.replicate n false) out terminal)
    (h0 : d.step 0 false = 0) (h1 : d.step 0 true = 0)
    (hd : d.ok 0 = false)
    (hclosed : rows.all (domainOK d es finals rows) = true)
    (r : DomainRow) (hr : r ∈ rows) (w : List Bool)
    (ha : d.ok (d.run r.q w) = true) :
    ∃ s ∈ r.states, ∃ n out,
      Path es s (w++List.replicate n false) out terminal := by
  induction w generalizing r with
  | nil =>
    have hrow := List.all_eq_true.mp hclosed r hr
    simp only [domainOK,Bool.and_eq_true] at hrow
    have ha' : d.ok r.q = true := ha
    rw [ha',if_pos rfl] at hrow
    obtain ⟨s,hs,hf⟩ := List.any_eq_true.mp hrow.1
    obtain ⟨n,out,hp⟩ := zeroFinal s (of_decide_eq_true hf)
    exact ⟨s,hs,n,out,hp⟩
  | cons b w ih =>
    have hrow := List.all_eq_true.mp hclosed r hr
    simp only [domainOK,Bool.and_eq_true] at hrow
    have hbit := List.all_eq_true.mp hrow.2 b (by cases b <;> simp)
    let i := d.step r.q b
    change d.ok (d.run i w) = true at ha
    have hi : i ≠ 0 := by
      intro hz
      rw [hz,d.run_dead h0 h1,hd] at ha
      contradiction
    change (if i == 0 then true else _) = true at hbit
    rw [if_neg (by simpa only [beq_iff_eq] using hi)] at hbit
    obtain ⟨s,hs,hsok⟩ := List.any_eq_true.mp hbit
    simp only [Bool.and_eq_true,beq_iff_eq] at hsok
    have hsacc : d.ok (d.run s.q w) = true := by
      rw [hsok.1]
      exact ha
    obtain ⟨t,ht,n,out,hp⟩ := ih s hs hsacc
    have hpred := List.all_eq_true.mp hsok.2 t ht
    obtain ⟨e,he,hed⟩ := List.any_eq_true.mp hpred
    have hh : e.src ∈ r.states ∧ e.x = b ∧ e.dst = t :=
      of_decide_eq_true hed
    have hp' : Path es e.dst (w++List.replicate n false) out terminal := by
      rw [hh.2.2]
      exact hp
    refine ⟨e.src,hh.1,n,e.y::out,?_⟩
    rw [←hh.2.1]
    exact Path.cons e he hp'

theorem domain_sound (d : DFA) (es : List Edge) (finals : List Nat)
    (rows : List DomainRow) (start terminal initial : Nat)
    (zeroFinal : ∀ s ∈ finals, ∃ n out,
      Path es s (List.replicate n false) out terminal)
    (h0 : d.step 0 false = 0) (h1 : d.step 0 true = 0)
    (hd : d.ok 0 = false)
    (hclosed : rows.all (domainOK d es finals rows) = true)
    (hroot : (⟨initial,[start]⟩ : DomainRow) ∈ rows)
    (w : List Bool) (ha : d.ok (d.run initial w) = true) :
    ∃ n out, Path es start (w++List.replicate n false) out terminal := by
  obtain ⟨s,hs,n,out,hp⟩ := domain_suffix d es finals rows terminal
    zeroFinal h0 h1 hd hclosed ⟨initial,[start]⟩ hroot w ha
  have he : s = start := by simpa using hs
  subst s
  exact ⟨n,out,hp⟩

structure ImageRow where
  i : Nat
  o : Nat
  h : Nat
  deriving DecidableEq, Repr

def imageOK (d nxt : DFA) (es : List Edge) (terminal : Nat)
    (rows : List ImageRow) (r : ImageRow) : Bool :=
  (if d.ok r.i && r.h == terminal then nxt.ok r.o else true) &&
  es.all (fun e =>
    if e.src == r.h then
      let i := d.step r.i e.x
      if i == 0 then true else
        decide ((⟨i,nxt.step r.o e.y,e.dst⟩ : ImageRow) ∈ rows)
    else true)

/-- Universal image inclusion must follow every matching edge, not only
one selected domain witness. -/
theorem image_suffix (d nxt : DFA) (es : List Edge) (terminal : Nat)
    (rows : List ImageRow)
    (h0 : d.step 0 false = 0) (h1 : d.step 0 true = 0)
    (hd : d.ok 0 = false)
    (hclosed : rows.all (imageOK d nxt es terminal rows) = true)
    {s : Nat} {u v : List Bool} (hp : Path es s u v terminal)
    (r : ImageRow) (hr : r ∈ rows) (hh : r.h = s)
    (ha : d.ok (d.run r.i u) = true) :
    nxt.ok (nxt.run r.o v) = true := by
  induction u generalizing s v r with
  | nil =>
    cases hp
    have hrow := List.all_eq_true.mp hclosed r hr
    simp only [imageOK,Bool.and_eq_true] at hrow
    have hi : d.ok r.i = true := ha
    simpa [hi,hh,DFA.run] using hrow.1
  | cons b u ih =>
    cases hp with
    | cons e he hp =>
      have hrow := List.all_eq_true.mp hclosed r hr
      simp only [imageOK,Bool.and_eq_true] at hrow
      have heok := List.all_eq_true.mp hrow.2 e he
      let i := d.step r.i e.x
      change d.ok (d.run i u) = true at ha
      have hi : i ≠ 0 := by
        intro hz
        rw [hz,d.run_dead h0 h1,hd] at ha
        contradiction
      have hsrc : e.src = r.h := hh.symm
      have hn : (⟨i,nxt.step r.o e.y,e.dst⟩ : ImageRow) ∈ rows := by
        simpa [hsrc,hi,i] using heok
      exact ih hp ⟨i,nxt.step r.o e.y,e.dst⟩ hn rfl ha

/-- States outside the acceptance array reject by definition, so checking
only its finite index range suffices for right-zero padding closure. -/
theorem pad_of_finite (d : DFA)
    (h : (List.range d.accept.size).all
      (fun s => if d.ok s then d.ok (d.step s false) else true) = true) :
    ∀ s, d.ok s = true → d.ok (d.step s false) = true := by
  intro s hs
  have hlt : s < d.accept.size := by
    by_contra hn
    unfold DFA.ok Array.getD at hs
    split at hs
    · contradiction
    · contradiction
  have hh := List.all_eq_true.mp h s (List.mem_range.mpr hlt)
  simpa [hs] using hh

theorem accept_zeros (d : DFA)
    (hpad : ∀ s, d.ok s = true → d.ok (d.step s false) = true)
    (n s : Nat) (ha : d.ok s = true) :
    d.ok (d.run s (List.replicate n false)) = true := by
  induction n generalizing s with
  | zero => exact ha
  | succ n ih =>
    simpa [List.replicate_succ,DFA.run] using
      ih (d.step s false) (hpad s ha)

/-- A finite phase certificate yields an exact crossing chain and a word
in the next language, allowing fresh zero padding on the right. -/
theorem phase_step (p : PartialMachine) (d nxt : DFA)
    (es : List Edge) (hist : Nat → History)
    (start terminal initial nextInitial : Nat)
    (localValid : ∀ e ∈ es, Cell p (hist e.src) e.x (hist e.dst) e.y)
    (hstart : hist start = [(1,1)]) (hterminal : hist terminal = [])
    (finals : List Nat)
    (zeroFinal : ∀ s ∈ finals, ∃ n out,
      Path es s (List.replicate n false) out terminal)
    (domains : List DomainRow) (images : List ImageRow)
    (h0 : d.step 0 false = 0) (h1 : d.step 0 true = 0)
    (hd : d.ok 0 = false)
    (hpad : ∀ s, d.ok s = true → d.ok (d.step s false) = true)
    (hdom : domains.all (domainOK d es finals domains) = true)
    (hdomroot : (⟨initial,[start]⟩ : DomainRow) ∈ domains)
    (himg : images.all (imageOK d nxt es terminal images) = true)
    (himgroot : (⟨initial,nxt.step nextInitial false,start⟩ : ImageRow) ∈ images)
    (w : List Bool) (ha : d.ok (d.run initial w) = true) :
    ∃ n v, Chain p [(1,1)] (w++List.replicate n false) v ∧
      nxt.ok (nxt.run nextInitial (false::v)) = true := by
  obtain ⟨n,v,hp⟩ := domain_sound d es finals domains start terminal initial
    zeroFinal h0 h1 hd hdom hdomroot w ha
  have hc := path_chain hist localValid hp hterminal
  rw [hstart] at hc
  have hpa : d.ok (d.run initial (w++List.replicate n false)) = true := by
    rw [DFA.run_append]
    exact accept_zeros d hpad n _ ha
  have hi := image_suffix d nxt es terminal images h0 h1 hd himg hp
    ⟨initial,nxt.step nextInitial false,start⟩ himgroot rfl hpa
  exact ⟨n,v,hc,hi⟩

#print axioms path_chain
#print axioms domain_sound
#print axioms image_suffix
#print axioms phase_step
end BB6Coverage.Agent35.CrossingRegular
