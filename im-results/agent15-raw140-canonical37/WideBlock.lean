import BlockMacro
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6WideBlock
open BB6BlockFAR

def put (a i : Nat) (b : Bool) : Nat := if a.testBit i = b then a else a ^^^ (1 <<< i)

theorem testBit_put (a i j : Nat) (b : Bool) : (put a i b).testBit j = if j = i then b else a.testBit j := by
  have hmask : (1 <<< i).testBit j = decide (j = i) := by
    rw [Nat.testBit_shiftLeft]
    by_cases h : i ≤ j
    · simp only [h, decide_true, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
      omega
    · have h' : j ≠ i := by omega
      simp [h,h']
  by_cases h : j = i
  · subst j
    rw [put]
    split
    · simp_all
    · rw [Nat.testBit_xor,hmask]
      cases b <;> cases hb : a.testBit i <;> simp_all
  · rw [put]
    split
    · simp [h]
    · rw [Nat.testBit_xor,hmask]
      simp [h]

/-- Fixed-width local window with arbitrary untouched exterior rays. -/
def render (W : Nat) (q : Q) (i a : Nat) (l r : Ray) : Prim :=
  ⟨q, fun j => if j < i then a.testBit (i-1-j) else l (j-i),
      fun j => if i+j < W then a.testBit (i+j) else r (i+j-W)⟩

def leftBlock (W a : Nat) (l : Ray) : Ray := fun j =>
  if j < W then a.testBit (W-1-j) else l (j-W)
def rightBlock (W a : Nat) (r : Ray) : Ray := fun j =>
  if j < W then a.testBit j else r (j-W)

private theorem read_render (W : Nat) (q : Q) (i a : Nat) (l r : Ray) (hi : i < W) :
    (render W q i a l r).r 0 = a.testBit i := by simp [render,hi]

private theorem step_right_inside (M : Table) (W : Nat) (q : Q) (i a : Nat) (l r : Ray)
    (mv : Move) (hm : M q (a.testBit i) = some mv) (hd : mv.right = true) (hi : i+1 < W) :
    primStep M (render W q i a l r) = some (render W mv.next (i+1) (put a i mv.write) l r) := by
  have hi' : i < W := by omega
  unfold primStep
  rw [read_render _ _ _ _ _ _ hi']
  simp [render,hm,hd]
  constructor
  · funext j
    cases j with
    | zero => simp [cons,testBit_put]
    | succ j =>
      simp only [cons]
      by_cases h : j < i
      · have h' : j+1 < i+1 := by omega
        have hne : i-1-j ≠ i := by omega
        have he : i-(j+1) = i-1-j := by omega
        simp [h,h',testBit_put,hne,he]
      · have h' : ¬ j+1 < i+1 := by omega
        have he : j+1-(i+1) = j-i := by omega
        simp [h,h',he]
  · funext j
    unfold tail
    have he : i+(j+1) = i+1+j := by omega
    have hne : i+1+j ≠ i := by omega
    simp [he,testBit_put,hne]

private theorem step_left_inside (M : Table) (W : Nat) (q : Q) (i a : Nat) (l r : Ray)
    (mv : Move) (hm : M q (a.testBit i) = some mv) (hd : mv.right = false) (hi : i < W) (hp : 0 < i) :
    primStep M (render W q i a l r) = some (render W mv.next (i-1) (put a i mv.write) l r) := by
  unfold primStep
  rw [read_render _ _ _ _ _ _ hi]
  simp [render,hm,hd]
  constructor
  · funext j
    unfold tail
    have he : i-1-1-j = i-1-(j+1) := by omega
    have hne : i-1-(j+1) ≠ i := by omega
    by_cases h : j+1 < i
    · have h' : j < i-1 := by omega
      simp [h,h',testBit_put,hne,he]
    · have h' : ¬ j < i-1 := by omega
      have he' : j+1-i = j-(i-1) := by omega
      simp [h,h',he']
  · funext j
    cases j with
    | zero =>
      have h' : i-1 < W := by omega
      have hne : i-1 ≠ i := by omega
      simp [cons,hp,h',testBit_put,hne]
    | succ j =>
      cases j with
      | zero =>
        have he : i-1+1 = i := by omega
        simp [cons,he,hi,testBit_put]
      | succ j =>
        have he : i-1+(j+1+1) = i+(j+1) := by omega
        have hne : i+(j+1) ≠ i := by omega
        simp [cons,tail,he,testBit_put,hne]

private theorem step_right_exit (M : Table) (W : Nat) (q : Q) (i a : Nat) (l r : Ray)
    (mv : Move) (hm : M q (a.testBit i) = some mv) (hd : mv.right = true) (hi : i+1 = W) :
    primStep M (render W q i a l r) = some ⟨mv.next,leftBlock W (put a i mv.write) l,r⟩ := by
  have hi' : i < W := by omega
  unfold primStep
  rw [read_render _ _ _ _ _ _ hi']
  simp [render,hm,hd]
  constructor
  · funext j
    cases j with
    | zero =>
      have hW : 0 < W := by omega
      have he : W-1 = i := by omega
      simp [cons,leftBlock,hW,he,testBit_put]
    | succ j =>
      simp only [cons,leftBlock]
      by_cases h : j < i
      · have h' : j+1 < W := by omega
        have he : W-1-(j+1) = i-1-j := by omega
        have hne : i-1-j ≠ i := by omega
        simp [h,h',he,testBit_put,hne]
      · have h' : ¬ j+1 < W := by omega
        have he : j+1-W = j-i := by omega
        simp [h,h',he]
  · funext j
    unfold tail
    have h : ¬ i+(j+1) < W := by omega
    have he : i+(j+1)-W = j := by omega
    simp [h,he]

private theorem step_left_exit (M : Table) (W : Nat) (q : Q) (a : Nat) (l r : Ray)
    (mv : Move) (hm : M q (a.testBit 0) = some mv) (hd : mv.right = false) (hW : 0 < W) :
    primStep M (render W q 0 a l r) = some ⟨mv.next,tail l,cons (l 0) (rightBlock W (put a 0 mv.write) r)⟩ := by
  unfold primStep
  rw [read_render _ _ _ _ _ _ hW]
  change (M q (a.testBit 0)).bind _ = _
  rw [hm]
  simp [render,hd]
  funext j
  cases j with
  | zero => simp [cons]
  | succ j =>
    cases j with
    | zero => simp only [cons,rightBlock,hW,ite_true,testBit_put,if_pos rfl]
    | succ j => simp [cons,tail,rightBlock,testBit_put]


inductive Kind where | left | right | query
  deriving DecidableEq, Repr
structure Outcome where
  steps : Nat
  q : Q
  i : Nat
  a : Nat
  kind : Kind
  deriving DecidableEq, Repr

def Outcome.inc (o : Outcome) : Outcome := {o with steps := o.steps+1}

/-- Exact local evaluator. A successful result is either a finite boundary
    exit or the first undefined row reached inside this block. -/
def walk (M : Table) (W : Nat) : Nat → Q → Nat → Nat → Option Outcome
  | 0,_,_,_ => none
  | fuel+1,q,i,a =>
    match M q (a.testBit i) with
    | none => some ⟨0,q,i,a,.query⟩
    | some mv =>
      let b := put a i mv.write
      if mv.right then
        if i+1 < W then (walk M W fuel mv.next (i+1) b).map Outcome.inc
        else some ⟨1,mv.next,0,b,.right⟩
      else if 0 < i then (walk M W fuel mv.next (i-1) b).map Outcome.inc
      else some ⟨1,mv.next,0,b,.left⟩

def Outcome.render (W : Nat) (l r : Ray) (o : Outcome) : Prim :=
  match o.kind with
  | .left => ⟨o.q,tail l,cons (l 0) (rightBlock W o.a r)⟩
  | .right => ⟨o.q,leftBlock W o.a l,r⟩
  | .query => BB6WideBlock.render W o.q o.i o.a l r

def Outcome.validQuery (M : Table) (W : Nat) (o : Outcome) : Prop :=
  o.kind = .query → o.i < W ∧ M o.q (o.a.testBit o.i) = none

theorem walk_sound (M : Table) (W fuel : Nat) (q : Q) (i a : Nat) (l r : Ray)
    (hi : i < W) (o : Outcome) (h : walk M W fuel q i a = some o) :
    run M o.steps (render W q i a l r) = some (o.render W l r) ∧ o.validQuery M W := by
  induction fuel generalizing q i a o with
  | zero => simp [walk] at h
  | succ fuel ih =>
    cases hm : M q (a.testBit i) with
    | none =>
      simp [walk,hm] at h
      subst o
      exact ⟨rfl,fun _ => ⟨hi,hm⟩⟩
    | some mv =>
      cases hd : mv.right with
      | true =>
        by_cases hp : i+1 < W
        · simp [walk,hm,hd,hp,Option.map_eq_some_iff] at h
          obtain ⟨e,he,rfl⟩ := h
          obtain ⟨hr,hv⟩ := ih mv.next (i+1) (put a i mv.write) hp e he
          refine ⟨?_,hv⟩
          rw [Outcome.inc,show e.steps+1 = 1+e.steps by omega,run_add]
          simp only [run,step_right_inside M W q i a l r mv hm hd hp,Option.bind_some]
          exact hr
        · simp [walk,hm,hd,hp] at h
          subst o
          refine ⟨?_,by simp [Outcome.validQuery]⟩
          have he : i+1 = W := by omega
          simp [run,Outcome.render,step_right_exit M W q i a l r mv hm hd he]
      | false =>
        by_cases hp : 0 < i
        · simp [walk,hm,hd,hp,Option.map_eq_some_iff] at h
          obtain ⟨e,he,rfl⟩ := h
          obtain ⟨hr,hv⟩ := ih mv.next (i-1) (put a i mv.write) (by omega) e he
          refine ⟨?_,hv⟩
          rw [Outcome.inc,show e.steps+1 = 1+e.steps by omega,run_add]
          simp only [run,step_left_inside M W q i a l r mv hm hd hi hp,Option.bind_some]
          exact hr
        · have he : i = 0 := by omega
          subst i
          simp only [walk,hm,hd,Bool.false_eq_true,ite_false,Nat.lt_irrefl] at h
          have h' := Option.some.inj h
          subst o
          refine ⟨?_,by simp [Outcome.validQuery]⟩
          simp [run,Outcome.render,step_left_exit M W q a l r mv hm hd hi]

#print axioms testBit_put
#print axioms walk_sound

/-- Nearest block first on both sides, with infinite zero padding. -/
def leftWord (W : Nat) : List Nat → Ray
  | [] => blankRay
  | a::l => leftBlock W a (leftWord W l)
def rightWord (W : Nat) : List Nat → Ray
  | [] => blankRay
  | a::r => rightBlock W a (rightWord W r)

theorem leftWord_unfold (W : Nat) (l : List Nat) :
    leftWord W l = leftBlock W (l.headD 0) (leftWord W l.tail) := by
  cases l with
  | nil => funext j; simp [leftWord,leftBlock,blankRay]
  | cons a l => rfl

theorem rightWord_unfold (W : Nat) (r : List Nat) :
    rightWord W r = rightBlock W (r.headD 0) (rightWord W r.tail) := by
  cases r with
  | nil => funext j; simp [rightWord,rightBlock,blankRay]
  | cons a r => rfl

theorem render_zero (W : Nat) (q : Q) (a : Nat) (l r : Ray) :
    render W q 0 a l r = ⟨q,l,rightBlock W a r⟩ := by
  simp [render]
  rfl

theorem render_last (W : Nat) (q : Q) (a : Nat) (l r : Ray) (hW : 0 < W) :
    render W q (W-1) a l r =
      ⟨q,tail (leftBlock W a l),cons (a.testBit (W-1)) r⟩ := by
  simp only [render,Prim.mk.injEq,true_and]
  constructor
  · funext j
    unfold tail leftBlock
    by_cases h : j < W-1
    · have h' : j+1 < W := by omega
      have he : W-1-1-j = W-1-(j+1) := by omega
      simp [h,h',he]
    · have h' : ¬ j+1 < W := by omega
      have he : j-(W-1) = j+1-W := by omega
      simp [h,h',he]
  · funext j
    cases j with
    | zero =>
      have h : W-1+0 < W := by omega
      simp [cons,h]
      omega
    | succ j =>
      have h : ¬ W-1+(j+1) < W := by omega
      have he : W-1+(j+1)-W = j := by omega
      simp [cons,h,he]

structure Config where
  q : Q
  dir : Bool
  l : List Nat
  r : List Nat
  deriving DecidableEq, Repr

def entryPos (W : Nat) (d : Bool) : Nat := if d then 0 else W-1

def Config.render (W : Nat) (c : Config) : Prim :=
  BB6WideBlock.render W c.q (entryPos W c.dir) (c.r.headD 0) (leftWord W c.l) (rightWord W c.r.tail)

def Config.blank : Config := ⟨0,true,[],[]⟩

theorem render_blank (W : Nat) : Config.blank.render W = primBlank := by
  simp [Config.blank,Config.render,entryPos,render_zero,primBlank,leftWord,rightWord]
  funext j
  simp [rightBlock,blankRay]

def Config.next (c : Config) (o : Outcome) : Config :=
  if o.kind = .right then ⟨o.q,true,o.a::c.l,c.r.tail⟩
  else ⟨o.q,false,c.l.tail,c.l.headD 0::o.a::c.r.tail⟩

theorem next_render (W : Nat) (c : Config) (o : Outcome) (hW : 0 < W) (hk : o.kind ≠ .query) :
    o.render W (leftWord W c.l) (rightWord W c.r.tail) = (c.next o).render W := by
  cases ho : o.kind with
  | query => exact False.elim (hk ho)
  | right =>
    simp only [Outcome.render,ho,Config.next,ite_true,Config.render,entryPos,render_zero,leftWord]
    rw [← rightWord_unfold W c.r.tail]
  | left =>
    simp [Outcome.render,ho,Config.next,Config.render,entryPos,rightWord]
    rw [render_last _ _ _ _ _ hW,leftWord_unfold W c.l]
    have hh : c.l.headD 0 = c.l.head?.getD 0 := by cases c.l <;> rfl
    rw [hh]
    simp [leftBlock,hW]

structure Row where
  q : Q
  dir : Bool
  a : Nat
  out : Outcome
  deriving DecidableEq, Repr

def Row.check (M : Table) (W : Nat) (r : Row) : Bool :=
  decide (walk M W (r.out.steps+1) r.q (entryPos W r.dir) r.a = some r.out)

def Row.matches (r : Row) (c : Config) : Bool :=
  decide (r.q=c.q ∧ r.dir=c.dir ∧ r.a=c.r.headD 0)

theorem Row.sound (M : Table) (W : Nat) (r : Row) (c : Config) (hW : 0 < W)
    (hc : r.check M W = true) (hm : r.matches c = true) :
    run M r.out.steps (c.render W) = some (r.out.render W (leftWord W c.l) (rightWord W c.r.tail)) ∧
      r.out.validQuery M W := by
  obtain ⟨hq,hd,ha⟩ := of_decide_eq_true hm
  have hp : entryPos W c.dir < W := by cases c.dir <;> simp [entryPos] <;> omega
  have h := of_decide_eq_true hc
  rw [hq,hd,ha] at h
  exact walk_sound M W _ _ _ _ _ _ hp _ h

#print axioms next_render
#print axioms Row.sound

/-- The trace is untrusted: each indexed row must match the exact current
    state, entry side and block contents. Every row has a separate local proof. -/
def advance (rows : Array Row) (j : Nat) (c : Config) : Option (Nat × Config) := do
  let r ← rows[j]?
  if r.matches c && decide (r.out.kind ≠ .query) then
    some (r.out.steps,c.next r.out)
  else none

theorem advance_sound (M : Table) (W : Nat) (hW : 0 < W) (rows : Array Row)
    (hr : rows.all (Row.check M W) = true) (j : Nat) (c : Config) (k : Nat) (d : Config)
    (h : advance rows j c = some (k,d)) : run M k (c.render W) = some (d.render W) := by
  cases he : rows[j]? with
  | none => simp [advance,he] at h
  | some r =>
    by_cases hm : r.matches c = true
    · by_cases hk : r.out.kind = .query
      · simp [advance,he,hm,hk] at h
      · simp [advance,he,hm,hk] at h
        obtain ⟨rfl,rfl⟩ := h
        have hc := Array.all_eq_true_iff_forall_mem.mp hr r (Array.mem_of_getElem? he)
        rw [← next_render W c r.out hW hk]
        exact (r.sound M W c hW hc hm).1
    · simp [advance,he,hm] at h

def replay (rows : Array Row) : List Nat → Config → Option (Nat × Config)
  | [],c => some (0,c)
  | j::js,c => do
    let (k,d) ← advance rows j c
    let (t,e) ← replay rows js d
    some (k+t,e)

theorem replay_sound (M : Table) (W : Nat) (hW : 0 < W) (rows : Array Row)
    (hr : rows.all (Row.check M W) = true) (js : List Nat) (c : Config) (k : Nat) (d : Config)
    (h : replay rows js c = some (k,d)) : run M k (c.render W) = some (d.render W) := by
  induction js generalizing c k d with
  | nil =>
    simp [replay] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons j js ih =>
    cases he : advance rows j c with
    | none => simp [replay,he] at h
    | some pair =>
      obtain ⟨s,e⟩ := pair
      cases ht : replay rows js e with
      | none => simp [replay,he,ht] at h
      | some pair =>
        obtain ⟨t,f⟩ := pair
        simp [replay,he,ht] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [run_add,advance_sound M W hW rows hr j c s e he]
        exact ih e t f ht

/-- Join checked chunks at their exact (uncompressed) block configurations. -/
theorem join (M : Table) (W s t : Nat) (c d e : Config)
    (h : run M s (c.render W) = some (d.render W))
    (h' : run M t (d.render W) = some (e.render W)) :
    run M (s+t) (c.render W) = some (e.render W) := by
  rw [run_add,h]
  exact h'

/-- A final local query after any checked run yields the exact reached primitive
    configuration and the authentic undefined transition at that endpoint. -/
theorem finish_query (M : Table) (W : Nat) (hW : 0 < W) (c : Config) (r : Row)
    (hc : r.check M W = true) (hm : r.matches c = true) (hq : r.out.kind = .query) :
    ∃ x, run M r.out.steps (c.render W) = some x ∧
      x.q = r.out.q ∧ x.r 0 = r.out.a.testBit r.out.i ∧ M x.q (x.r 0) = none := by
  obtain ⟨h,he⟩ := r.sound M W c hW hc hm
  have hv := he hq
  refine ⟨_,h,?_,?_,?_⟩
  · simp [Outcome.render,hq,render]
  · simp [Outcome.render,hq,render,hv.1]
  · simp [Outcome.render,hq,render,hv.1,hv.2]

#print axioms advance_sound
#print axioms replay_sound
#print axioms finish_query

/-- A checked row is shareable by arbitrarily many exact trace chunks.
    The proof is irrelevant to computation; the kernel checks it only once. -/
structure CheckedRow (M : Table) (W : Nat) where
  data : Row
  checked : data.check M W = true

def CheckedRow.advance {M : Table} {W : Nat} (r : CheckedRow M W) (c : Config) : Option (Nat × Config) :=
  if r.data.matches c && decide (r.data.out.kind ≠ .query) then
    some (r.data.out.steps,c.next r.data.out)
  else none

theorem CheckedRow.advance_sound {M : Table} {W : Nat} (hW : 0 < W) (r : CheckedRow M W)
    (c : Config) (k : Nat) (d : Config) (h : r.advance c = some (k,d)) :
    run M k (c.render W) = some (d.render W) := by
  by_cases hm : r.data.matches c = true
  · by_cases hk : r.data.out.kind = .query
    · simp [CheckedRow.advance,hm,hk] at h
    · simp [CheckedRow.advance,hm,hk] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [← next_render W c r.data.out hW hk]
      exact (r.data.sound M W c hW r.checked hm).1
  · simp [CheckedRow.advance,hm] at h

def replayChecked {M : Table} {W : Nat} : List (CheckedRow M W) → Config → Option (Nat × Config)
  | [],c => some (0,c)
  | r::rs,c => do
    let (k,d) ← r.advance c
    let (t,e) ← replayChecked rs d
    some (k+t,e)

theorem replayChecked_sound {M : Table} {W : Nat} (hW : 0 < W)
    (rs : List (CheckedRow M W)) (c : Config) (k : Nat) (d : Config)
    (h : replayChecked rs c = some (k,d)) : run M k (c.render W) = some (d.render W) := by
  induction rs generalizing c k d with
  | nil =>
    simp [replayChecked] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons r rs ih =>
    cases he : r.advance c with
    | none => simp [replayChecked,he] at h
    | some pair =>
      obtain ⟨s,e⟩ := pair
      cases ht : replayChecked rs e with
      | none => simp [replayChecked,he,ht] at h
      | some pair =>
        obtain ⟨t,f⟩ := pair
        simp [replayChecked,he,ht] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [run_add,r.advance_sound hW c s e he]
        exact ih e t f ht

#print axioms CheckedRow.advance_sound
#print axioms replayChecked_sound

/-- Compose a long checked prefix with an exact final local query. Keeping
    the primitive length abstract here prevents elaboration from unfolding
    millions of primitive recursive calls at a concrete numeral. -/
theorem finish_from_blank (M : Table) (W n N : Nat) (hW : 0 < W)
    (c : Config) (r : CheckedRow M W) (q : Q) (b : Bool)
    (hp : run M n (Config.blank.render W) = some (c.render W))
    (hm : r.data.matches c = true) (hk : r.data.out.kind = .query)
    (hn : n+r.data.out.steps=N) (hq : r.data.out.q=q)
    (hb : r.data.out.a.testBit r.data.out.i=b) :
    ∃ x, run M N primBlank = some x ∧ x.q=q ∧ x.r 0=b ∧ M x.q (x.r 0)=none := by
  obtain ⟨x,hr,hs,ha,hh⟩ := finish_query M W hW c r.data r.checked hm hk
  refine ⟨x,?_,hs.trans hq,ha.trans hb,hh⟩
  rw [← hn,← render_blank W,run_add,hp]
  exact hr

#print axioms finish_from_blank
end BB6WideBlock
