import A38CrossingCore
namespace BB6Coverage.Agent38Crossing
open BB6Coverage Agent50Zipper

structure DFA where
  rows : Array (Option Nat × Option Nat)
  finals : List Nat

def DFA.step (d : DFA) (q : Nat) (b : Bool) : Option Nat :=
  let row := d.rows.getD q (none,none)
  if b then row.2 else row.1

def DFA.run (d : DFA) : Option Nat → W → Option Nat
  | q, [] => q
  | q, b::w => d.run (q.bind fun i => d.step i b) w

def DFA.accept (d : DFA) (q : Option Nat) : Bool :=
  match q with
  | none => false
  | some i => d.finals.contains i

def DFA.accepts (d : DFA) (w : W) : Prop := d.accept (d.run (some 0) w) = true

theorem DFA.run_none (d : DFA) (w : W) : d.run none w = none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem DFA.run_append (d : DFA) (q : Option Nat) (w v : W) :
    d.run q (w++v) = d.run (d.run q w) v := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact ih _

def DFA.padOK (d : DFA) : Bool :=
  d.finals.all fun q => d.accept (d.step q false)

theorem DFA.pad (d : DFA) (ok : d.padOK = true) {q : Option Nat}
    (ha : d.accept q = true) (k : Nat) : d.accept (d.run q (List.replicate k false)) = true := by
  induction k generalizing q with
  | zero => exact ha
  | succ k ih =>
    cases q with
    | none => contradiction
    | some q =>
      have hq : q ∈ d.finals := List.contains_iff_mem.mp ha
      have ht := List.all_eq_true.mp ok q hq
      exact ih ht

structure Edge where
  src : Nat
  x : Bool
  y : Bool
  dst : Nat
  deriving DecidableEq, Repr

inductive Path (edges : List Edge) : Nat → W → W → Nat → Prop
  | nil (h : Nat) : Path edges h [] [] h
  | cons {a b c x y w v} (h : Edge.mk a x y b ∈ edges) (tail : Path edges b w v c) :
      Path edges a (x::w) (y::v) c

def post (edges : List Edge) (s : List Nat) (b : Bool) : List Nat :=
  ((edges.filter fun e => s.contains e.src && e.x == b).map Edge.dst).eraseDups

theorem post_sound {edges s b t} (ht : t ∈ post edges s b) :
    ∃ a ∈ s, ∃ y, Edge.mk a b y t ∈ edges := by
  rw [post,List.mem_eraseDups,List.mem_map] at ht
  obtain ⟨e,he,rfl⟩ := ht
  obtain ⟨hem,hef⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true,beq_iff_eq] at hef
  obtain ⟨hs,hb⟩ := hef
  cases e with
  | mk a x y dst =>
    simp only at hb hs
    subst x
    exact ⟨a,List.contains_iff_mem.mp hs,y,hem⟩

def zeroPred (edges : List Edge) (s : List Nat) : List Nat :=
  ((edges.filter fun e => !e.x && s.contains e.dst).map Edge.src).eraseDups

def zeroReach (edges : List Edge) (last : Nat) : Nat → List Nat
  | 0 => [last]
  | k+1 => let s := zeroReach edges last k; (s ++ zeroPred edges s).eraseDups

theorem zeroReach_sound {edges last k a} (ha : a ∈ zeroReach edges last k) :
    ∃ j v, Path edges a (List.replicate j false) v last := by
  induction k generalizing a with
  | zero =>
    have h : a = last := by simpa [zeroReach] using ha
    subst a
    exact ⟨0,[],.nil _⟩
  | succ k ih =>
    rw [zeroReach,List.mem_eraseDups,List.mem_append] at ha
    rcases ha with h | h
    · exact ih h
    · rw [zeroPred,List.mem_eraseDups,List.mem_map] at h
      obtain ⟨e,he,rfl⟩ := h
      obtain ⟨hem,hef⟩ := List.mem_filter.mp he
      simp only [Bool.and_eq_true,Bool.not_eq_true] at hef
      obtain ⟨hx,hd⟩ := hef
      obtain ⟨j,v,hp⟩ := ih (List.contains_iff_mem.mp hd)
      cases e with
      | mk a x y b =>
        simp only at hd
        have hfalse : x = false := by cases x <;> simp_all
        subst x
        try subst x
        exact ⟨j+1,y::v,.cons hem hp⟩

abbrev DRow := Nat × List Nat

def domainRowOK (d : DFA) (edges : List Edge) (fin : List Nat) (rows : List DRow) (r : DRow) : Bool :=
  (!d.accept (some r.1) || r.2.any fin.contains) &&
  [false,true].all (fun b => match d.step r.1 b with
    | none => true
    | some q => rows.contains (q,post edges r.2 b))

theorem domain_from (d : DFA) (edges : List Edge) (last k : Nat) (rows : List DRow)
    (ok : rows.all (domainRowOK d edges (zeroReach edges last k) rows) = true)
    {q : Nat} {s : List Nat} (hr : (q,s) ∈ rows) (w : W)
    (ha : d.accept (d.run (some q) w) = true) :
    ∃ a ∈ s, ∃ j v, Path edges a (w ++ List.replicate j false) v last := by
  induction w generalizing q s with
  | nil =>
    have hc := List.all_eq_true.mp ok _ hr
    simp only [domainRowOK,Bool.and_eq_true] at hc
    have hq : d.accept (some q) = true := ha
    have hany : s.any (zeroReach edges last k).contains = true := by
      simpa [hq] using hc.1
    obtain ⟨a,hs,hf⟩ := List.any_eq_true.mp hany
    obtain ⟨j,v,hp⟩ := zeroReach_sound (List.contains_iff_mem.mp hf)
    exact ⟨a,hs,j,v,hp⟩
  | cons b w ih =>
    have hc := List.all_eq_true.mp ok _ hr
    simp only [domainRowOK,Bool.and_eq_true] at hc
    have hb : b ∈ [false,true] := by cases b <;> simp
    have hn := List.all_eq_true.mp hc.2 b hb
    cases hs : d.step q b with
    | none => simp [DFA.run,hs,DFA.run_none,DFA.accept] at ha
    | some t =>
      have hnext : (t,post edges s b) ∈ rows := by
        apply List.contains_iff_mem.mp
        simpa [hs] using hn
      have hacc : d.accept (d.run (some t) w) = true := by simpa [DFA.run,hs] using ha
      obtain ⟨u,hu,j,v,hp⟩ := ih hnext hacc
      obtain ⟨a,ham,y,he⟩ := post_sound hu
      exact ⟨a,ham,j,y::v,.cons he hp⟩

abbrev IRow := Nat × Option Nat × Nat

def imageRowOK (d nxt : DFA) (edges : List Edge) (last : Nat) (rows : List IRow) (r : IRow) : Bool :=
  (!d.accept (some r.1) || r.2.2 != last || nxt.accept r.2.1) &&
  edges.all (fun e => if e.src == r.2.2 then
    match d.step r.1 e.x with
    | none => true
    | some q => rows.contains (q, r.2.1.bind (fun i => nxt.step i e.y), e.dst)
    else true)

theorem image_from (d nxt : DFA) (edges : List Edge) (last : Nat) (rows : List IRow)
    (ok : rows.all (imageRowOK d nxt edges last rows) = true)
    {q : Nat} {o : Option Nat} {a : Nat} {w v : W}
    (hp : Path edges a w v last) (hr : (q,o,a) ∈ rows)
    (ha : d.accept (d.run (some q) w) = true) : nxt.accept (nxt.run o v) = true := by
  induction hp generalizing q o with
  | nil h =>
    have hc := List.all_eq_true.mp ok _ hr
    simp only [imageRowOK,Bool.and_eq_true] at hc
    have hq : d.accept (some q) = true := ha
    simpa [hq,DFA.run] using hc.1
  | @cons a b c x y w v he tail ih =>
    have hc := List.all_eq_true.mp ok _ hr
    simp only [imageRowOK,Bool.and_eq_true] at hc
    have hn := List.all_eq_true.mp hc.2 _ he
    cases hs : d.step q x with
    | none => simp [DFA.run,hs,DFA.run_none,DFA.accept] at ha
    | some t =>
      have hnext : (t,o.bind (fun i => nxt.step i y),b) ∈ rows := by
        apply List.contains_iff_mem.mp
        simpa [hs] using hn
      have hacc : d.accept (d.run (some t) w) = true := by simpa [DFA.run,hs] using ha
      exact ih ok hnext hacc

/-- Transducer paths are sound crossing-history chains if every edge is locally valid. -/
theorem Path.chain {p edges a w v b} (hist : Nat → H)
    (localOK : ∀ e ∈ edges, LocalSchedule p e.x e.y (hist e.src) (hist e.dst))
    (hp : Path edges a w v b) : Chain p (hist a) w v (hist b) := by
  induction hp with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (localOK _ he) ih

structure Certificate (d nxt : DFA) (p : PartialMachine) where
  edges : List Edge
  hist : Nat → H
  start : Nat
  last : Nat
  depth : Nat
  domainRows : List DRow
  imageRows : List IRow
  startHist : hist start = [(1,1)]
  lastHist : hist last = []
  localOK : ∀ e ∈ edges, LocalSchedule p e.x e.y (hist e.src) (hist e.dst)
  padOK : d.padOK = true
  domainOK : domainRows.all (domainRowOK d edges (zeroReach edges last depth) domainRows) = true
  domainStart : (0,[start]) ∈ domainRows
  imageOK : imageRows.all (imageRowOK d nxt edges last imageRows) = true
  imageStart : (0,nxt.step 0 false,start) ∈ imageRows

theorem Certificate.next {d nxt p m} (c : Certificate d nxt p) (hm : compatible p m)
    (i : Int) (w : W) (hw : d.accepts w) :
    ∃ n v, 0 < n ∧ nxt.accepts v ∧ run m n (embed (frontier i w)) = some (embed (frontier (i-1) v)) := by
  obtain ⟨a,ha,j,v,hp⟩ := domain_from d c.edges c.last c.depth c.domainRows c.domainOK c.domainStart w hw
  have heq : a = c.start := by simpa using ha
  subst a
  have hpadded : d.accept (d.run (some 0) (w++List.replicate j false)) = true := by
    rw [DFA.run_append]
    exact d.pad c.padOK hw j
  have hi := image_from d nxt c.edges c.last c.imageRows c.imageOK hp c.imageStart hpadded
  have hc := hp.chain c.hist c.localOK
  rw [c.startHist,c.lastHist] at hc
  obtain ⟨n,hn,hr⟩ := raw_return hm hc i
  rw [frontier_pad] at hr
  exact ⟨n,false::v,hn,hi,hr⟩

#print axioms Certificate.next
end BB6Coverage.Agent38Crossing

namespace BB6Coverage.Agent38Crossing
open BB6Coverage Agent50Zipper

/-- Consume the right crossings used by a single local excursion. -/
def checkExc (p : PartialMachine) (q : Q) (x : Bool) (r : Q) (h : H) : Option (Bool × H) :=
  match p (q,x) with
  | some (some mv) =>
    if mv.right then
      match h with
      | [] => none
      | (a,b)::hs => if mv.next == a then checkExc p b mv.write r hs else none
    else if mv.next == r then some (mv.write,h) else none
  | _ => none
termination_by structural h

theorem checkExc_sound {p q x r h y tail} (hc : checkExc p q x r h = some (y,tail)) :
    ∃ used, h = used++tail ∧ LocalExc p q x r y used := by
  induction h generalizing q x y tail with
  | nil =>
    rw [checkExc] at hc
    cases hp : p (q,x) with
    | none => simp [hp] at hc
    | some t =>
      cases t with
      | none => simp [hp] at hc
      | some mv =>
        cases mv with
        | mk b dir next =>
          cases dir <;> simp [hp] at hc
          obtain ⟨hnext,rfl,rfl⟩ := hc
          subst next
          exact ⟨[],rfl,.left hp⟩
  | cons e h ih =>
    rw [checkExc] at hc
    cases hp : p (q,x) with
    | none => simp [hp] at hc
    | some t =>
      cases t with
      | none => simp [hp] at hc
      | some mv =>
        cases mv with
        | mk b dir next =>
          cases dir with
          | false =>
            simp [hp] at hc
            obtain ⟨hnext,rfl,rfl⟩ := hc
            subst next
            exact ⟨[],rfl,.left hp⟩
          | true =>
            cases e with
            | mk a c =>
              simp only [hp, if_true] at hc
              by_cases ha : next = a
              · subst next
                simp at hc
                obtain ⟨used,he,hl⟩ := ih hc
                exact ⟨(a,c)::used,by simp [he],.right hp hl⟩
              · simp [ha] at hc

def localCheck (p : PartialMachine) (x y : Bool) (l r : H) : Bool :=
  match l with
  | [] => r.isEmpty && x == y
  | (a,b)::ls =>
    match checkExc p a x b r with
    | none => false
    | some (z,rs) => localCheck p z y ls rs

theorem localCheck_sound {p x y l r} (hc : localCheck p x y l r = true) :
    LocalSchedule p x y l r := by
  induction l generalizing x r with
  | nil =>
    simp [localCheck] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact .nil _
  | cons e l ih =>
    cases e with
    | mk a b =>
      simp only [localCheck] at hc
      cases he : checkExc p a x b r with
      | none => simp [he] at hc
      | some z =>
        cases z with
        | mk c rs =>
          simp only [he] at hc
          obtain ⟨used,hr,hl⟩ := checkExc_sound he
          subst r
          exact .cons hl (ih hc)

theorem allLocal_sound {p : PartialMachine} {edges : List Edge} {hist : Nat → H}
    (ok : edges.all (fun e : Edge => localCheck p e.x e.y (hist e.src) (hist e.dst)) = true) :
    ∀ e ∈ edges, LocalSchedule p e.x e.y (hist e.src) (hist e.dst) :=
  fun e he => localCheck_sound (List.all_eq_true.mp ok e he)

#print axioms allLocal_sound
end BB6Coverage.Agent38Crossing
