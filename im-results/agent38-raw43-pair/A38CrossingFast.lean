import A38CrossingSparse
namespace BB6Coverage.Agent38Crossing
open BB6Coverage Agent50Zipper

/-- Domain needs only sound under-approximations of the reachable histories.
    For each proposed target we check an actual incoming edge; the set need
    not equal the full powerset successor. This avoids scanning all edges
    at every domain product node. -/
def predecessorOK (edges : Array Edge) (incoming : Array (List Nat))
    (s : List Nat) (b : Bool) (t : Nat) : Bool :=
  (incoming.getD t []).any fun j =>
    match edges[j]? with
    | none => false
    | some e => e.dst == t && e.x == b && s.contains e.src

theorem predecessor_sound {edges incoming s b t}
    (h : predecessorOK edges incoming s b t = true) :
    ∃ a ∈ s, ∃ y, Edge.mk a b y t ∈ edges.toList := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  cases he : edges[j]? with
  | none => simp [he] at hj
  | some e =>
    rcases e with ⟨a,x,y,z⟩
    simp only [he,Bool.and_eq_true,beq_iff_eq] at hj
    rcases hj with ⟨⟨hz,hx⟩,ha⟩
    subst z
    subst x
    exact ⟨a,List.contains_iff_mem.mp ha,y,
      Array.mem_def.mp (Array.mem_iff_getElem?.mpr ⟨j,he⟩)⟩

def domainSparseRow (d : DFA) (edges : Array Edge) (incoming : Array (List Nat))
    (fin : List Nat) (rows : Array DRow) (links : Array (Nat × Nat)) (i : Nat) : Bool :=
  match rows[i]?, links[i]? with
  | some r, some l =>
    (!d.accept (some r.1) || r.2.any fin.contains) &&
    [false,true].all (fun b => match d.step r.1 b with
      | none => true
      | some q => match rows[if b then l.2 else l.1]? with
        | none => false
        | some t => t.1 == q && t.2.all (predecessorOK edges incoming r.2 b))
  | _,_ => false

def domainSparseOK (d : DFA) (edges : Array Edge) (incoming : Array (List Nat))
    (fin : List Nat) (rows : Array DRow) (links : Array (Nat × Nat)) : Bool :=
  (List.range rows.size).all (domainSparseRow d edges incoming fin rows links)

theorem domainSparse_row_sound {d edges incoming fin rows links}
    (ok : domainSparseOK d edges incoming fin rows links = true)
    {q : Nat} {s : List Nat} (hr : (q,s) ∈ rows.toList) :
    (d.accept (some q) = true → ∃ a ∈ s, a ∈ fin) ∧
    ∀ b t, d.step q b = some t →
      ∃ ss, (t,ss) ∈ rows.toList ∧
        ∀ u ∈ ss, ∃ a ∈ s, ∃ y, Edge.mk a b y u ∈ edges.toList := by
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hr)
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have hrow : rows[i]? = some (q,s) := by rw [Array.getElem?_eq_getElem hi,he]
  unfold domainSparseRow at h
  rw [hrow] at h
  cases hl : links[i]? with
  | none => simp [hl] at h
  | some l =>
    simp only [hl,Bool.and_eq_true] at h
    constructor
    · intro ha
      have hh : s.any fin.contains = true := by simpa [ha] using h.1
      obtain ⟨a,hs,hf⟩ := List.any_eq_true.mp hh
      exact ⟨a,hs,List.contains_iff_mem.mp hf⟩
    · intro b t ht
      have hb : b ∈ [false,true] := by cases b <;> simp
      have hn := List.all_eq_true.mp h.2 b hb
      simp only [ht] at hn
      cases hnext : rows[if b then l.2 else l.1]? with
      | none => simp [hnext] at hn
      | some next =>
        rcases next with ⟨u,ss⟩
        simp only [hnext,Bool.and_eq_true,beq_iff_eq] at hn
        rcases hn with ⟨hu,hpred⟩
        subst u
        refine ⟨ss,Array.mem_def.mp (Array.mem_iff_getElem?.mpr
          ⟨if b then l.2 else l.1,hnext⟩),?_⟩
        intro u hu
        exact predecessor_sound (List.all_eq_true.mp hpred u hu)

theorem domainSparse_from {d edges incoming fin rows links last}
    (ok : domainSparseOK d edges incoming fin rows links = true)
    (finSound : ∀ a ∈ fin, ∃ j v, Path edges.toList a (List.replicate j false) v last)
    {q : Nat} {s : List Nat} (hr : (q,s) ∈ rows.toList)
    (w : W) (ha : d.accept (d.run (some q) w) = true) :
    ∃ a ∈ s, ∃ j v, Path edges.toList a (w ++ List.replicate j false) v last := by
  induction w generalizing q s with
  | nil =>
    obtain ⟨a,hs,hf⟩ := (domainSparse_row_sound ok hr).1 ha
    obtain ⟨j,v,hp⟩ := finSound a hf
    exact ⟨a,hs,j,v,hp⟩
  | cons b w ih =>
    cases hs : d.step q b with
    | none => simp [DFA.run,hs,DFA.run_none,DFA.accept] at ha
    | some t =>
      obtain ⟨ss,hrow,hpre⟩ := (domainSparse_row_sound ok hr).2 b t hs
      have hacc : d.accept (d.run (some t) w) = true := by
        simpa [DFA.run,hs] using ha
      obtain ⟨u,hu,j,v,hp⟩ := ih hrow hacc
      obtain ⟨a,ham,y,he⟩ := hpre u hu
      exact ⟨a,ham,j,y::v,.cons he hp⟩

structure FastCertificate (d nxt : DFA) (p : PartialMachine) where
  edges : Array Edge
  hist : Nat → H
  start : Nat
  last : Nat
  fin : List Nat
  incoming : Array (List Nat)
  domainRows : Array DRow
  domainLinks : Array (Nat × Nat)
  imageRows : List IRow
  startHist : hist start = [(1,1)]
  lastHist : hist last = []
  localOK : ∀ e ∈ edges.toList, LocalSchedule p e.x e.y (hist e.src) (hist e.dst)
  padOK : d.padOK = true
  finOK : ∀ a ∈ fin, ∃ j v, Path edges.toList a (List.replicate j false) v last
  domainOK : domainSparseOK d edges incoming fin domainRows domainLinks = true
  domainStart : (0,[start]) ∈ domainRows.toList
  imageOK : imageRows.all (imageRowOK d nxt edges.toList last imageRows) = true
  imageStart : (0,nxt.step 0 false,start) ∈ imageRows

theorem FastCertificate.next {d nxt p m} (c : FastCertificate d nxt p)
    (hm : compatible p m) (i : Int) (w : W) (hw : d.accepts w) :
    ∃ n v, 0 < n ∧ nxt.accepts v ∧
      run m n (embed (frontier i w)) = some (embed (frontier (i-1) v)) := by
  obtain ⟨a,ha,j,v,hp⟩ := domainSparse_from c.domainOK c.finOK c.domainStart w hw
  have heq : a = c.start := by simpa using ha
  subst a
  have hpadded : d.accept (d.run (some 0) (w++List.replicate j false)) = true := by
    rw [DFA.run_append]
    exact d.pad c.padOK hw j
  have hi := image_from d nxt c.edges.toList c.last c.imageRows c.imageOK hp c.imageStart hpadded
  have hc := hp.chain c.hist c.localOK
  rw [c.startHist,c.lastHist] at hc
  obtain ⟨n,hn,hr⟩ := raw_return hm hc i
  rw [frontier_pad] at hr
  exact ⟨n,false::v,hn,hi,hr⟩

/-- Kernel-check bounded portions, join without re-evaluating the whole list. -/
def checkRange (f : Nat → Bool) (lo len : Nat) : Bool :=
  (List.range len).all fun i => f (lo+i)

theorem checkRange_join {f : Nat → Bool} {lo a b : Nat}
    (h1 : checkRange f lo a = true) (h2 : checkRange f (lo+a) b = true) :
    checkRange f lo (a+b) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hlt := List.mem_range.mp hi
  by_cases h : i < a
  · exact List.all_eq_true.mp h1 i (List.mem_range.mpr h)
  · have hj : i-a < b := by omega
    change f (lo+i) = true
    rw [show lo+i = lo+a+(i-a) by omega]
    exact List.all_eq_true.mp h2 (i-a) (List.mem_range.mpr hj)

theorem range_full {f : Nat → Bool} {n : Nat}
    (h : checkRange f 0 n = true) : (List.range n).all f = true := by
  simpa [checkRange] using h

theorem array_all_of_range {α : Type} {a : Array α} {f : α → Bool}
    (h : (List.range a.size).all (fun i => match a[i]? with
      | none => false | some x => f x) = true) :
    a.toList.all f = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hx)
  have hr : a[i]? = some x := by rw [Array.getElem?_eq_getElem hi,he]
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa [hr] using hh

#print axioms domainSparse_from
#print axioms FastCertificate.next
#print axioms checkRange_join
end BB6Coverage.Agent38Crossing
