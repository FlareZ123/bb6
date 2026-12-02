import A38CrossingLanguages
namespace BB6Coverage.Agent38Crossing

/-- Certificate rows name their successors by index. The kernel checks the
    full successor equality, avoiding repeated linear searches. -/
def domainIndexedRow (d : DFA) (edges : List Edge) (fin : List Nat)
    (rows : Array DRow) (links : Array (Nat × Nat)) (i : Nat) : Bool :=
  match rows[i]?, links[i]? with
  | some r, some l =>
    (!d.accept (some r.1) || r.2.any fin.contains) &&
      [false,true].all (fun b => match d.step r.1 b with
        | none => true
        | some q => rows[if b then l.2 else l.1]? == some (q,post edges r.2 b))
  | _,_ => false

def domainIndexedOK (d : DFA) (edges : List Edge) (fin : List Nat)
    (rows : Array DRow) (links : Array (Nat × Nat)) : Bool :=
  (List.range rows.size).all (domainIndexedRow d edges fin rows links)

theorem domainIndexed_sound {d edges fin rows links}
    (ok : domainIndexedOK d edges fin rows links = true) :
    rows.toList.all (domainRowOK d edges fin rows.toList) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hr)
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have hrow : rows[i]? = some r := by rw [Array.getElem?_eq_getElem hi,he]
  unfold domainIndexedRow at h
  rw [hrow] at h
  cases hl : links[i]? with
  | none => simp [hl] at h
  | some l =>
    simp only [hl,Bool.and_eq_true] at h
    simp only [domainRowOK,Bool.and_eq_true]
    refine ⟨h.1,List.all_eq_true.mpr ?_⟩
    intro b hb
    have ht := List.all_eq_true.mp h.2 b hb
    cases hs : d.step r.1 b with
    | none => rfl
    | some q =>
      apply List.contains_iff_mem.mpr
      apply Array.mem_def.mp
      apply Array.mem_iff_getElem?.mpr
      exact ⟨if b then l.2 else l.1,by simpa [hs] using ht⟩

def imageIndexedRow (d nxt : DFA) (edges : Array Edge) (last : Nat)
    (rows : Array IRow) (links : Array (Array Nat)) (i : Nat) : Bool :=
  match rows[i]?, links[i]? with
  | some r, some l =>
    (!d.accept (some r.1) || r.2.2 != last || nxt.accept r.2.1) &&
    (List.range edges.size).all (fun j => match edges[j]? with
      | none => false
      | some e => if e.src == r.2.2 then
        match d.step r.1 e.x with
        | none => true
        | some q => match l[j]? with
          | none => false
          | some k => rows[k]? == some (q,r.2.1.bind (fun u => nxt.step u e.y),e.dst)
        else true)
  | _,_ => false

def imageIndexedOK (d nxt : DFA) (edges : Array Edge) (last : Nat)
    (rows : Array IRow) (links : Array (Array Nat)) : Bool :=
  (List.range rows.size).all (imageIndexedRow d nxt edges last rows links)

theorem imageIndexed_sound {d nxt edges last rows links}
    (ok : imageIndexedOK d nxt edges last rows links = true) :
    rows.toList.all (imageRowOK d nxt edges.toList last rows.toList) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hr)
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have hrow : rows[i]? = some r := by rw [Array.getElem?_eq_getElem hi,he]
  unfold imageIndexedRow at h
  rw [hrow] at h
  cases hl : links[i]? with
  | none => simp [hl] at h
  | some l =>
    simp only [hl,Bool.and_eq_true] at h
    simp only [imageRowOK,Bool.and_eq_true]
    refine ⟨h.1,List.all_eq_true.mpr ?_⟩
    intro e he
    obtain ⟨j,hj,hej⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr he)
    have ht := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
    have hedge : edges[j]? = some e := by rw [Array.getElem?_eq_getElem hj,hej]
    rw [hedge] at ht
    by_cases hsrc : e.src = r.2.2
    · simp only [hsrc,beq_self_eq_true,ite_true] at ht ⊢
      cases hs : d.step r.1 e.x with
      | none => rfl
      | some q =>
        rw [hs] at ht
        cases hk : l[j]? with
        | none => simp [hk] at ht
        | some k =>
          simp only [hk,beq_iff_eq] at ht
          apply List.contains_iff_mem.mpr
          exact Array.mem_def.mp (Array.mem_iff_getElem?.mpr ⟨k,ht⟩)
    · simp [hsrc]

#print axioms domainIndexed_sound
#print axioms imageIndexed_sound
end BB6Coverage.Agent38Crossing
