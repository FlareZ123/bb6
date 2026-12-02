import A38CrossingIndexed
namespace BB6Coverage.Agent38Crossing

/-- Group edges by source history. One global check ensures no edge is
    omitted from its source bucket. Extra edges are harmless for closure. -/
def bucketOK (edges : List Edge) (buckets : Array (List Edge)) : Bool :=
  edges.all fun e => decide (e ∈ buckets.getD e.src [])

/-- Sparse image certificate: each outgoing edge has an explicit successor
    index. All edge labels and destinations are rechecked in the kernel. -/
def sparseImageRow (d nxt : DFA) (buckets : Array (List Edge)) (last : Nat)
    (rows : Array IRow) (links : Array (List (Edge × Nat))) (i : Nat) : Bool :=
  match rows[i]?, links[i]? with
  | some r, some l =>
    (!d.accept (some r.1) || r.2.2 != last || nxt.accept r.2.1) &&
    decide (l.map Prod.fst = buckets.getD r.2.2 []) &&
    l.all (fun (e,k) => match d.step r.1 e.x with
      | none => true
      | some q => rows[k]? == some (q,r.2.1.bind (fun u => nxt.step u e.y),e.dst))
  | _,_ => false

def sparseImageOK (d nxt : DFA) (buckets : Array (List Edge)) (last : Nat)
    (rows : Array IRow) (links : Array (List (Edge × Nat))) : Bool :=
  (List.range rows.size).all (sparseImageRow d nxt buckets last rows links)

theorem sparseImage_sound {d nxt edges buckets last rows links}
    (bok : bucketOK edges buckets = true)
    (ok : sparseImageOK d nxt buckets last rows links = true) :
    rows.toList.all (imageRowOK d nxt edges last rows.toList) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hr)
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have hrow : rows[i]? = some r := by rw [Array.getElem?_eq_getElem hi,he]
  unfold sparseImageRow at h
  rw [hrow] at h
  cases hl : links[i]? with
  | none => simp [hl] at h
  | some l =>
    simp only [hl,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [imageRowOK,Bool.and_eq_true]
    refine ⟨h.1.1,List.all_eq_true.mpr ?_⟩
    intro e he
    by_cases hs : e.src = r.2.2
    · have hem : e ∈ buckets.getD e.src [] := of_decide_eq_true (List.all_eq_true.mp bok e he)
      rw [hs,← h.1.2] at hem
      obtain ⟨pair,hpair,heq⟩ := List.mem_map.mp hem
      rcases pair with ⟨x,k⟩
      change x = e at heq
      subst x
      have ht := List.all_eq_true.mp h.2 _ hpair
      simp only [hs,beq_self_eq_true,ite_true]
      cases hd : d.step r.1 e.x with
      | none => rfl
      | some q =>
        simp only [hd,beq_iff_eq] at ht
        apply List.contains_iff_mem.mpr
        exact Array.mem_def.mp (Array.mem_iff_getElem?.mpr ⟨k,ht⟩)
    · simp [hs]

#print axioms sparseImage_sound
end BB6Coverage.Agent38Crossing
