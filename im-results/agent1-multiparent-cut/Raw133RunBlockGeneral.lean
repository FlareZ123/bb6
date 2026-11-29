import Raw133RunBlock

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent17RunBlockGeneral
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent17RunPrefix BB6.Agent17RunBlock

/-- A proposed rewrite has no trusted status until all symbolic primitive replays pass. -/
structure Spec where
  table : PartialMachine
  rewrite : List Nat → List Block → Option (List Nat × List Block)
  fuel : Nat
  leftDepth : Nat
  rightDepth : Graph Block → Nat → Nat

def traceCheck (s : Spec) (key : TraceKey) : Bool :=
  let (l,r,lc,rc) := key
  match s.rewrite l r with
  | none => false
  | some (l',r') => Sym.progress s.table (sym l' r' lc rc) s.fuel (sym l r lc rc)

def caseCheck (s : Spec) (c : Cert) (p : Prefix Nat) (q : Prefix Block) : Bool :=
  match s.rewrite p.word q.word with
  | none => false
  | some (l,r) =>
    match c.left.putWord l p.rest,c.right.putWord r q.rest with
    | some i,some j => c.member i j && c.traces.contains (traceKey p q)
    | _,_ => false

def pairCheck (s : Spec) (c : Cert) (ij : Nat × Nat) : Bool :=
  (c.left.prefixes s.leftDepth ij.1).all fun p =>
    (c.right.prefixes (s.rightDepth c.right ij.2) ij.2).all fun q => caseCheck s c p q

def check (s : Spec) (c : Cert) : Bool :=
  c.member 0 0 && c.traces.all (traceCheck s) && c.pairs.all (pairCheck s c)

theorem case_sound {s : Spec} {c : Cert} {p : Prefix Nat} {q : Prefix Block}
    (h : caseCheck s c p q = true)
    (htraces : ∀ x ∈ c.traces, traceCheck s x = true)
    {lt : List Nat} {rt : List Block} (hl : c.left.Accept p.rest lt) (hr : c.right.Accept q.rest rt)
    (hcL : p.closed = true → lt = []) (hcR : q.closed = true → rt = []) :
    ∃ n z, 0 < n ∧ run0 s.table n (config (p.word++lt) (q.word++rt)) = some z ∧ c.Inv z := by
  unfold caseCheck at h
  cases he : s.rewrite p.word q.word with
  | none => simp [he] at h
  | some x =>
    rcases x with ⟨l,r⟩
    cases hi : c.left.putWord l p.rest with
    | none => simp [he,hi] at h
    | some i =>
      cases hj : c.right.putWord r q.rest with
      | none => simp [he,hi,hj] at h
      | some j =>
        simp only [he,hi,hj,Bool.and_eq_true] at h
        have hm : (i,j) ∈ c.pairs := Cert.member_pair h.1
        have ht := htraces (traceKey p q) (List.contains_iff_mem.mp h.2)
        simp only [traceKey,traceCheck,he] at ht
        obtain ⟨n,z,hn,hz,hEq⟩ := Sym.progress_sound ht (encL lt) (encR rt)
        rw [sym_realize hcL hcR] at hz hEq
        exact ⟨n,z,hn,hz,i,j,l++lt,r++rt,hm,Graph.putWord_sound hi hl,Graph.putWord_sound hj hr,hEq⟩

theorem sound (s : Spec) (c : Cert) (h : check s c = true)
    (m : Machine) (hm : compatible s.table m) : NeverHalts m := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  apply never_of_progress s.table c.Inv _ _ m hm
  · refine ⟨0,0,[],[],?_,Graph.Accept.nil,Graph.Accept.nil,?_⟩
    · exact Cert.member_pair h.1.1
    · exact ⟨rfl,bitEq_sound (a:=[]) (b:=[false]) (by simp [bitEq]),PadEq.refl []⟩
  · intro z hz
    obtain ⟨i,j,l,r,hij,hl,hr,hz⟩ := hz
    obtain ⟨p,hp,lt,heL,haL,hcL⟩ := Graph.prefixes_complete hl s.leftDepth
    obtain ⟨q,hq,rt,heR,haR,hcR⟩ := Graph.prefixes_complete hr (s.rightDepth c.right j)
    have hcheck := h.2 (i,j) hij
    simp only [pairCheck,List.all_eq_true] at hcheck
    obtain ⟨n,w,hn,hw,hInv⟩ := case_sound (hcheck p hp q hq) h.1.2 haL haR hcL hcR
    rw [← heL,← heR] at hw
    obtain ⟨w',hw',hEq⟩ := hz.symm.run hw
    obtain ⟨i',j',l',r',hij',hl',hr',hInv⟩ := hInv
    exact ⟨n,w',hn,hw',i',j',l',r',hij',hl',hr',hEq.symm.trans hInv⟩

#print axioms sound
end BB6.Agent17RunBlockGeneral
