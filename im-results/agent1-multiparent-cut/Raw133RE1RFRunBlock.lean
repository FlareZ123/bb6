import Raw133RunBlock

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent17RE1RF
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent17RunPrefix BB6.Agent17RunBlock

/-- Accelerated return to A0; soundness is checked by primitive replay. -/
def rewrite (l : List Nat) (r : List Block) : Option (List Nat × List Block) :=
  let m := l.headD 0
  let lt := l.tail
  match r with
  | [] => some (lt,[(m+1,4)])
  | (z,a)::rt =>
    if z == 0 || a == 0 || a % 4 != 0 then none
    else if z == 1 then some (lt,(m+2,a)::rt)
    else if z == 2 then
      match rt with
      | [] => some (0::(m+a)::lt,[])
      | (w,b)::xs => some (0::(m+a)::lt,(w+1,b)::xs)
    else if z == 3 then
      match rt with
      | [] => some (0::0::(m+a+2)::lt,[])
      | (w,b)::xs => if w >= 2 then some (0::0::(m+a+2)::lt,(w-1,b)::xs) else none
    else if z == 4 then some (lt,(m+1,a+4)::rt)
    else some (lt,(m+1,4)::(z-4,a)::rt)

/-- Literal 1RB0LA1RC---0RD1LF1LE0RA0RE1RF1LC0LA, with B1 unassigned. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,0⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def traceCheck (key : TraceKey) : Bool :=
  let (l,r,lc,rc) := key
  match rewrite l r with
  | none => false
  | some (l',r') =>
    Sym.progress table (sym l' r' lc rc) 60 (sym l r lc rc)

def needsSecond (r : List Block) : Bool :=
  match r with
  | [] => false
  | (z,_)::_ => z == 2 || z == 3

/-- Only the two run-consuming cases inspect a second right block. -/
def rightPrefixes (g : Graph Block) (s : Nat) : List (Prefix Block) :=
  (g.prefixes 1 s).flatMap fun p =>
    if needsSecond p.word then
      (g.prefixes 1 p.rest).map fun q => ⟨p.word++q.word,q.rest,q.closed⟩
    else [p]

theorem rightPrefixes_complete {g : Graph Block} {s : Nat} {xs : List Block}
    (h : g.Accept s xs) :
    ∃ p ∈ rightPrefixes g s, ∃ ys, xs = p.word++ys ∧ g.Accept p.rest ys ∧ (p.closed = true → ys = []) := by
  obtain ⟨p,hp,ys,he,ha,hc⟩ := Graph.prefixes_complete h 1
  by_cases hn : needsSecond p.word = true
  · obtain ⟨q,hq,zs,he',ha',hc'⟩ := Graph.prefixes_complete ha 1
    refine ⟨⟨p.word++q.word,q.rest,q.closed⟩,?_,zs,?_,ha',hc'⟩
    · unfold rightPrefixes
      apply List.mem_flatMap.mpr
      refine ⟨p,hp,?_⟩
      rw [if_pos hn]
      exact List.mem_map.mpr ⟨q,hq,rfl⟩
    · simp only [he,he',List.append_assoc]
  · refine ⟨p,?_,ys,he,ha,hc⟩
    unfold rightPrefixes
    apply List.mem_flatMap.mpr
    exact ⟨p,hp,by simp [hn]⟩

structure Cert where
  left : Graph Nat
  right : Graph Block
  live : Array (List Nat)
  traces : List TraceKey

def Cert.pairs (c : Cert) : List (Nat × Nat) :=
  (List.range c.live.size).flatMap fun i => (c.live[i]?.getD []).map fun j => (i,j)

def Cert.member (c : Cert) (l r : Nat) : Bool := (c.live[l]?.getD []).contains r

theorem Cert.member_pair {c : Cert} {i j : Nat} (h : c.member i j = true) : (i,j) ∈ c.pairs := by
  have hm : j ∈ c.live[i]?.getD [] := List.contains_iff_mem.mp h
  have hi : i < c.live.size := by
    by_cases hlt : i < c.live.size
    · exact hlt
    · rw [Array.getElem?_eq_none (by omega)] at hm
      simp at hm
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,hm,rfl⟩⟩

def Cert.caseCheck (c : Cert) (p : Prefix Nat) (q : Prefix Block) : Bool :=
  match rewrite p.word q.word with
  | none => false
  | some (l,r) =>
    match c.left.putWord l p.rest,c.right.putWord r q.rest with
    | some i,some j => c.member i j && c.traces.contains (traceKey p q)
    | _,_ => false

def Cert.pairCheck (c : Cert) (ij : Nat × Nat) : Bool :=
  (c.left.prefixes 1 ij.1).all fun p => (rightPrefixes c.right ij.2).all fun q => c.caseCheck p q

def Cert.check (c : Cert) : Bool := c.member 0 0 && c.traces.all traceCheck && c.pairs.all c.pairCheck

def Cert.rowCheck (c : Cert) (i : Nat) : Bool :=
  (c.live[i]?.getD []).all fun j => c.pairCheck (i,j)

theorem Cert.check_of_rows {c : Cert} (h0 : c.member 0 0 = true)
    (htraces : c.traces.all traceCheck = true)
    (hrows : (List.range c.live.size).all c.rowCheck = true) : c.check = true := by
  simp only [Cert.check,Bool.and_eq_true,List.all_eq_true] at hrows ⊢
  refine ⟨⟨h0,List.all_eq_true.mp htraces⟩,?_⟩
  intro ij hij
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hij
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  exact List.all_eq_true.mp (hrows i hi) j hj

def Cert.Inv (c : Cert) (z : Z0) : Prop :=
  ∃ i j l r, (i,j) ∈ c.pairs ∧ c.left.Accept i l ∧ c.right.Accept j r ∧ EqZ z (config l r)

theorem Cert.case_sound {c : Cert} {p : Prefix Nat} {q : Prefix Block} (h : c.caseCheck p q = true)
    (htraces : ∀ x ∈ c.traces, traceCheck x = true)
    {lt : List Nat} {rt : List Block} (hl : c.left.Accept p.rest lt) (hr : c.right.Accept q.rest rt)
    (hcL : p.closed = true → lt = []) (hcR : q.closed = true → rt = []) :
    ∃ n z, 0 < n ∧ run0 table n (config (p.word++lt) (q.word++rt)) = some z ∧ c.Inv z := by
  unfold Cert.caseCheck at h
  cases he : rewrite p.word q.word with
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
        have hp : Sym.progress table (sym l r p.closed q.closed) 60 (sym p.word q.word p.closed q.closed) = true := by
          simpa only [traceKey,traceCheck,he] using ht
        obtain ⟨n,z,hn,hz,hEq⟩ := Sym.progress_sound hp (encL lt) (encR rt)
        rw [sym_realize hcL hcR] at hz hEq
        exact ⟨n,z,hn,hz,i,j,l++lt,r++rt,hm,Graph.putWord_sound hi hl,Graph.putWord_sound hj hr,hEq⟩

theorem Cert.sound (c : Cert) (h : c.check = true) (m : Machine) (hm : compatible table m) : NeverHalts m := by
  simp only [Cert.check,Bool.and_eq_true,List.all_eq_true] at h
  apply never_of_progress table c.Inv _ _ m hm
  · refine ⟨0,0,[],[],?_,Graph.Accept.nil,Graph.Accept.nil,?_⟩
    · exact Cert.member_pair h.1.1
    · exact ⟨rfl,bitEq_sound (a:=[]) (b:=[false]) (by simp [bitEq]),PadEq.refl []⟩
  · intro z hz
    obtain ⟨i,j,l,r,hij,hl,hr,hz⟩ := hz
    obtain ⟨p,hp,lt,heL,haL,hcL⟩ := Graph.prefixes_complete hl 1
    obtain ⟨q,hq,rt,heR,haR,hcR⟩ := rightPrefixes_complete hr
    have hcheck := h.2 (i,j) hij
    simp only [Cert.pairCheck,List.all_eq_true] at hcheck
    obtain ⟨n,w,hn,hw,hInv⟩ := Cert.case_sound (hcheck p hp q hq) h.1.2 haL haR hcL hcR
    rw [← heL,← heR] at hw
    obtain ⟨w',hw',hEq⟩ := hz.symm.run hw
    obtain ⟨i',j',l',r',hij',hl',hr',hInv⟩ := hInv
    exact ⟨n,w',hn,hw',i',j',l',r',hij',hl',hr',hEq.symm.trans hInv⟩

#print axioms Cert.sound
end BB6.Agent17RE1RF
