import Raw133RunPrefix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent17RunBlock
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent17RunPrefix

abbrev Block := Nat × Nat

def encL : List Nat → List Bool
  | [] => []
  | m::ms => List.replicate m true ++ false :: encL ms

def encR : List Block → List Bool
  | [] => []
  | (z,a)::xs => List.replicate z false ++ List.replicate a true ++ encR xs

theorem encL_append (a b : List Nat) : encL (a++b) = encL a ++ encL b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [encL,ih,List.append_assoc]

theorem encR_append (a b : List Block) : encR (a++b) = encR a ++ encR b := by
  induction a with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨z,n⟩; simp [encR,ih,List.append_assoc]

def config (l : List Nat) (r : List Block) : Z0 := ⟨0,false::encL l,encR r⟩

/-- Inverse edges define a language of finite stacks. State zero is exactly empty. -/
structure Graph (α : Type) where
  pops : Array (List (α × Nat))
  pushes : Array (List (α × Nat))

def Graph.edges (g : Graph α) (s : Nat) : List (α × Nat) := g.pops[s]?.getD []

inductive Graph.Accept (g : Graph α) : Nat → List α → Prop
  | nil : Accept g 0 []
  | cons {s t : Nat} {a : α} {xs : List α} : s ≠ 0 → (a,t) ∈ g.edges s → Accept g t xs → Accept g s (a::xs)

theorem Graph.Accept.zero {g : Graph α} {xs : List α} (h : g.Accept 0 xs) : xs = [] := by
  cases h with
  | nil => rfl
  | cons hn _ _ => exact False.elim (hn rfl)

def Graph.put [BEq α] (g : Graph α) (a : α) (t : Nat) : Option Nat := do
  let (_,s) ← (g.pushes[t]?.getD []).find? (fun x => x.1 == a)
  if s != 0 && (g.edges s).contains (a,t) then some s else none

theorem Graph.put_sound [BEq α] [LawfulBEq α] {g : Graph α} {a : α} {s t : Nat} {xs : List α}
    (h : g.put a t = some s) (ha : g.Accept t xs) : g.Accept s (a::xs) := by
  unfold Graph.put at h
  cases hf : (g.pushes[t]?.getD []).find? (fun x => x.1 == a) with
  | none => simp [hf] at h
  | some x =>
    rcases x with ⟨b,u⟩
    rw [hf] at h
    change (if u != 0 && (g.edges u).contains (a,t) then some u else none) = some s at h
    split at h
    next ht =>
      simp only [Option.some.injEq] at h
      subst s
      simp at ht
      exact Graph.Accept.cons ht.1 ht.2 ha
    next => contradiction

def Graph.putWord [BEq α] (g : Graph α) : List α → Nat → Option Nat
  | [],t => some t
  | a::as,t => (g.putWord as t).bind (g.put a)

theorem Graph.putWord_sound [BEq α] [LawfulBEq α] {g : Graph α} {pre xs : List α} {s t : Nat}
    (h : g.putWord pre t = some s) (ha : g.Accept t xs) : g.Accept s (pre++xs) := by
  induction pre generalizing s with
  | nil =>
    have he : t = s := Option.some.inj h
    subst s; exact ha
  | cons a as ih =>
    cases hu : g.putWord as t with
    | none => simp [Graph.putWord,hu] at h
    | some u =>
      have hp : g.put a u = some s := by simpa [Graph.putWord,hu] using h
      exact Graph.put_sound hp (ih hu)

structure Prefix (α : Type) where
  word : List α
  rest : Nat
  closed : Bool
  deriving Repr

/-- Enumerate every prefix of an accepted stack up to the requested depth.
    A closed case has reached the distinguished empty state. -/
def Graph.prefixes (g : Graph α) : Nat → Nat → List (Prefix α)
  | 0,s => [⟨[],s,s == 0⟩]
  | n+1,s => if s == 0 then [⟨[],0,true⟩] else
      (g.edges s).flatMap fun (a,t) => (g.prefixes n t).map fun p => ⟨a::p.word,p.rest,p.closed⟩

theorem Graph.prefixes_complete {g : Graph α} {s : Nat} {xs : List α} (h : g.Accept s xs) (n : Nat) :
    ∃ p ∈ g.prefixes n s, ∃ ys, xs = p.word++ys ∧ g.Accept p.rest ys ∧ (p.closed = true → ys = []) := by
  induction n generalizing s xs with
  | zero =>
    refine ⟨⟨[],s,s==0⟩,by simp [Graph.prefixes],xs,rfl,h,?_⟩
    intro hc
    have he : s = 0 := by simpa using hc
    subst s; exact h.zero
  | succ n ih =>
    cases h with
    | nil => exact ⟨⟨[],0,true⟩,by simp [Graph.prefixes],[],rfl,Graph.Accept.nil,fun _ => rfl⟩
    | cons hs he ha =>
      rename_i t a ys
      obtain ⟨p,hp,zs,hz,hacc,hclose⟩ := ih ha
      refine ⟨⟨a::p.word,p.rest,p.closed⟩,?_,zs,?_,hacc,hclose⟩
      · simp only [Graph.prefixes,beq_iff_eq,if_neg hs,List.mem_flatMap]
        exact ⟨(a,t),he,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
      · simp only [List.cons_append,hz]

/-- The candidate macro is only a discovery heuristic: its output is accepted
    exclusively after the independent symbolic primitive-step replay. -/
def rewrite (l : List Nat) (r : List Block) : Option (List Nat × List Block) := do
  let (n,s,rt) := match r with
    | [] => (0,none,[])
    | (z,a)::xs => if z == 1 then
        match xs with
        | [] => (a,none,[])
        | (w,b)::ys => (a,some (w-1,b),ys)
      else (0,some (z-2,a),xs)
  let k := l.headD 0 + n + 2
  let lt := l.tail
  let raised := k::lt
  match s with
  | none => some (lt,[(k,3)])
  | some (z,a) =>
    if z == 0 then
      if a >= 3 then some (raised,(2,a-2)::rt)
      else if a == 2 then
        match rt with
        | [] => some (raised,[])
        | (w,b)::ys => some (raised,(w+2,b)::ys)
      else
        match rt with
        | [] => some (1::raised,[])
        | (w,b)::ys => if w >= 2 then some (1::raised,(w-1,b)::ys) else none
    else if z == 1 then
      if a >= 2 then some (0::raised,(1,a-1)::rt)
      else match rt with
      | [] => some (0::raised,[])
      | (w,b)::ys => some (0::raised,(w+1,b)::ys)
    else if z == 2 then some (lt,(k,a+3)::rt)
    else some (lt,(k,3)::(z-2,a)::rt)

/-- Two variants differ only at C1. The B1 slot is deliberately unassigned. -/
def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => if v then some (some ⟨true,false,4⟩) else some (some ⟨true,true,2⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def sym (l : List Nat) (r : List Block) (lc rc : Bool) : Sym :=
  ⟨0,⟨false::encL l,lc⟩,⟨encR r,rc⟩⟩

theorem sym_realize {l : List Nat} {r : List Block} {lc rc : Bool} {lt : List Nat} {rt : List Block}
    (hl : lc = true → lt = []) (hr : rc = true → rt = []) :
    (sym l r lc rc).realize (encL lt) (encR rt) = config (l++lt) (r++rt) := by
  simp only [sym,Sym.realize,Word.realize,config,encL_append,encR_append,List.cons_append]
  cases lc <;> cases rc <;> simp_all [encL,encR]

abbrev TraceKey := List Nat × List Block × Bool × Bool

def traceKey (p : Prefix Nat) (q : Prefix Block) : TraceKey := (p.word,q.word,p.closed,q.closed)

def traceCheck (key : TraceKey) : Bool :=
  let (l,r,lc,rc) := key
  match rewrite l r with
  | none => false
  | some (l',r') =>
    Sym.progress (table false) (sym l' r' lc rc) 70 (sym l r lc rc) &&
    Sym.progress (table true) (sym l' r' lc rc) 70 (sym l r lc rc)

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
  (c.left.prefixes 1 ij.1).all fun p => (c.right.prefixes 3 ij.2).all fun q => c.caseCheck p q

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
    (hcL : p.closed = true → lt = []) (hcR : q.closed = true → rt = []) (v : Bool) :
    ∃ n z, 0 < n ∧ run0 (table v) n (config (p.word++lt) (q.word++rt)) = some z ∧ c.Inv z := by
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
        simp only [traceKey,traceCheck,he,Bool.and_eq_true] at ht
        have hp : Sym.progress (table v) (sym l r p.closed q.closed) 70 (sym p.word q.word p.closed q.closed) = true := by
          cases v
          · exact ht.1
          · exact ht.2
        obtain ⟨n,z,hn,hz,hEq⟩ := Sym.progress_sound hp (encL lt) (encR rt)
        rw [sym_realize hcL hcR] at hz hEq
        exact ⟨n,z,hn,hz,i,j,l++lt,r++rt,hm,Graph.putWord_sound hi hl,Graph.putWord_sound hj hr,hEq⟩

theorem Cert.sound (c : Cert) (h : c.check = true) (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  simp only [Cert.check,Bool.and_eq_true,List.all_eq_true] at h
  apply never_of_progress (table v) c.Inv _ _ m hm
  · refine ⟨0,0,[],[],?_,Graph.Accept.nil,Graph.Accept.nil,?_⟩
    · exact Cert.member_pair h.1.1
    · exact ⟨rfl,bitEq_sound (a:=[]) (b:=[false]) (by simp [bitEq]),PadEq.refl []⟩
  · intro z hz
    obtain ⟨i,j,l,r,hij,hl,hr,hz⟩ := hz
    obtain ⟨p,hp,lt,heL,haL,hcL⟩ := Graph.prefixes_complete hl 1
    obtain ⟨q,hq,rt,heR,haR,hcR⟩ := Graph.prefixes_complete hr 3
    have hcheck := h.2 (i,j) hij
    simp only [Cert.pairCheck,List.all_eq_true] at hcheck
    obtain ⟨n,w,hn,hw,hInv⟩ := Cert.case_sound (hcheck p hp q hq) h.1.2 haL haR hcL hcR v
    rw [← heL,← heR] at hw
    obtain ⟨w',hw',hEq⟩ := hz.symm.run hw
    obtain ⟨i',j',l',r',hij',hl',hr',hInv⟩ := hInv
    exact ⟨n,w',hn,hw',i',j',l',r',hij',hl',hr',hEq.symm.trans hInv⟩

#print axioms Cert.sound
end BB6.Agent17RunBlock
