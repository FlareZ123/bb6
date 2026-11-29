import H1142RegularBridge

namespace BB6.Agent6H1142.Regular

structure PairDFA where
  edges : List (List (Nat × Nat × Nat))
  final : Nat
  deriving Repr

def PairDFA.step (d : PairDFA) (s a b : Nat) : Option Nat :=
  ((d.edges[s]?.getD []).find? (fun (x,y,_) => x == a && y == b)).map (fun e => e.2.2)

def PairDFA.run (d : PairDFA) (s : Nat) : List Nat → List Nat → Option Nat
  | [],[] => some s
  | a::x,b::y => (d.step s a b).bind (fun t => d.run t x y)
  | _,_ => none

def PairDFA.accept (d : PairDFA) (x y : List Nat) : Prop := d.run 0 x y = some d.final

theorem PairDFA.run_len {d : PairDFA} {s t : Nat} {x y : List Nat} (h : d.run s x y = some t) : x.length = y.length := by
  induction x generalizing y s with
  | nil => cases y <;> simp_all [PairDFA.run]
  | cons a x ih =>
    cases y with
    | nil => simp [PairDFA.run] at h
    | cons b y =>
      simp only [PairDFA.run] at h
      cases he : d.step s a b with
      | none => simp [he] at h
      | some u => simpa using congrArg Nat.succ (ih (by simpa [he] using h))

theorem PairDFA.run_append {d : PairDFA} {s t : Nat} {x y : List Nat} (h : d.run s x y = some t) (u v : List Nat) :
    d.run s (x++u) (y++v) = d.run t u v := by
  induction x generalizing y s with
  | nil =>
    cases y with
    | nil => have he : s = t := Option.some.inj h; subst s; rfl
    | cons b y => simp [PairDFA.run] at h
  | cons a x ih =>
    cases y with
    | nil => simp [PairDFA.run] at h
    | cons b y =>
      cases he : d.step s a b with
      | none => simp [PairDFA.run,he] at h
      | some k =>
        simp only [PairDFA.run,he,Option.bind_some] at h
        simpa only [List.cons_append,PairDFA.run,he,Option.bind_some] using ih h

theorem PairDFA.run_context (d : PairDFA) (s : Nat) (h0 : d.step s 0 0 = some s) (h1 : d.step s 1 1 = some s) (w : List Bool) :
    d.run s (w.map plain) (w.map plain) = some s := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [plain,PairDFA.run,h0,h1,ih]

theorem PairDFA.frame_accept {d : PairDFA} {x y u v : List Nat}
    (h0 : d.step 0 0 0 = some 0) (h1 : d.step 0 1 1 = some 0)
    (h2 : d.step d.final 0 0 = some d.final) (h3 : d.step d.final 1 1 = some d.final)
    (h : d.accept x y) (hf : Frame x y u v) : d.accept u v := by
  obtain ⟨L,R,rfl,rfl⟩ := hf
  unfold PairDFA.accept at *
  rw [List.append_assoc,List.append_assoc,PairDFA.run_append (d.run_context 0 h0 h1 L),PairDFA.run_append h]
  exact d.run_context d.final h2 h3 R

-- The concrete tables below are the seven stage DFAs. Missing edges reject.
def d0 : PairDFA := ⟨[
  [(0,0,0),(0,8,1),(1,1,0),(1,9,1)],
  [(6,1,2)],
  [(0,0,2),(1,1,2)],
],2⟩

def d1 : PairDFA := ⟨[
  [(0,0,0),(1,1,0),(8,1,1),(9,0,2)],
  [(0,10,3),(1,11,3)],
  [(0,1,1),(1,0,2)],
  [(0,0,3),(1,1,3)],
],3⟩

def d2 : PairDFA := ⟨[
  [(0,0,0),(0,10,1),(1,1,0),(1,11,1),(10,10,2),(11,11,2)],
  [(1,0,3)],
  [(0,0,2),(1,1,2)],
  [(0,1,1),(10,1,2)],
],2⟩

def d3 : PairDFA := ⟨[
  [(0,0,0),(0,1,1),(1,1,0),(11,0,2)],
  [(10,7,3)],
  [(0,2,3),(1,3,3)],
  [(0,0,3),(1,1,3)],
],3⟩

def d4 : PairDFA := ⟨[
  [(0,0,0),(1,1,0),(2,0,1),(2,2,2),(3,3,2),(6,6,2),(7,7,2)],
  [(1,0,1),(1,2,2)],
  [(0,0,2),(1,1,2)],
],2⟩

def d5 : PairDFA := ⟨[
  [(0,0,0),(1,1,0),(2,1,1),(3,0,2),(6,6,3),(7,7,3)],
  [(0,1,4)],
  [(0,1,4),(1,13,3)],
  [(0,0,3),(1,1,3)],
  [(0,6,3),(1,7,3)],
],3⟩

def d6 : PairDFA := ⟨[
  [(0,0,0),(0,6,1),(1,1,0),(6,6,2),(13,13,2)],
  [(1,0,1),(7,0,2)],
  [(0,0,2),(1,1,2)],
],2⟩

def sectionDFA : PairDFA := ⟨[
  [(0,0,0),(0,1,1),(0,6,2),(1,0,3),(1,1,0),(1,6,4)],
  [(6,0,5),(6,6,6)],
  [(1,0,7)],
  [(6,0,8),(6,6,9)],
  [(6,0,10)],
  [(0,0,11),(0,1,12),(0,6,13),(1,0,14),(1,6,15)],
  [(0,0,15)],
  [(1,0,7),(6,0,16)],
  [(0,1,17),(1,0,8),(1,6,9)],
  [(1,0,10)],
  [(1,0,16)],
  [(1,0,11),(1,1,12),(1,6,13)],
  [(0,1,18)],
  [(1,0,15)],
  [(0,1,18),(1,13,19)],
  [(0,0,20)],
  [(0,0,21)],
  [(1,0,5),(1,6,6)],
  [(0,6,19)],
  [(0,0,19),(1,1,19)],
  [(1,0,19)],
  [(0,1,19)],
],19⟩


def stages : List PairDFA := [d0,d1,d2,d3,d4,d5,d6]

theorem accept_d0 {x y : List Nat} (h : Cstep x y) : d0.accept x y := by
  obtain ⟨u,v,⟨b,rfl,rfl⟩,hf⟩ := h
  apply PairDFA.frame_accept rfl rfl rfl rfl _ hf
  cases b <;> rfl

theorem run_d1_loop (n : Nat) : d1.run 2 (List.replicate n 1) (List.replicate n 0) = some 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,PairDFA.run,show d1.step 2 1 0 = some 2 from rfl,Option.bind_some] using ih

theorem accept_d1 {x y : List Nat} (h : Dsweep x y) : d1.accept x y := by
  obtain ⟨u,v,hp,hf⟩ := h
  apply PairDFA.frame_accept rfl rfl rfl rfl _ hf
  rcases hp with ⟨b,rfl,rfl⟩|⟨n,b,rfl,rfl⟩
  · cases b <;> rfl
  · unfold PairDFA.accept
    change d1.run 2 (List.replicate n 1 ++ [0,plain b]) (List.replicate n 0 ++ [1,mark 4 b]) = some 3
    rw [PairDFA.run_append (run_d1_loop n)]
    cases b <;> rfl

theorem run_d2_loop (n : Nat) : d2.run 1 (blocks [1,0] n) (blocks [0,1] n) = some 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change d2.run 1 (blocks [1,0] n) (blocks [0,1] n) = some 1
    exact ih

theorem accept_d2 {x y : List Nat} (h : Eloop x y) : d2.accept x y := by
  obtain ⟨u,v,hp,hf⟩ := h
  apply PairDFA.frame_accept rfl rfl rfl rfl _ hf
  rcases hp with ⟨b,rfl,rfl⟩|⟨n,b,rfl,rfl⟩
  · cases b <;> rfl
  · cases b <;> (change d2.run 1 (blocks [1,0] n ++ [1,10]) (blocks [0,1] n ++ [0,1]) = some 2; rw [PairDFA.run_append (run_d2_loop n)]; rfl)

theorem accept_d3 {x y : List Nat} (h : Eexit x y) : d3.accept x y := by
  obtain ⟨u,v,hp,hf⟩ := h
  apply PairDFA.frame_accept rfl rfl rfl rfl _ hf
  rcases hp with ⟨b,rfl,rfl⟩|⟨rfl,rfl⟩
  · cases b <;> rfl
  · rfl

theorem run_d4_loop (n : Nat) : d4.run 1 (List.replicate n 1) (List.replicate n 0) = some 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,PairDFA.run,show d4.step 1 1 0 = some 1 from rfl,Option.bind_some] using ih

theorem accept_d4 {x y : List Nat} (h : Aloop x y) : d4.accept x y := by
  obtain ⟨u,v,hp,hf⟩ := h
  apply PairDFA.frame_accept rfl rfl rfl rfl _ hf
  rcases hp with ⟨q,b,hq,rfl,rfl⟩|⟨n,rfl,rfl⟩
  · rcases hq with rfl|rfl <;> cases b <;> rfl
  · change d4.run 1 (1::List.replicate n 1) (List.replicate n 0 ++ [2]) = some 2
    rw [show 1::List.replicate n 1 = List.replicate n 1 ++ [1] by rw [rep_cons]; simp]
    rw [PairDFA.run_append (run_d4_loop n)]
    rfl

theorem accept_d5 {x y : List Nat} (h : Aexit x y) : d5.accept x y := by
  obtain ⟨u,v,hp,hf⟩ := h
  apply PairDFA.frame_accept rfl rfl rfl rfl _ hf
  rcases hp with ⟨b,rfl,rfl⟩|⟨b,rfl,rfl⟩|⟨b,rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | cases b <;> rfl | rfl

theorem run_d6_loop (n : Nat) : d6.run 1 (List.replicate n 1) (List.replicate n 0) = some 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,PairDFA.run,show d6.step 1 1 0 = some 1 from rfl,Option.bind_some] using ih

theorem accept_d6 {x y : List Nat} (h : Cfinish x y) : d6.accept x y := by
  obtain ⟨u,v,hp,hf⟩ := h
  apply PairDFA.frame_accept rfl rfl rfl rfl _ hf
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨n,rfl,rfl⟩
  · rfl
  · rfl
  · change d6.run 1 (List.replicate n 1 ++ [7]) (List.replicate n 0 ++ [0]) = some 2
    rw [PairDFA.run_append (run_d6_loop n)]
    rfl

inductive ChainRun : List PairDFA → List Nat → List Nat → List Nat → List Nat → Prop where
  | nil (x : List Nat) : ChainRun [] [] [] x x
  | cons {d ds s ss t ts x y z} : d.run s x y = some t → ChainRun ds ss ts y z →
      ChainRun (d::ds) (s::ss) (t::ts) x z

def chainNext : List PairDFA → List Nat → Nat → List (Nat × List Nat)
  | [],[],a => [(a,[])]
  | d::ds,s::ss,a => ((d.edges[s]?.getD []).flatMap fun (x,y,t) =>
      if x = a then (chainNext ds ss y).map (fun (b,ts) => (b,t::ts)) else [])
  | _,_,_ => []

def chainEdges : List PairDFA → List Nat → List (Nat × Nat × List Nat)
  | d::ds,s::ss => (d.edges[s]?.getD []).flatMap fun (a,_,_) =>
      (chainNext (d::ds) (s::ss) a).map (fun (b,ts) => (a,b,ts))
  | _,_ => []

theorem PairDFA.step_mem {d : PairDFA} {s a b t : Nat} (h : d.step s a b = some t) :
    (a,b,t) ∈ d.edges[s]?.getD [] := by
  unfold PairDFA.step at h
  cases hf : (d.edges[s]?.getD []).find? (fun (x,y,_) => x == a && y == b) with
  | none => simp [hf] at h
  | some e =>
    rcases e with ⟨x,y,u⟩
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp at hp
    obtain ⟨rfl,rfl⟩ := hp
    simp [hf] at h
    subst u
    exact hm

theorem ChainRun.empty {ds ss ts y} (h : ChainRun ds ss ts [] y) : ss = ts ∧ y = [] := by
  induction ds generalizing ss ts y with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    cases h with
    | @cons _ _ s ss t ts _ mid _ hd hc =>
      cases mid with
      | nil =>
        have he : s = t := Option.some.inj hd
        obtain ⟨he',hy⟩ := ih hc
        exact ⟨by rw [he,he'],hy⟩
      | cons b mid => simp [PairDFA.run] at hd

theorem ChainRun.uncons {ds ss ts a b x y} (h : ChainRun ds ss ts (a::x) (b::y)) :
    ∃ us, (b,us) ∈ chainNext ds ss a ∧ ChainRun ds us ts x y := by
  induction ds generalizing ss ts a b x y with
  | nil =>
    cases h
    exact ⟨[],by simp [chainNext],ChainRun.nil _⟩
  | cons d ds ih =>
    cases h with
    | @cons _ _ s ss t ts _ mid _ hd hc =>
      cases mid with
      | nil => simp [PairDFA.run] at hd
      | cons c mid =>
        obtain ⟨u,hu,hr⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨us,hm,hc'⟩ := ih hc
        refine ⟨u::us,?_,ChainRun.cons hr hc'⟩
        simp only [chainNext,List.mem_flatMap]
        refine ⟨(a,c,u),PairDFA.step_mem hu,?_⟩
        simp only [ite_true,List.mem_map]
        exact ⟨(b,us),hm,rfl⟩

theorem chainNext_edge {d : PairDFA} {ds : List PairDFA} {s : Nat} {ss : List Nat} {a b : Nat} {ts : List Nat}
    (h : (b,ts) ∈ chainNext (d::ds) (s::ss) a) : (a,b,ts) ∈ chainEdges (d::ds) (s::ss) := by
  have h' := h
  simp only [chainNext,List.mem_flatMap] at h'
  obtain ⟨⟨x,y,t⟩,hm,hx⟩ := h'
  by_cases he : x = a
  · subst x
    simp only [chainEdges,List.mem_flatMap,List.mem_map]
    exact ⟨(a,y,t),hm,(b,ts),h,rfl⟩
  · simp [he] at hx

-- The simulation certificate tracks the seven-way product together with
-- the compact DFA. none denotes its implicit rejecting sink.
def sinkStep (d : PairDFA) (s : Option Nat) (a b : Nat) : Option Nat := s.bind (fun q => d.step q a b)

def simCheck (ds : List PairDFA) (d : PairDFA) (T : List (List Nat × Option Nat)) : Bool :=
  T.all fun (ss,s) =>
    (ss != ds.map PairDFA.final || s == some d.final) &&
    (chainEdges ds ss).all fun (a,b,ts) => T.contains (ts,sinkStep d s a b)

theorem ChainRun.length_eq {ds ss ts x y} (h : ChainRun ds ss ts x y) : x.length = y.length := by
  induction h with
  | nil => rfl
  | cons hd hc ih => exact (PairDFA.run_len hd).trans ih

theorem sim_run {d : PairDFA} {ds : List PairDFA} {T : List (List Nat × Option Nat)}
    (hcheck : simCheck ds d T = true) {ss ts : List Nat} {s : Option Nat} {x y : List Nat}
    (hstart : (ss,s) ∈ T) (h : ChainRun ds ss ts x y) (hf : ts = ds.map PairDFA.final) (hn : ds ≠ []) :
    s.bind (fun q => d.run q x y) = some d.final := by
  induction x generalizing ss s y with
  | nil =>
    obtain ⟨he,hy⟩ := h.empty
    subst y; subst ss; subst ts
    have hh := List.all_eq_true.mp hcheck (ds.map PairDFA.final,s) hstart
    simp at hh
    simp_all [PairDFA.run]
  | cons a x ih =>
    cases y with
    | nil =>
      have hlen := h.length_eq
      simp at hlen
    | cons b y =>
      obtain ⟨us,hu,hr⟩ := h.uncons
      have hm : (a,b,us) ∈ chainEdges ds ss := by
        cases ds with
        | nil => contradiction
        | cons d' ds =>
          cases ss with
          | nil => simp [chainNext] at hu
          | cons q ss => exact chainNext_edge hu
      have hh := List.all_eq_true.mp hcheck (ss,s) hstart
      have hnext := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2) (a,b,us) hm
      have hs : (us,sinkStep d s a b) ∈ T := List.contains_iff_mem.mp hnext
      have H := ih hs hr
      cases s <;> simp_all [sinkStep,PairDFA.run]


def simulation : List (List Nat × Option Nat) := [
  ([0,0,0,0,0,0,0],some 0),
  ([1,1,1,2,0,0,0],some 0),
  ([0,0,0,1,0,0,0],some 1),
  ([1,1,0,0,0,0,0],some 1),
  ([0,0,0,0,0,0,1],some 2),
  ([1,1,1,2,0,0,1],some 2),
  ([0,0,1,2,0,0,0],some 3),
  ([1,2,0,0,0,0,0],some 3),
  ([1,2,0,1,0,0,0],some 0),
  ([0,0,1,2,0,0,1],some 4),
  ([1,2,0,0,0,0,1],some 4),
  ([2,3,2,2,0,0,0],some 5),
  ([2,3,2,2,0,0,1],some 6),
  ([0,0,0,1,0,0,1],none),
  ([1,1,0,0,0,0,1],none),
  ([0,0,0,0,0,0,1],some 7),
  ([1,2,0,1,0,0,1],some 7),
  ([1,1,3,3,1,0,0],none),
  ([1,1,3,3,2,1,0],none),
  ([1,1,3,3,1,0,1],none),
  ([0,0,3,3,1,0,0],none),
  ([0,0,3,3,2,1,0],none),
  ([0,0,3,3,1,0,1],none),
  ([2,2,0,0,0,0,0],some 8),
  ([2,2,0,1,0,0,0],none),
  ([2,2,0,0,0,0,1],some 9),
  ([1,1,3,3,2,1,1],none),
  ([0,0,3,3,2,1,1],none),
  ([2,2,0,1,0,0,1],some 10),
  ([2,3,2,3,1,0,0],some 11),
  ([2,3,2,3,2,1,0],some 12),
  ([2,3,2,3,1,0,1],some 13),
  ([2,3,2,3,2,2,0],some 14),
  ([2,3,2,3,2,2,1],some 15),
  ([2,3,2,3,2,1,1],some 15),
  ([0,0,1,3,2,3,2],none),
  ([1,2,1,3,2,3,2],none),
  ([2,2,1,3,2,3,2],some 16),
  ([0,0,1,3,1,0,0],none),
  ([0,0,1,3,2,1,0],none),
  ([0,0,1,3,1,0,1],none),
  ([1,2,1,3,1,0,0],none),
  ([1,2,1,3,2,1,0],none),
  ([1,2,1,3,1,0,1],none),
  ([0,0,1,3,2,1,1],none),
  ([1,2,1,3,2,1,1],none),
  ([2,1,1,2,0,0,0],none),
  ([2,1,0,0,0,0,0],some 17),
  ([2,1,1,2,0,0,1],none),
  ([2,1,0,0,0,0,1],none),
  ([2,3,2,3,2,4,0],some 18),
  ([2,3,2,3,2,3,2],some 19),
  ([2,3,2,3,2,4,1],some 20),
  ([1,1,3,3,2,3,2],none),
  ([0,0,3,3,2,3,2],none),
  ([2,1,3,3,2,3,2],some 21),
  ([1,1,3,3,2,4,0],none),
  ([0,0,3,3,2,4,0],none),
  ([1,1,3,3,2,4,1],none),
  ([0,0,3,3,2,4,1],none),
]

theorem sim_ok : simCheck stages sectionDFA simulation = true := by decide

theorem section_chain {x y : List Nat} (h : SectionRel x y) :
    ChainRun stages [0,0,0,0,0,0,0] (stages.map PairDFA.final) x y := by
  obtain ⟨u,h0,v,h1,w,⟨m,h2,h3⟩,z,⟨n,h4,h5⟩,h6⟩ := h
  exact ChainRun.cons (accept_d0 h0) (ChainRun.cons (accept_d1 h1)
    (ChainRun.cons (accept_d2 h2) (ChainRun.cons (accept_d3 h3)
      (ChainRun.cons (accept_d4 h4) (ChainRun.cons (accept_d5 h5)
        (ChainRun.cons (accept_d6 h6) (ChainRun.nil _)))))))

theorem sectionDFA_sound {x y : List Nat} (h : SectionRel x y) : sectionDFA.accept x y := by
  exact sim_run sim_ok (show ([0,0,0,0,0,0,0],some 0) ∈ simulation by decide)
    (section_chain h) rfl (by decide)

#print axioms sectionDFA_sound
end BB6.Agent6H1142.Regular
