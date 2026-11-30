import Std

namespace BB6.Agent13.Box33D18V22M2Language
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

-- Edge labels: current crossing sequence, input cell; next crossing sequence, output cell.
def tstep : Nat → Bool → List (Nat × Bool)
  | 0, false => [(0,false)]
  | 0, true => [(0,true)]
  | 1, false => [(0,true)]
  | 1, true => [(9,false),(13,true)]
  | 2, false => [(4,false)]
  | 4, true => [(5,true)]
  | 5, false => [(6,false)]
  | 6, false => [(1,false)]
  | 8, false => [(11,true)]
  | 8, true => [(10,true)]
  | 9, false => [(8,false)]
  | 10, false => [(12,false)]
  | 10, true => [(8,false)]
  | 11, false => [(1,false)]
  | 12, true => [(0,false)]
  | 13, false => [(14,false)]
  | 14, true => [(15,true)]
  | 15, false => [(16,true)]
  | 16, false => [(17,false)]
  | 17, false => [(0,false)]
  | 17, true => [(13,false)]
  | _, _ => []

inductive Path : Nat → Nat → List Bool → List Bool → Prop
  | nil (t : Nat) : Path t t [] []
  | cons {t u v : Nat} {b c : Bool} {w z : List Bool} :
      (u,c) ∈ tstep t b → Path u v w z → Path t v (b::w) (c::z)

def table : List (Nat × Nat) := [(1,2),(3,3),(2,2),(4,2),(5,6),(5,2),(7,8),(0,0),(0,2)]
def accepts : List Nat := [0,1,3,4,5,6,7,8]
def dstep (q : Nat) (b : Bool) : Nat :=
  let p := table[q]?.getD (2,2)
  if b then p.2 else p.1
def drun (q : Nat) : List Bool → Nat
  | [] => q
  | b::w => drun (dstep q b) w
def good (w : List Bool) : Prop := drun 0 w ∈ accepts
abbrev Pair := Nat × Nat
abbrev PState := Nat × List Pair
def advance (ps : List Pair) (b : Bool) : List Pair :=
  ps.flatMap fun p => (tstep p.1 b).map fun e => (e.1,dstep p.2 e.2)
def runP (ps : List Pair) : List Bool → List Pair
  | [] => ps
  | b::w => runP (advance ps b) w
def pstep (p : PState) (b : Bool) : PState :=
  (dstep p.1 b, advance p.2 b)
def prun (p : PState) : List Bool → PState
  | [] => p
  | b::w => prun (pstep p b) w
def padding : List Bool := List.replicate 8 false
def cert : List PState := [
  (0,[(6,0)]),
  (1,[(1,1)]),
  (2,[]),
  (3,[(0,3)]),
  (3,[(9,3),(13,3)]),
  (4,[(0,4)]),
  (2,[(0,2)]),
  (4,[(8,4),(14,4)]),
  (5,[(0,5)]),
  (6,[(0,6)]),
  (5,[(11,6)]),
  (6,[(10,6),(15,6)]),
  (7,[(0,7)]),
  (8,[(0,8)]),
  (5,[(1,7)]),
  (7,[(12,7),(16,8)]),
  (8,[(8,7)]),
  (0,[(0,0)]),
  (5,[(0,0)]),
  (2,[(9,0),(13,0)]),
  (0,[(17,0)]),
  (0,[(11,0)]),
  (2,[(10,0)]),
  (1,[(0,1)]),
  (5,[(0,1)]),
  (2,[(8,1),(14,1)]),
  (2,[(13,1)]),
  (2,[(12,1)]),
  (2,[(8,1)]),
  (5,[(0,3)]),
  (2,[(0,3)]),
  (2,[(11,3)]),
  (2,[(10,3),(15,3)]),
  (2,[(14,3)]),
  (2,[(10,3)]),
  (5,[(0,4)]),
  (2,[(0,4)]),
  (2,[(1,4)]),
  (2,[(12,4),(16,2)]),
  (2,[(8,4)]),
  (2,[(15,2)]),
  (2,[(12,4)]),
  (2,[(0,6)]),
  (2,[(0,5)]),
  (2,[(9,5),(13,6)]),
  (2,[(17,2)]),
  (2,[(11,6)]),
  (2,[(10,6)]),
  (2,[(16,2)]),
  (2,[(0,7)]),
  (2,[(0,8)]),
  (2,[(8,5),(14,7)]),
  (2,[(13,2)]),
  (2,[(1,7)]),
  (2,[(12,7)]),
  (2,[(8,7)]),
  (2,[(0,0)]),
  (2,[(11,2)]),
  (2,[(10,2),(15,0)]),
  (2,[(14,2)]),
  (2,[(11,0)]),
  (2,[(0,1)]),
  (2,[(1,2)]),
  (2,[(12,2),(16,2)]),
  (2,[(8,2)]),
  (2,[(1,1)]),
  (2,[(9,2),(13,2)]),
  (2,[(10,2)]),
  (2,[(9,3),(13,3)]),
  (2,[(8,2),(14,2)]),
  (2,[(12,2)]),
  (2,[(8,4),(14,4)]),
  (2,[(10,2),(15,2)]),
  (2,[(10,6),(15,6)]),
  (2,[(12,7),(16,8)]),
  (2,[(17,0)])
]
def acceptPair (p : Pair) : Bool := p.1 == 0 && accepts.contains p.2
def checks (p : PState) : Bool :=
  cert.contains (pstep p false) && cert.contains (pstep p true) &&
  (!accepts.contains p.1 || (runP p.2 padding).any acceptPair)

theorem cert_checked : cert.all checks = true := by decide
theorem seed_good : good [] := by unfold good; decide
theorem start_mem : (0,[(6,0)]) ∈ cert := by decide
theorem checks_of_mem (p : PState) (h : p ∈ cert) : checks p = true :=
  List.all_eq_true.mp cert_checked p h
theorem pstep_mem (p : PState) (h : p ∈ cert) (b : Bool) : pstep p b ∈ cert := by
  have hc := checks_of_mem p h
  simp only [checks, Bool.and_eq_true, List.contains_iff_mem] at hc
  cases b
  · exact hc.1.1
  · exact hc.1.2
theorem prun_mem (p : PState) (w : List Bool) (h : p ∈ cert) : prun p w ∈ cert := by
  induction w generalizing p with
  | nil => exact h
  | cons b w ih => exact ih _ (pstep_mem p h b)
theorem prun_eq (a : Nat) (ps : List Pair) (w : List Bool) :
    prun (a,ps) w = (drun a w,runP ps w) := by
  induction w generalizing a ps with
  | nil => rfl
  | cons b w ih => exact ih _ _
theorem runP_append (ps : List Pair) (u v : List Bool) :
    runP ps (u++v) = runP (runP ps u) v := by
  induction u generalizing ps with
  | nil => rfl
  | cons b u ih => exact ih _

theorem advance_sound (ps : List Pair) (b : Bool) (t q : Nat)
    (h : (t,q) ∈ advance ps b) :
    ∃ t0 q0 c, (t0,q0) ∈ ps ∧ (t,c) ∈ tstep t0 b ∧ dstep q0 c = q := by
  unfold advance at h
  rcases List.mem_flatMap.mp h with ⟨⟨t0,q0⟩,hp,hm⟩
  rcases List.mem_map.mp hm with ⟨⟨t1,c⟩,he,heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl,hq⟩
  exact ⟨t0,q0,c,hp,he,hq⟩

theorem runP_sound (ps : List Pair) (w : List Bool) (t q : Nat)
    (h : (t,q) ∈ runP ps w) :
    ∃ t0 q0 z, (t0,q0) ∈ ps ∧ Path t0 t w z ∧ drun q0 z = q := by
  induction w generalizing ps with
  | nil =>
    exact ⟨t,q,[],h,.nil t,rfl⟩
  | cons b w ih =>
    obtain ⟨u,r,z,hm,hp,hd⟩ := ih (advance ps b) h
    obtain ⟨t0,q0,c,hs,he,hq⟩ := advance_sound ps b u r hm
    refine ⟨t0,q0,c::z,hs,.cons he hp,?_⟩
    simp only [drun,hq,hd]

theorem good_progress (w : List Bool) (h : good w) :
    ∃ z, good z ∧ Path 6 0 (w++padding) z := by
  have hp := prun_mem (0,[(6,0)]) w start_mem
  rw [prun_eq] at hp
  have hc := checks_of_mem _ hp
  simp only [checks,Bool.and_eq_true] at hc
  have ha : accepts.contains (drun 0 w) = true := List.contains_iff_mem.mpr h
  rw [ha] at hc
  simp at hc
  obtain ⟨⟨t,q⟩,hm,he⟩ := List.any_eq_true.mp hc.2
  simp only [acceptPair,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at he
  rcases he with ⟨rfl,hq⟩
  rw [← runP_append] at hm
  obtain ⟨t0,q0,z,hs,hp',hd⟩ := runP_sound _ _ 0 q hm
  simp only [List.mem_singleton,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl⟩
  exact ⟨z,by unfold good; rw [hd]; exact hq,hp'⟩

#print axioms good_progress
end BB6.Agent13.Box33D18V22M2Language
