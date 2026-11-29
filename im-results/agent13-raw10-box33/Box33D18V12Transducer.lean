import Std

namespace BB6.Agent13.Box33D18V12Transducer
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def trans : Nat → Bool → Nat × List Bool
  | 0, false => (1,[false,false,true])
  | 0, true => (5,[false,false,false])
  | 1, false => (2,[])
  | 1, true => (3,[])
  | 2, false => (6,[false,true])
  | 2, true => (4,[])
  | 3, false => (1,[false,false])
  | 3, true => (6,[false,false])
  | 4, false => (5,[false,false,false])
  | 4, true => (7,[])
  | 5, false => (1,[true])
  | 5, true => (5,[false])
  | 6, b => (6,[b])
  | _, _ => (7,[])

def runT (q : Nat) : List Bool → Nat × List Bool
  | [] => (q,[])
  | b::w => let z := trans q b; let r := runT z.1 w; (r.1,z.2 ++ r.2)

theorem runT_append (q : Nat) (u v : List Bool) :
    runT q (u++v) = ((runT (runT q u).1 v).1, (runT q u).2 ++ (runT (runT q u).1 v).2) := by
  induction u generalizing q with
  | nil => simp [runT]
  | cons b u ih => simp [runT, ih, List.append_assoc]

@[simp] theorem copy_run (w : List Bool) : runT 6 w = (6,w) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [runT,trans,ih]
@[simp] theorem fail_run (w : List Bool) : runT 7 w = (7,[]) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [runT,trans,ih]

inductive PhiRel : List Bool → List Bool → Prop
  | stop0 (s) : PhiRel (false::false::s) (false::true::s)
  | stop1 (s) : PhiRel (true::true::s) (false::false::s)
  | skip {s v} : PhiRel s v → PhiRel (true::false::s) (false::false::v)
  | branch {s v} : PhiRel s v → PhiRel (false::true::false::false::s) (false::false::false::true::v)
  | delay {s v} : PhiRel (false::true::false::s) v → PhiRel (false::true::false::true::s) (false::v)

theorem phi_sound (w v : List Bool) (h : runT 1 w = (6,v)) : PhiRel w v := by
  induction hn : w.length using Nat.strongRecOn generalizing w v with
  | ind n ih =>
    cases w with
    | nil => simp [runT] at h
    | cons a w =>
      cases w with
      | nil => cases a <;> simp [runT,trans] at h
      | cons b w =>
        cases a <;> cases b
        · simp [runT,trans] at h
          subst v; exact .stop0 w
        · cases w with
          | nil => simp [runT,trans] at h
          | cons c w =>
            cases c
            · cases w with
              | nil => simp [runT,trans] at h
              | cons d s =>
                cases d
                · simp only [runT,trans,List.nil_append,List.cons_append] at h
                  cases hr : runT 1 s with
                  | mk q u =>
                    rw [hr] at h
                    simp at h
                    rcases h with ⟨rfl,rfl⟩
                    exact .branch (ih s.length (by simp at hn; omega) s u hr rfl)
                · have ht : runT 1 (false::true::false::s) =
                      ((runT 5 s).1,[false,false,false] ++ (runT 5 s).2) := rfl
                  cases hr : runT 5 s with
                  | mk q u =>
                    simp only [runT,trans,List.nil_append,List.cons_append,hr] at h
                    simp at h
                    rcases h with ⟨rfl,rfl⟩
                    rw [hr] at ht
                    exact .delay (ih (s.length+3) (by simp at hn; omega) _ _ ht (by simp))
            · simp [runT,trans] at h
        · simp only [runT,trans,List.nil_append,List.cons_append] at h
          cases hr : runT 1 w with
          | mk q u =>
            rw [hr] at h
            simp at h
            rcases h with ⟨rfl,rfl⟩
            exact .skip (ih w.length (by simp at hn; omega) w u hr rfl)
        · simp [runT,trans] at h
          subst v; exact .stop1 w

inductive GRel : List Bool → List Bool → Prop
  | zero {s v} : PhiRel s v → GRel (false::s) (false::false::true::v)
  | one {s v} : PhiRel (false::true::false::s) v → GRel (true::s) v

theorem g_sound (w v : List Bool) (h : runT 0 w = (6,v)) : GRel w v := by
  cases w with
  | nil => simp [runT] at h
  | cons b w =>
    cases b
    · cases hr : runT 1 w with
      | mk q u =>
        simp [runT,trans,hr] at h
        rcases h with ⟨rfl,rfl⟩
        exact .zero (phi_sound w u hr)
    · exact .one (phi_sound _ _ h)

def table : List (Nat × Nat) := [(1, 2), (3, 4), (5, 6), (2, 7), (8, 37), (37, 9), (10, 37), (0, 37), (37, 11), (12, 37), (13, 37), (11, 37), (11, 14), (14, 37), (15, 11), (16, 37), (17, 17), (18, 37), (19, 20), (11, 21), (22, 37), (23, 37), (24, 11), (4, 25), (25, 37), (26, 8), (27, 11), (28, 28), (29, 37), (31, 30), (32, 37), (37, 33), (34, 37), (35, 37), (36, 37), (37, 36), (15, 37), (37, 37)]
def accepts : List Nat := [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 30, 32, 34, 36]
def cert : List (Nat × Nat × Nat) := [
  (0, 0, 0),(0, 5, 3),(1, 1, 7),(2, 5, 2),(2, 6, 2),(3, 2, 7),(4, 2, 24),(4, 3, 7),
  (4, 6, 4),(5, 1, 6),(5, 6, 5),(6, 5, 5),(6, 6, 6),(7, 4, 7),(8, 1, 1),(8, 6, 8),
  (8, 6, 26),(9, 3, 6),(9, 6, 9),(10, 1, 9),(10, 6, 10),(11, 1, 2),(11, 1, 4),(11, 1, 28),
  (11, 2, 2),(11, 2, 4),(11, 2, 13),(11, 2, 20),(11, 2, 28),(11, 3, 1),(11, 3, 21),(11, 3, 26),
  (11, 6, 9),(11, 6, 11),(11, 6, 12),(11, 6, 15),(11, 6, 16),(11, 6, 17),(11, 6, 18),(11, 6, 19),
  (11, 6, 30),(11, 6, 32),(11, 6, 34),(11, 6, 36),(12, 1, 13),(12, 6, 12),(13, 2, 9),(13, 6, 13),
  (14, 3, 13),(14, 6, 14),(15, 1, 15),(15, 6, 15),(16, 2, 15),(16, 6, 16),(17, 4, 15),(17, 6, 17),
  (18, 5, 18),(18, 6, 18),(19, 1, 20),(19, 6, 19),(20, 5, 19),(20, 6, 20),(21, 3, 20),(21, 6, 21),
  (22, 1, 21),(22, 6, 22),(23, 1, 24),(23, 6, 23),(24, 2, 21),(24, 6, 24),(25, 3, 24),(25, 6, 25),
  (26, 1, 26),(26, 6, 26),(27, 2, 26),(27, 6, 27),(28, 4, 26),(28, 6, 28),(29, 5, 29),(29, 6, 29),
  (30, 5, 31),(30, 6, 30),(31, 1, 30),(31, 6, 31),(32, 1, 33),(32, 6, 32),(33, 3, 30),(33, 6, 33),
  (34, 2, 33),(34, 6, 34),(35, 1, 34),(35, 6, 35),(36, 3, 34),(36, 6, 36),(37, 1, 4),(37, 1, 8),
  (37, 1, 9),(37, 1, 11),(37, 1, 15),(37, 1, 17),(37, 1, 19),(37, 1, 20),(37, 1, 21),(37, 1, 24),
  (37, 1, 26),(37, 1, 28),(37, 1, 30),(37, 1, 31),(37, 1, 33),(37, 1, 34),(37, 1, 37),(37, 2, 1),
  (37, 2, 4),(37, 2, 6),(37, 2, 8),(37, 2, 9),(37, 2, 11),(37, 2, 15),(37, 2, 17),(37, 2, 19),
  (37, 2, 20),(37, 2, 21),(37, 2, 24),(37, 2, 26),(37, 2, 28),(37, 2, 30),(37, 2, 31),(37, 2, 33),
  (37, 2, 34),(37, 2, 37),(37, 3, 2),(37, 3, 4),(37, 3, 8),(37, 3, 9),(37, 3, 11),(37, 3, 15),
  (37, 3, 17),(37, 3, 19),(37, 3, 20),(37, 3, 21),(37, 3, 24),(37, 3, 26),(37, 3, 28),(37, 3, 30),
  (37, 3, 31),(37, 3, 33),(37, 3, 34),(37, 3, 37),(37, 4, 1),(37, 4, 2),(37, 4, 4),(37, 4, 6),
  (37, 4, 8),(37, 4, 9),(37, 4, 11),(37, 4, 13),(37, 4, 15),(37, 4, 17),(37, 4, 19),(37, 4, 20),
  (37, 4, 21),(37, 4, 24),(37, 4, 26),(37, 4, 28),(37, 4, 30),(37, 4, 31),(37, 4, 33),(37, 4, 34),
  (37, 4, 37),(37, 5, 5),(37, 5, 8),(37, 5, 11),(37, 5, 14),(37, 5, 15),(37, 5, 16),(37, 5, 17),
  (37, 5, 18),(37, 5, 19),(37, 5, 25),(37, 5, 26),(37, 5, 27),(37, 5, 28),(37, 5, 29),(37, 5, 31),
  (37, 5, 36),(37, 5, 37),(37, 6, 0),(37, 6, 1),(37, 6, 2),(37, 6, 3),(37, 6, 4),(37, 6, 5),
  (37, 6, 6),(37, 6, 7),(37, 6, 8),(37, 6, 9),(37, 6, 10),(37, 6, 11),(37, 6, 12),(37, 6, 13),
  (37, 6, 14),(37, 6, 15),(37, 6, 16),(37, 6, 17),(37, 6, 18),(37, 6, 19),(37, 6, 20),(37, 6, 21),
  (37, 6, 22),(37, 6, 23),(37, 6, 24),(37, 6, 25),(37, 6, 26),(37, 6, 27),(37, 6, 28),(37, 6, 29),
  (37, 6, 30),(37, 6, 31),(37, 6, 32),(37, 6, 33),(37, 6, 34),(37, 6, 35),(37, 6, 36),(37, 6, 37),
  (37, 7, 1),(37, 7, 2),(37, 7, 4),(37, 7, 6),(37, 7, 7),(37, 7, 8),(37, 7, 9),(37, 7, 11),
  (37, 7, 13),(37, 7, 15),(37, 7, 17),(37, 7, 19),(37, 7, 20),(37, 7, 21),(37, 7, 24),(37, 7, 26),
  (37, 7, 28),(37, 7, 30),(37, 7, 31),(37, 7, 33),(37, 7, 34),(37, 7, 37)
]

def dstep (q : Nat) (b : Bool) : Nat :=
  let p := table[q]?.getD (37,37)
  if b then p.2 else p.1

def drun (q : Nat) : List Bool → Nat
  | [] => q
  | b::w => drun (dstep q b) w

theorem drun_append (q : Nat) (u v : List Bool) :
    drun q (u++v) = drun (drun q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => exact ih (dstep q b)

def good (w : List Bool) : Prop := drun 0 w ∈ accepts
abbrev PState := Nat × Nat × Nat

def advance (p : PState) (x : Bool) : PState :=
  (dstep p.1 x, (trans p.2.1 x).1, drun p.2.2 (trans p.2.1 x).2)

def prun (p : PState) : List Bool → PState
  | [] => p
  | b::w => prun (advance p b) w

def padding : List Bool := List.replicate 8 false

def checks (p : PState) : Bool :=
  cert.contains (advance p false) && cert.contains (advance p true) &&
  (!accepts.contains p.1 || ((runT p.2.1 padding).1 == 6 &&
      accepts.contains (drun p.2.2 (runT p.2.1 padding).2)))

theorem cert_checked : cert.all checks = true := by decide

theorem seed_good : good [false,true,false,true] := by unfold good; decide

theorem start_mem : (0,0,0) ∈ cert := by decide

theorem checks_of_mem (p : PState) (h : p ∈ cert) : checks p = true :=
  List.all_eq_true.mp cert_checked p h

theorem advance_mem (p : PState) (h : p ∈ cert) (b : Bool) : advance p b ∈ cert := by
  have hc := checks_of_mem p h
  simp only [checks, Bool.and_eq_true, List.contains_iff_mem] at hc
  cases b
  · exact hc.1.1
  · exact hc.1.2

theorem prun_mem (p : PState) (w : List Bool) (h : p ∈ cert) : prun p w ∈ cert := by
  induction w generalizing p with
  | nil => exact h
  | cons b w ih => exact ih _ (advance_mem p h b)

theorem prun_eq (a t b : Nat) (w : List Bool) :
    prun (a,t,b) w = (drun a w,(runT t w).1,drun b (runT t w).2) := by
  induction w generalizing a t b with
  | nil => rfl
  | cons x w ih =>
    simp only [prun,advance,ih,drun,runT,drun_append]

theorem good_progress (w : List Bool) (h : good w) :
    ∃ v, good v ∧ GRel (w ++ padding) v := by
  have hp := prun_mem (0,0,0) w start_mem
  rw [prun_eq] at hp
  have hc := checks_of_mem _ hp
  simp only [checks,Bool.and_eq_true] at hc
  have ha : accepts.contains (drun 0 w) = true := List.contains_iff_mem.mpr h
  rw [ha] at hc
  simp at hc
  have he := hc.2
  let v := (runT 0 (w++padding)).2
  refine ⟨v, ?_, g_sound _ _ ?_⟩
  · unfold good v
    rw [runT_append, drun_append]
    exact he.2
  · unfold v
    apply Prod.ext
    · rw [runT_append]; exact he.1
    · rfl

#print axioms good_progress
end BB6.Agent13.Box33D18V12Transducer
