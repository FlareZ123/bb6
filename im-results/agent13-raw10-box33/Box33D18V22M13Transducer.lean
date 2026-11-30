import Std

namespace BB6.Agent13.Box33D18V22M13Transducer
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- 00 -> 01 (stop); 110 -> 011 (stop);
-- 01 -> 11 (carry); 111 -> 010 (nested carry).
def trans : Nat → Bool → Nat × List Bool
  | 0, false => (1,[])
  | 0, true => (2,[])
  | 1, false => (4,[false,true])
  | 1, true => (0,[true,true])
  | 2, false => (5,[])
  | 2, true => (3,[])
  | 3, false => (4,[false,true,true])
  | 3, true => (0,[false,true,false])
  | 4, b => (4,[b])
  | _, _ => (5,[])

def runT (q : Nat) : List Bool → Nat × List Bool
  | [] => (q,[])
  | b::w => let z := trans q b; let r := runT z.1 w; (r.1,z.2 ++ r.2)

theorem runT_append (q : Nat) (u v : List Bool) :
    runT q (u++v) = ((runT (runT q u).1 v).1, (runT q u).2 ++ (runT (runT q u).1 v).2) := by
  induction u generalizing q with
  | nil => simp [runT]
  | cons b u ih => simp [runT, ih, List.append_assoc]

@[simp] theorem copy_run (w : List Bool) : runT 4 w = (4,w) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [runT,trans,ih]
@[simp] theorem fail_run (w : List Bool) : runT 5 w = (5,[]) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [runT,trans,ih]

inductive PhiRel : List Bool → List Bool → Prop
  | stop00 (s) : PhiRel (false::false::s) (false::true::s)
  | stop110 (s) : PhiRel (true::true::false::s) (false::true::true::s)
  | carry01 {s v} : PhiRel s v → PhiRel (false::true::s) (true::true::v)
  | carry111 {s v} : PhiRel s v → PhiRel (true::true::true::s) (false::true::false::v)

theorem phi_sound (w v : List Bool) (h : runT 0 w = (4,v)) : PhiRel w v := by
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
          subst v; exact .stop00 w
        · cases hr : runT 0 w with
          | mk q u =>
            simp [runT,trans,hr] at h
            rcases h with ⟨rfl,rfl⟩
            exact .carry01 (ih w.length (by simp at hn; omega) w u hr rfl)
        · simp [runT,trans] at h
        · cases w with
          | nil => simp [runT,trans] at h
          | cons c w =>
            cases c
            · simp [runT,trans] at h
              subst v; exact .stop110 w
            · cases hr : runT 0 w with
              | mk q u =>
                simp [runT,trans,hr] at h
                rcases h with ⟨rfl,rfl⟩
                exact .carry111 (ih w.length (by simp at hn; omega) w u hr rfl)

def table : List (Nat × Nat) := [(1,2),(3,3),(4,5),(6,7),(4,4),(7,8),(9,4),(4,9),(8,4),(0,0),(10,10)]
def accepts : List Nat := [0,1,3,6,8,9]
def cert : List (Nat × Nat × Nat) := [(0,0,0),(1,1,0),(2,2,0),(3,4,3),(3,0,5),(4,5,0),(5,3,0),(6,4,6),(7,4,7),(6,1,5),(7,2,5),(8,0,6),(9,4,9),(4,4,4),(4,0,4),(4,5,5),(9,3,5),(8,1,6),(4,2,6),(0,4,0),(4,1,4),(4,2,4),(8,4,0),(4,5,6),(4,3,6),(1,4,1),(2,4,2),(4,5,4),(4,3,4),(8,4,1),(4,4,2),(4,0,1),(5,4,5),(8,4,3),(4,4,3),(4,4,5),(4,1,1),(4,2,1),(8,4,8),(8,4,6),(4,4,7),(4,4,6),(4,4,8),(4,0,7),(4,5,1),(4,3,1),(8,4,9),(4,4,9),(4,1,7),(4,2,7),(4,4,0),(4,0,0),(4,5,7),(4,3,7),(4,4,1),(4,1,0),(4,2,0),(4,0,5),(4,3,0),(4,1,5),(4,2,5),(4,0,6),(4,3,5),(4,1,6)]

def dstep (q : Nat) (b : Bool) : Nat :=
  let p := table[q]?.getD (10,10)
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

def padding : List Bool := List.replicate 3 false

def checks (p : PState) : Bool :=
  cert.contains (advance p false) && cert.contains (advance p true) &&
  (!accepts.contains p.1 || ((runT p.2.1 padding).1 == 4 &&
      accepts.contains (drun p.2.2 (runT p.2.1 padding).2)))

theorem cert_checked : cert.all checks = true := by decide

theorem seed_good : good [] := by unfold good; decide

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
    ∃ v, good v ∧ PhiRel (w ++ padding) v := by
  have hp := prun_mem (0,0,0) w start_mem
  rw [prun_eq] at hp
  have hc := checks_of_mem _ hp
  simp only [checks,Bool.and_eq_true] at hc
  have ha : accepts.contains (drun 0 w) = true := List.contains_iff_mem.mpr h
  rw [ha] at hc
  simp at hc
  have he := hc.2
  let v := (runT 0 (w++padding)).2
  refine ⟨v, ?_, phi_sound _ _ ?_⟩
  · unfold good v
    rw [runT_append, drun_append]
    exact he.2
  · unfold v
    apply Prod.ext
    · rw [runT_append]; exact he.1
    · rfl

#print axioms good_progress
end BB6.Agent13.Box33D18V22M13Transducer
