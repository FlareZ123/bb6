import F126ShallowF1

namespace BB6.Agent26F126RelaxedCounterexample

/-- Head parity followed by exact (zero-gap, one-run) pairs.
    The model uses a dummy head 20/21 and allows either reset gap.
    This is deliberately NOT the source machine's deterministic orbit. -/
abbrev Word := Bool × List (Nat × Nat)

def bump : List Nat → List Nat
  | [] => []
  | n::ns => (n+1)::ns

def right : Bool → List Nat → Nat → List (Nat × Nat) → Nat × List (Nat × Nat)
  | _, [], y, tail => (y,tail)
  | false, n::ns, y, tail => right true ns (y+n) tail
  | true, n::ns, y, tail =>
      if n=2 then right false ns (y+4) tail
      else right false ns 3 ((n-2,y+1)::tail)

def left (mode : Bool) (buf : List Nat) : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => some (right mode (if mode then buf else bump buf) (if mode then 5 else 6) [])
  | (g,x)::rest =>
      if g=0 ∨ x=0 then none
      else if 4≤g then
        let b := if mode then 5 else 6
        let ns := if mode then buf else bump buf
        if g=4 then some (right mode ns (b+x) rest)
        else some (right mode ns b ((g-4,x)::rest))
      else if mode && (g==1) then
        if x<2 then none else some (right false buf 3 ((1,x-1)::rest))
      else
        let need := if g=1 then 3 else if g=2 then 4 else 2
        let base := if mode then (if g=2 then 5 else 4)
                    else (if g=1 then 4 else if g=2 then 3 else 2)
        if x<need then none else
          let odd := (x-need)%2
          let n := base+(x-need)-odd
          let ns := if !mode && (g!=1) then n::2::buf else n::buf
          left (odd==0) ns rest

def next (choice : Bool) (w : Word) : Option Word := do
  let (y,tail) ← left w.1 [if w.1 then 21 else 19] w.2
  if y=3 then
    match tail with
    | (_,x)::rest => some (false,((if choice then 3 else 1),x)::rest)
    | [] => none
  else if choice then none
  else some (y%2==1,tail)

def root : Word := (false,[(1,14)])

def replay : List Bool → Word → Option Word
  | [], w => some w
  | c::cs, w => (next c w).bind (replay cs)

inductive Reach : Word → Prop where
  | root : Reach root
  | step {w v : Word} {c : Bool} (h : Reach w) (hs : next c w = some v) : Reach v

theorem replay_reach {w v : Word} (h : Reach w) {cs : List Bool}
    (hr : replay cs w = some v) : Reach v := by
  induction cs generalizing w with
  | nil =>
    simp [replay] at hr
    subst v
    exact h
  | cons c cs ih =>
    cases he : next c w with
    | none => simp [replay,he] at hr
    | some a =>
      apply ih (.step h he)
      simpa [replay,he] using hr

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Explicit intermediate words keep the kernel computations small. -/
def checkpoint0 : Word := root

def checkpoint1 : Word := (false, [(1,86),(26,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach1 : Reach checkpoint1 := by
  apply replay_reach Reach.root (cs := [true,true,false,true,true,true,false,false,false,true,true,false,true,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint2 : Word := (false, [(1,62),(150,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach2 : Reach checkpoint2 := by
  apply replay_reach reach1 (cs := [false,false,false,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint3 : Word := (false, [(1,76),(42,11),(5,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach3 : Reach checkpoint3 := by
  apply replay_reach reach2 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint4 : Word := (false, [(1,36),(22,6),(2,6),(306,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach4 : Reach checkpoint4 := by
  apply replay_reach reach3 (cs := [false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false])
  first | rfl | decide

def checkpoint5 : Word := (false, [(1,236),(28,19),(1,6),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach5 : Reach checkpoint5 := by
  apply replay_reach reach4 (cs := [false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint6 : Word := (false, [(1,468),(46,6),(4,19),(1,6),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach6 : Reach checkpoint6 := by
  apply replay_reach reach5 (cs := [false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint7 : Word := (false, [(1,428),(338,6),(2,6),(4,19),(1,6),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach7 : Reach checkpoint7 := by
  apply replay_reach reach6 (cs := [false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint8 : Word := (false, [(1,940),(82,6),(2,6),(4,19),(1,6),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach8 : Reach checkpoint8 := by
  apply replay_reach reach7 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint9 : Word := (false, [(1,350),(926,11),(5,25),(1,6),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach9 : Reach checkpoint9 := by
  apply replay_reach reach8 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint10 : Word := (false, [(1,862),(670,11),(5,25),(1,6),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach10 : Reach checkpoint10 := by
  apply replay_reach reach9 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint11 : Word := (false, [(1,1374),(414,11),(5,25),(1,6),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach11 : Reach checkpoint11 := by
  apply replay_reach reach10 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint12 : Word := (false, [(1,1886),(158,11),(5,25),(1,6),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach12 : Reach checkpoint12 := by
  apply replay_reach reach11 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint13 : Word := (false, [(1,118),(10,6),(2184,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach13 : Reach checkpoint13 := by
  apply replay_reach reach12 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint14 : Word := (false, [(1,70),(26,6),(2104,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach14 : Reach checkpoint14 := by
  apply replay_reach reach13 (cs := [false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint15 : Word := (false, [(1,54),(18,6),(2032,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach15 : Reach checkpoint15 := by
  apply replay_reach reach14 (cs := [false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint16 : Word := (false, [(1,22),(18,12),(1964,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach16 : Reach checkpoint16 := by
  apply replay_reach reach15 (cs := [false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,true,false,false,true,false,false,false])
  first | rfl | decide

def checkpoint17 : Word := (false, [(1,372),(1772,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach17 : Reach checkpoint17 := by
  apply replay_reach reach16 (cs := [false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint18 : Word := (false, [(1,884),(1516,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach18 : Reach checkpoint18 := by
  apply replay_reach reach17 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint19 : Word := (false, [(1,1396),(1260,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach19 : Reach checkpoint19 := by
  apply replay_reach reach18 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint20 : Word := (false, [(1,1908),(1004,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach20 : Reach checkpoint20 := by
  apply replay_reach reach19 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint21 : Word := (false, [(1,2420),(748,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach21 : Reach checkpoint21 := by
  apply replay_reach reach20 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint22 : Word := (false, [(1,334),(2430,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach22 : Reach checkpoint22 := by
  apply replay_reach reach21 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint23 : Word := (false, [(1,846),(2174,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach23 : Reach checkpoint23 := by
  apply replay_reach reach22 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint24 : Word := (false, [(1,1358),(1918,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach24 : Reach checkpoint24 := by
  apply replay_reach reach23 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint25 : Word := (false, [(1,1870),(1662,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach25 : Reach checkpoint25 := by
  apply replay_reach reach24 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint26 : Word := (false, [(1,2382),(1406,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach26 : Reach checkpoint26 := by
  apply replay_reach reach25 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint27 : Word := (false, [(1,2894),(1150,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach27 : Reach checkpoint27 := by
  apply replay_reach reach26 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint28 : Word := (false, [(1,3406),(894,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach28 : Reach checkpoint28 := by
  apply replay_reach reach27 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint29 : Word := (false, [(1,3918),(638,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach29 : Reach checkpoint29 := by
  apply replay_reach reach28 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint30 : Word := (false, [(1,4430),(382,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach30 : Reach checkpoint30 := by
  apply replay_reach reach29 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint31 : Word := (false, [(1,4942),(126,6),(656,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach31 : Reach checkpoint31 := by
  apply replay_reach reach30 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint32 : Word := (false, [(1,110),(6,6),(616,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach32 : Reach checkpoint32 := by
  apply replay_reach reach31 (cs := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint33 : Word := (false, [(1,86),(10,6),(540,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach33 : Reach checkpoint33 := by
  apply replay_reach reach32 (cs := [true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint34 : Word := (false, [(3,102),(2,6),(468,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach34 : Reach checkpoint34 := by
  apply replay_reach reach33 (cs := [false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true])
  first | rfl | decide

def checkpoint35 : Word := (false, [(1,6),(392,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach35 : Reach checkpoint35 := by
  apply replay_reach reach34 (cs := [false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false])
  first | rfl | decide

def checkpoint36 : Word := (false, [(1,102),(10,6),(316,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach36 : Reach checkpoint36 := by
  apply replay_reach reach35 (cs := [true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint37 : Word := (false, [(3,102),(2,6),(244,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach37 : Reach checkpoint37 := by
  apply replay_reach reach36 (cs := [false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true])
  first | rfl | decide

def checkpoint38 : Word := (false, [(1,86),(18,6),(164,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach38 : Reach checkpoint38 := by
  apply replay_reach reach37 (cs := [false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint39 : Word := (false, [(1,54),(34,6),(84,30),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach39 : Reach checkpoint39 := by
  apply replay_reach reach38 (cs := [false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false])
  first | rfl | decide

def checkpoint40 : Word := (false, [(1,14),(62,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reach40 : Reach checkpoint40 := by
  apply replay_reach reach39 (cs := [false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false])
  first | rfl | decide

def step2561 : Word := (false, [(1,22),(58,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2561 : Reach step2561 := by
  apply Reach.step reach40 (c := false)
  first | rfl | decide | simp [next, left, right, bump, checkpoint40, step2561]

def step2562 : Word := (false, [(1,30),(54,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2562 : Reach step2562 := by
  apply Reach.step reachStep2561 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2561, step2562]

def step2563 : Word := (false, [(1,38),(50,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2563 : Reach step2563 := by
  apply Reach.step reachStep2562 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2562, step2563]

def step2564 : Word := (false, [(1,46),(46,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2564 : Reach step2564 := by
  apply Reach.step reachStep2563 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2563, step2564]

def step2565 : Word := (false, [(1,54),(42,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2565 : Reach step2565 := by
  apply Reach.step reachStep2564 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2564, step2565]

def step2566 : Word := (false, [(1,62),(38,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2566 : Reach step2566 := by
  apply Reach.step reachStep2565 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2565, step2566]

def step2567 : Word := (false, [(1,70),(34,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2567 : Reach step2567 := by
  apply Reach.step reachStep2566 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2566, step2567]

def step2568 : Word := (false, [(1,78),(30,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2568 : Reach step2568 := by
  apply Reach.step reachStep2567 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2567, step2568]

def step2569 : Word := (false, [(1,86),(26,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2569 : Reach step2569 := by
  apply Reach.step reachStep2568 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2568, step2569]

def step2570 : Word := (false, [(1,94),(22,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2570 : Reach step2570 := by
  apply Reach.step reachStep2569 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2569, step2570]

def step2571 : Word := (false, [(1,102),(18,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2571 : Reach step2571 := by
  apply Reach.step reachStep2570 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2570, step2571]

def step2572 : Word := (false, [(1,110),(14,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2572 : Reach step2572 := by
  apply Reach.step reachStep2571 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2571, step2572]

def step2573 : Word := (false, [(1,118),(10,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2573 : Reach step2573 := by
  apply Reach.step reachStep2572 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2572, step2573]

def step2574 : Word := (false, [(1,126),(6,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2574 : Reach step2574 := by
  apply Reach.step reachStep2573 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2573, step2574]

def step2575 : Word := (false, [(1,134),(2,36),(1,5),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2575 : Reach step2575 := by
  apply Reach.step reachStep2574 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2574, step2575]

def step2576 : Word := (false, [(1,177),(1,4),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2576 : Reach step2576 := by
  apply Reach.step reachStep2575 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2575, step2576]

def step2577 : Word := (false, [(3,182),(1,3),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2577 : Reach step2577 := by
  apply Reach.step reachStep2576 (c := true)
  first | rfl | decide | simp [next, left, right, bump, step2576, step2577]

def step2578 : Word := (false, [(1,2),(302,6),(2,19),(1,6),(336,6),(2,19),(1,6),(16,6),(2,6),(116,6),(2,6),(2,6),(2,6),(52,6),(2,6),(2,6),(12,6),(16,6),(2,6),(32,6),(2,6),(12,6)])
private theorem reachStep2578 : Reach step2578 := by
  apply Reach.step reachStep2577 (c := false)
  first | rfl | decide | simp [next, left, right, bump, step2577, step2578]

/-- A reachable word in the independent-choice relaxation admits neither
    choice of the next normalized section. It begins with even head, gap
    one, run two: the A1 crossing requires at least three. -/
theorem relaxed_not_total : ∃ w : Word, Reach w ∧ next false w = none ∧ next true w = none := by
  exact ⟨step2578,reachStep2578,by decide,by decide⟩

#print axioms relaxed_not_total
end BB6.Agent26F126RelaxedCounterexample
