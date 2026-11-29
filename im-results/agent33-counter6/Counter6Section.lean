import Counter6Core

namespace Counter6
open V Q

-- The common section eliminates every D-left drain, so its right count is 0.
inductive Tail where
  | s7 | s74 | s75 (c : Nat) | s76 (c : Nat) | s77 (c d : Nat)
  | s158 (c : Nat) | s160 (c : Nat) | s162 (c d : Nat)
  | s230 (c : Nat) | s231 (c d : Nat) | s294 (c : Nat) | s296 (c d : Nat)
  deriving DecidableEq, Repr
open Tail

def tailTape : Tail → Side
  | s7 => push true blank
  | s74 => pre [false,true,false,true] blank
  | s75 c => pre [false,false,false] (rep false (2*c) (pre [true,false,true] blank))
  | s76 c => pre [false,true,true,true] (rep true (2*c) (pre [false,true] blank))
  | s77 c d => pre [false,false,false] (rep false (2*c) (pre [true,true,true] (rep true (2*d) (pre [false,true] blank))))
  | s158 c => pre [false,true,true] (rep true (2*c) (pre [false,true] blank))
  | s160 c => pre [false,true,false,false] (rep false (2*c) (pre [true,false,true] blank))
  | s162 c d => pre [false,true,false,false] (rep false (2*c) (pre [true,true,true] (rep true (2*d) (pre [false,true] blank))))
  | s230 c => pre [false,false] (rep false (2*c) (push true blank))
  | s231 c d => pre [false,false,false] (rep false (2*c) (pre [true,true] (rep true (2*d) (pre [false,true] blank))))
  | s294 c => pre [false,true,false,false,false] (rep false (2*c) (push true blank))
  | s296 c d => pre [false,true,false,false] (rep false (2*c) (pre [true,true] (rep true (2*d) (pre [false,true] blank))))

structure Hub where
  a : Nat
  t : Tail
  deriving DecidableEq, Repr

def encode (h : Hub) : Cfg := Dbase h.a 0 (tailTape h.t)

def next (h : Hub) : Option Hub :=
  let b := h.a
  match h.t with
  | s7 => some ⟨0,s77 0 (b+1)⟩
  | s74 => some ⟨b+2,s7⟩
  | s75 0 => some ⟨b+1,s158 0⟩
  | s75 (c+1) => some ⟨b+1,s160 c⟩
  | s76 0 => some ⟨0,s75 (b+2)⟩
  | s76 (c+1) => some ⟨0,s77 (b+2) c⟩
  | s77 0 d => some ⟨b+1,s158 (d+1)⟩
  | s77 (c+1) d => some ⟨b+1,s162 c d⟩
  | s158 0 => some ⟨0,s230 (b+3)⟩
  | s158 (c+1) => some ⟨0,s231 (b+2) c⟩
  | s160 0 => some ⟨b+2,s74⟩
  | s160 (c+1) => some ⟨b+2,s75 c⟩
  | s162 0 d => some ⟨b+2,s76 d⟩
  | s162 (c+1) d => some ⟨b+2,s77 c d⟩
  | s230 0 => none
  | s230 1 => some ⟨b+1,s74⟩
  | s230 (c+2) => some ⟨b+1,s294 c⟩
  | s231 0 d => some ⟨b+1,s76 d⟩
  | s231 (c+1) d => some ⟨b+1,s296 c d⟩
  | s294 c => some ⟨b+2,s230 c⟩
  | s296 0 d => some ⟨b+2,s158 d⟩
  | s296 (c+1) d => some ⟨b+2,s231 c d⟩

def boundaryCost (v : V) (b : Nat) : Tail → Nat
  | s7 => clock7 v b
  | s74 | s160 _ | s162 _ _ | s294 _ | s296 _ _ => clock010 v b
  | s75 _ | s77 _ _ | s231 _ _ => clock000 v b
  | s76 _ | s158 _ => clock011 v b
  | s230 0 => clockHalt v b
  | s230 (_+1) => clock000 v b

def cost (v : V) (h : Hub) : Nat := h.a*dCost v + boundaryCost v h.a h.t

-- The boundary proof is independent of the initial D-left drain.
theorem boundary_some (v : V) (b : Nat) (t : Tail) (h' : Hub)
    (hn : next ⟨b,t⟩ = some h') :
    run v (boundaryCost v b t) (Dbase 0 b (tailTape t)) = some (encode h') := by
  cases t with
  | s7 =>
    cases Option.some.inj hn
    have h := hub7 v b
    unfold encode tailTape
    change run v (clock7 v b) (Dbase 0 b (push true blank)) =
      some (Dbase 0 0 (pre [false,false,false] (rep true 3 (rep true (2*(b+1)) (pre [false,true] blank)))))
    rw [← rep_add,show 3+2*(b+1)=2*b+5 by omega]
    exact h
  | s74 =>
    cases Option.some.inj hn
    exact hub010 v b (push true blank)
  | s75 c =>
    cases c with
    | zero => cases Option.some.inj hn; exact hub000 v b (pre [true,false,true] blank)
    | succ c => cases Option.some.inj hn; exact hub000 v b (pre [false,false] (rep false (2*c) (pre [true,false,true] blank)))
  | s76 c =>
    cases c with
    | zero => cases Option.some.inj hn; exact hub011 v b (pre [true,false,true] blank)
    | succ c => cases Option.some.inj hn; exact hub011 v b (pre [true,true,true] (rep true (2*c) (pre [false,true] blank)))
  | s77 c d =>
    cases c with
    | zero => cases Option.some.inj hn; exact hub000 v b (pre [true,true,true] (rep true (2*d) (pre [false,true] blank)))
    | succ c => cases Option.some.inj hn; exact hub000 v b (pre [false,false] (rep false (2*c) (pre [true,true,true] (rep true (2*d) (pre [false,true] blank)))))
  | s158 c =>
    cases c with
    | zero =>
      cases Option.some.inj hn
      have h := hub011 v b (pre [false,true] blank)
      change run v (clock011 v b) (Dbase 0 b (pre [false,true,true] (pre [false,true] blank))) =
        some (Dbase 0 0 (rep false 2 (rep false (2*(b+3)) (push true blank))))
      rw [← rep_add]
      change run v (clock011 v b) (Dbase 0 b (pre [false,true,true] (pre [false,true] blank))) =
        some (Dbase 0 0 (rep false (2+2*(b+3)) (push true blank)))
      change run v (clock011 v b) (Dbase 0 b (pre [false,true,true] (pre [false,true] blank))) =
        some (Dbase 0 0 (rep false 3 (rep false (2*(b+2)) (rep false 1 (push true blank))))) at h
      simp only [← rep_add] at h
      rw [show 3+(2*(b+2)+1)=2+2*(b+3) by omega] at h
      exact h
    | succ c => cases Option.some.inj hn; exact hub011 v b (pre [true,true] (rep true (2*c) (pre [false,true] blank)))
  | s160 c =>
    cases c with
    | zero => cases Option.some.inj hn; exact hub010 v b (pre [false,true,false,true] blank)
    | succ c => cases Option.some.inj hn; exact hub010 v b (pre [false,false,false] (rep false (2*c) (pre [true,false,true] blank)))
  | s162 c d =>
    cases c with
    | zero => cases Option.some.inj hn; exact hub010 v b (pre [false,true,true,true] (rep true (2*d) (pre [false,true] blank)))
    | succ c => cases Option.some.inj hn; exact hub010 v b (pre [false,false,false] (rep false (2*c) (pre [true,true,true] (rep true (2*d) (pre [false,true] blank)))))
  | s230 c =>
    cases c with
    | zero => contradiction
    | succ c =>
      cases c with
      | zero => cases Option.some.inj hn; exact hub000 v b (pre [false,true] blank)
      | succ c => cases Option.some.inj hn; exact hub000 v b (pre [false,false,false] (rep false (2*c) (push true blank)))
  | s231 c d =>
    cases c with
    | zero => cases Option.some.inj hn; exact hub000 v b (pre [true,true] (rep true (2*d) (pre [false,true] blank)))
    | succ c => cases Option.some.inj hn; exact hub000 v b (pre [false,false] (rep false (2*c) (pre [true,true] (rep true (2*d) (pre [false,true] blank)))))
  | s294 c => cases Option.some.inj hn; exact hub010 v b (pre [false,false] (rep false (2*c) (push true blank)))
  | s296 c d =>
    cases c with
    | zero => cases Option.some.inj hn; exact hub010 v b (pre [false,true,true] (rep true (2*d) (pre [false,true] blank)))
    | succ c => cases Option.some.inj hn; exact hub010 v b (pre [false,false,false] (rep false (2*c) (pre [true,true] (rep true (2*d) (pre [false,true] blank)))))

theorem section_some (v : V) (h h' : Hub) (hn : next h = some h') :
    run v (cost v h) (encode h) = some (encode h') := by
  rcases h with ⟨b,t⟩
  have hs := shiftHub v b 0 (tailTape t)
  rw [Nat.add_zero] at hs
  exact run_trans hs (boundary_some v b t h' hn)

def Halts (v : V) (n : Nat) (s : Cfg) : Prop :=
  (∃ c, run v n s = some c) ∧ run v (n+1) s = none

theorem section_none (v : V) (h : Hub) (hn : next h = none) : Halts v (cost v h) (encode h) := by
  rcases h with ⟨b,t⟩
  have ht : t = s230 0 := by
    cases t <;> simp_all [next] <;> split at hn <;> simp_all
  subst t
  have hs := shiftHub v b 0 (tailTape (s230 0))
  rw [Nat.add_zero] at hs
  change run v (b*dCost v) (Dbase b 0 (pre [false,false,true] blank)) = some (Dbase 0 b (pre [false,false,true] blank)) at hs
  change Halts v (b*dCost v + clockHalt v b) (Dbase b 0 (pre [false,false,true] blank))
  constructor
  · obtain ⟨u,hu⟩ := hubHalt_live v b
    exact ⟨u,run_trans hs hu⟩
  · rw [Nat.add_assoc, run_add,hs]
    exact hubHalt v b

-- An 011-type boundary always has at least one left pair to drain on this orbit.
def invariant (h : Hub) : Prop :=
  match h.t with
  | s76 _ | s158 _ => h.a ≥ 1
  | _ => True

theorem inv_next (h h' : Hub) (hn : next h = some h') : invariant h' := by
  rcases h with ⟨a,t⟩
  cases t with
  | s7 | s74 | s294 => cases Option.some.inj hn; simp [invariant]
  | s75 c | s76 c | s158 c | s160 c =>
    cases c <;> cases Option.some.inj hn <;> simp [invariant]
  | s77 c d | s162 c d | s231 c d | s296 c d =>
    cases c <;> cases Option.some.inj hn <;> simp [invariant]
  | s230 c =>
    cases c with
    | zero => contradiction
    | succ c => cases c <;> cases Option.some.inj hn <;> simp [invariant]

-- All weighted clock comparisons are linear in the counter; finite table case split.
theorem cost_le (v : V) (h : Hub) (hi : invariant h) : cost v h ≤ cost v7 h := by
  rcases h with ⟨a,t⟩
  cases t <;> cases v <;> simp [cost,boundaryCost,clock7,clock010,clock000,clock011,clockHalt,aClock,dCost,aCost,tEntry7,tEnd7,tEndErase,t010,t000,tHalt,aD,bF,cR,eB,fR,invariant] at * <;> try omega
  all_goals
    split <;> simp_all <;> omega


def root : Cfg := ⟨A,blank,blank⟩
def rootCost : V → Nat
  | v1 | v4 | v11 | v14 => 14
  | v2 | v9 | v13 | v15 => 10
  | _ => 12

theorem rootReach (v : V) : run v (rootCost v) root = some (encode ⟨0,s7⟩) := by
  cases v <;> simp [rootCost,root,encode,Dbase,tailTape,run,step,table,rep,Option.bind,aD,bF,cR,eB,fR]

def root2 : Hub := ⟨0,s77 0 1⟩
def prefixCost (v : V) : Nat := rootCost v + cost v ⟨0,s7⟩

theorem root2Reach (v : V) : run v (prefixCost v) root = some (encode root2) :=
  run_trans (rootReach v) (section_some v ⟨0,s7⟩ root2 rfl)

theorem prefixCost_le (v : V) : prefixCost v ≤ prefixCost v7 := by cases v <;> decide

theorem cost_pos (v : V) (h : Hub) : 0 < cost v h := by
  rcases h with ⟨a,t⟩
  cases t <;> cases v <;> simp [cost,boundaryCost,clock7,clock010,clock000,clock011,clockHalt,aClock,dCost,aCost,tEntry7,tEnd7,tEndErase,t010,t000,tHalt,aD,bF,cR,eB,fR] <;> try omega
  all_goals split <;> simp_all <;> omega

theorem run_none_tail (v : V) (n m : Nat) (s : Cfg) (h : run v n s = none) :
    run v (n+m) s = none := by rw [run_add,h]; rfl

theorem halts_unique {v : V} {n m : Nat} {s : Cfg} (hn : Halts v n s) (hm : Halts v m s) : n=m := by
  rcases hn with ⟨⟨x,hx⟩,hn⟩
  rcases hm with ⟨⟨y,hy⟩,hm⟩
  by_cases h : n<m
  · have he := run_none_tail v (n+1) (m-(n+1)) s hn
    rw [show n+1+(m-(n+1))=m by omega,hy] at he
    contradiction
  · by_cases h' : m<n
    · have he := run_none_tail v (m+1) (n-(m+1)) s hm
      rw [show m+1+(n-(m+1))=n by omega,hx] at he
      contradiction
    · omega

theorem halts_after_prefix {v : V} {n k : Nat} {s t : Cfg}
    (h : Halts v n s) (hp : run v k s = some t) :
    k≤n ∧ Halts v (n-k) t := by
  rcases h with ⟨⟨x,hx⟩,hn⟩
  have hle : k≤n := by
    by_cases hgt : k≤n
    · exact hgt
    have he := run_none_tail v (n+1) (k-(n+1)) s hn
    rw [show n+1+(k-(n+1))=k by omega,hp] at he
    contradiction
  refine ⟨hle,⟨⟨x,?_⟩,?_⟩⟩
  · rw [show n=k+(n-k) by omega,run_add,hp] at hx
    exact hx
  · rw [show n+1=k+(n-k+1) by omega,run_add,hp] at hn
    exact hn

theorem halts_prepend {v : V} {n k : Nat} {s t : Cfg}
    (h : Halts v n t) (hp : run v k s = some t) : Halts v (k+n) s := by
  rcases h with ⟨⟨x,hx⟩,hn⟩
  exact ⟨⟨x,run_trans hp hx⟩,by rw [Nat.add_assoc,run_add,hp]; exact hn⟩

-- Positive macro clocks guarantee progress, so every finite primitive halt
-- decomposes into finitely many section transitions.  The largest table
-- has a matching halt at a clock no smaller than that of any other table.
theorem transfer_section (v : V) (n : Nat) (h : Hub) (hi : invariant h)
    (hh : Halts v n (encode h)) : ∃ m, n≤m ∧ Halts v7 m (encode h) := by
  induction n using Nat.strongRecOn generalizing h with
  | ind n ih =>
    cases hs : next h with
    | none =>
      have hn := halts_unique hh (section_none v h hs)
      exact ⟨cost v7 h, hn ▸ cost_le v h hi, section_none v7 h hs⟩
    | some h' =>
      obtain ⟨hle,hn⟩ := halts_after_prefix hh (section_some v h h' hs)
      have hp := cost_pos v h
      obtain ⟨m,hm,hh'⟩ := ih (n-cost v h) (by omega) h' (inv_next h h' hs) hn
      refine ⟨cost v7 h + m,?_,halts_prepend hh' (section_some v7 h h' hs)⟩
      have hc := cost_le v h hi
      omega

theorem transfer_root (v : V) (n : Nat) (hh : Halts v n root) :
    ∃ m, n≤m ∧ Halts v7 m root := by
  obtain ⟨hle,hn⟩ := halts_after_prefix hh (root2Reach v)
  obtain ⟨m,hm,hh'⟩ := transfer_section v (n-prefixCost v) root2 (by trivial) hn
  refine ⟨prefixCost v7+m,?_,halts_prepend hh' (root2Reach v7)⟩
  have hc := prefixCost_le v
  omega

def Bounded (B : Nat) (v : V) : Prop := ∀ n, Halts v n root → n+1≤B

theorem whole_group_bound (B : Nat) (hb : Bounded B v7) (v : V) : Bounded B v := by
  intro n hn
  obtain ⟨m,hm,hh⟩ := transfer_root v n hn
  have h := hb m hh
  omega

#print axioms whole_group_bound
end Counter6
