import G16MassRope
import G16MassRankCert

namespace G16MassAdjacentChain
open G16MassWords G16MassBridge G16MassRoot G16MassLengthCert G16MassRope

/-- Extending an already evaluated finite input by one even group
adds exactly one output group. The old output is unchanged. -/
theorem append_even {w o : Word} {y b u z m : Nat}
    (he : Eval w 0 y b o)
    (hs : step y u = (z,false,m)) :
    massNext (list w++[u]) = list o++[b+m] := by
  unfold Eval G16MassCompressed.Eval at he
  unfold massNext
  change (run 0 0 (list w++[u])).2.2 = list o++[b+m]
  rw [run_append]
  change (let (y',b',vs) := run 0 0 (G16MassCompressed.list (toWord w))
          let (z',c',ws) := run y' b' [u]
          (z',c',vs++ws)).2.2 = list o++[b+m]
  rw [he]
  simp [run,hs,list]

theorem append_odd {w o : Word} {y b u z m : Nat}
    (he : Eval w 0 y b o)
    (hs : step y u = (z,true,m)) :
    massNext (list w++[u]) = list o := by
  unfold Eval G16MassCompressed.Eval at he
  unfold massNext
  change (run 0 0 (list w++[u])).2.2 = list o
  rw [run_append]
  change (let (y',b',vs) := run 0 0 (G16MassCompressed.list (toWord w))
          let (z',c',ws) := run y' b' [u]
          (z',c',vs++ws)).2.2 = list o
  rw [he]
  simp [run,hs,list]

/-- The extra root input survives precisely the indicated even step
at each layer. Only the smaller prefix requires a full transfer proof.
The extra mass is the next pending-plus-active emission. -/
inductive AdjacentChain : Nat → Word → Nat → Word → Nat → Prop
  | nil (w : Word) (u : Nat) : AdjacentChain 0 w u w u
  | cons {d : Nat} {w v z : Word} {u t y b x m : Nat}
      (hw : (list w++[u]).head? ≠ some 6)
      (he : Eval w 0 y b v)
      (hs : step y u = (x,false,m))
      (ht : AdjacentChain d v (b+m) z t) :
      AdjacentChain (d+1) w u z t

theorem AdjacentChain.left_eq {d : Nat} {w z : Word} {u t : Nat}
    (h : AdjacentChain d w u z t) :
    iter d (list w) = list z := by
  induction h with
  | nil => rfl
  | cons hw he hs ht ih =>
    rw [iter,massNext_eval he]
    exact ih

theorem AdjacentChain.right_eq {d : Nat} {w z : Word} {u t : Nat}
    (h : AdjacentChain d w u z t) :
    iter d (list w++[u]) = list z++[t] := by
  induction h with
  | nil => rfl
  | cons hw he hs ht ih =>
    rw [iter,append_even he hs]
    exact ih

theorem AdjacentChain.right_safe {d : Nat} {w z : Word} {u t : Nat}
    (h : AdjacentChain d w u z t) :
    sixAvoid d (list w++[u]) := by
  induction h with
  | nil => trivial
  | cons hw he hs ht ih =>
    refine ⟨hw,?_⟩
    rw [append_even he hs]
    exact ih

/-- A nonempty rope's head is known without unfolding its entire list. -/
theorem head_append_one (w : Word) (u : Nat) :
    (list w++[u]).head? = some (w.map Prod.fst |>.getD u) := by
  cases w with
  | none => rfl
  | some p => rcases p with ⟨v,t⟩; rfl

theorem AdjacentChain.left_safe {d : Nat} {w z : Word} {u t : Nat}
    (h : AdjacentChain d w u z t) :
    sixAvoid d (list w) := by
  induction h with
  | nil => trivial
  | cons hw he hs ht ih =>
    refine ⟨?_,?_⟩
    · intro hbad
      rw [head_append_one] at hw
      rw [list_head] at hbad
      rw [hbad] at hw
      exact hw rfl
    · rw [massNext_eval he]
      exact ih

theorem root_succ_eq {k : Nat} {w : Word} (h : list w = rootPrefix k) :
    list w++[64] = rootPrefix (k+1) := by
  rw [h]
  rfl

theorem source_safe_of_adjacent {k d t : Nat} {w : Word}
    (hr : list w = rootPrefix k) (hc : AdjacentChain d w 64 none t) :
    prefixSafe (15+8*k) := by
  apply root_prefixSafe_of_empty k d
  · rw [←hr]; exact hc.left_safe
  · rw [←hr]; exact hc.left_eq

theorem first_live_of_adjacent_chain {k d t : Nat} {w : Word}
    (hr : list w = rootPrefix k) (hc : AdjacentChain d w 64 none t) :
    G16MassRankCert.FirstLive d (k+1) := by
  apply G16MassRankCert.firstLive_of_adjacent d k
  · rw [←hr]; exact hc.left_eq
  · rw [←root_succ_eq hr,hc.right_eq]; simp [list,toWord,G16MassCompressed.list]

theorem universal_depth_of_adjacent {k d t : Nat} {w z : Word}
    (hr : list w = rootPrefix k) (hc : AdjacentChain d w 64 z t) :
    ∀ j,sixAvoid d (rootPrefix j) := by
  apply G16MassCompressed.safe_heads_of_witness d (k+1)
  · rw [←root_succ_eq hr]; exact hc.right_safe
  · rw [←root_succ_eq hr,hc.right_eq]
    cases z with
    | none => simp [list,toWord,G16MassCompressed.list]
    | some p => rcases p with ⟨u,v⟩; simp [list,toWord,G16MassCompressed.list]

#print axioms source_safe_of_adjacent
#print axioms first_live_of_adjacent_chain
#print axioms universal_depth_of_adjacent
end G16MassAdjacentChain
