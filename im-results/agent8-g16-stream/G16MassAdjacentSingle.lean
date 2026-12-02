import G16MassRope
import G16MassRankCert

namespace G16MassAdjacentSingle
open G16MassRope G16MassWords G16MassBridge G16MassRoot G16MassPeriodicCert G16MassLengthCert

/-- An appended group can only add one final emission or coalesce.
No earlier emitted group is modified. -/
theorem append_step_raw {w v : List Nat} {y b u z m : Nat} {e : Bool}
    (he : G16MassWords.run 0 0 w=(y,b,v)) (hs : step y u=(z,e,m)) :
    massNext (w++[u]) = if e then v else v++[b+m] := by
  change (G16MassWords.run 0 0 (w++[u])).2.2 = _
  rw [G16MassWords.run_append,he]
  cases e <;> simp [G16MassWords.run,hs]

theorem massNext_append_one (w : List Nat) (u : Nat) :
    massNext (w++[u])=massNext w ∨
    ∃v,massNext (w++[u])=massNext w++[v] := by
  rcases h : G16MassWords.run 0 0 w with ⟨y,b,vs⟩
  rcases hs : step y u with ⟨z,e,m⟩
  have hv : massNext w=vs := by
    change (G16MassWords.run 0 0 w).2.2=vs
    simp [h]
  rw [hv,append_step_raw h hs]
  cases e <;> simp

theorem iter_adjacent_or_equal (d : Nat) (w : List Nat) (u : Nat) :
    iter d (w++[u])=iter d w ∨
    ∃v,iter d (w++[u])=iter d w++[v] := by
  induction d generalizing w u with
  | zero => exact Or.inr ⟨u,rfl⟩
  | succ d ih =>
    simp only [iter]
    rcases massNext_append_one w u with h|⟨v,h⟩
    · exact Or.inl (congrArg (iter d) h)
    · rw [h]; exact ih (massNext w) v

theorem iter_add (a b : Nat) (w : List Nat) :
    iter (a+b) w=iter b (iter a w) := by
  induction a generalizing w with
  | zero => simp [iter]
  | succ a ih => rw [show a+1+b=a+b+1 by omega,iter,ih,iter]

/-- Every intervening depth of a live adjacent pair differs by a singleton.
Coalescence is irreversible, not an inconclusive generator failure. -/
theorem adjacent_survives_each {w : List Nat} {u d : Nat}
    (h : iter d (w++[u]) ≠ iter d w) (j : Nat) (hj : j≤d) :
    ∃v,iter j (w++[u])=iter j w++[v] := by
  rcases iter_adjacent_or_equal j w u with he|ha
  · exfalso
    apply h
    rw [show d=j+(d-j) by omega,iter_add,iter_add,he]
  · exact ha

theorem append_step {w v : Word} {y b u z m : Nat}
    (he : Eval w 0 y b v) (hs : step y u=(z,false,m)) :
    massNext (list w++[u])=list v++[b+m] := by
  unfold G16MassRope.Eval G16MassCompressed.Eval at he
  change G16MassWords.run 0 0 (list w)=(y,b,list v) at he
  simpa using append_step_raw he hs

theorem appended_head_safe {w : Word} {u : Nat}
    (ha : w.map Prod.fst ≠ some 6) (hb : w=none → u≠6) :
    (list w++[u]).head? ≠ some 6 := by
  rw [List.head?_append,list_head]
  cases h : w.map Prod.fst with
  | none => have hw : w=none := Option.map_eq_none_iff.mp h
            simpa using hb hw
  | some a => simpa [h] using ha

/-- Store only the shorter rope. The longer adjacent word is represented
by its one extra mass. All emissions and head tests remain exact. -/
inductive AdjacentChain : Nat → Word → Nat → Word → Nat → Prop
  | nil (w : Word) (u : Nat) : AdjacentChain 0 w u w u
  | cons {d : Nat} {w v q : Word} {u y b z m t : Nat}
      (ha : w.map Prod.fst ≠ some 6) (hb : w=none → u≠6)
      (he : Eval w 0 y b v) (hs : step y u=(z,false,m))
      (ht : AdjacentChain d v (b+m) q t) :
      AdjacentChain (d+1) w u q t

theorem AdjacentChain.sound {d : Nat} {w q : Word} {u t : Nat}
    (h : AdjacentChain d w u q t) :
    sixAvoid d (list w) ∧ sixAvoid d (list w++[u]) ∧
      iter d (list w)=list q ∧ iter d (list w++[u])=list q++[t] := by
  induction h with
  | nil => exact ⟨trivial,trivial,rfl,rfl⟩
  | cons ha hb he hs ht ih =>
    rcases ih with ⟨hsa,hsb,hia,hib⟩
    have ea := massNext_eval he
    have eb := append_step he hs
    refine ⟨⟨by simpa only [list_head] using ha,?_⟩,
      ⟨appended_head_safe ha hb,?_⟩,?_,?_⟩
    · rw [ea]; exact hsa
    · rw [eb]; exact hsb
    · rw [iter,ea]; exact hia
    · rw [iter,eb]; exact hib

theorem source_safe_of_adjacent {k d t : Nat} {w : Word}
    (hr : list w=rootPrefix k) (hc : AdjacentChain d w 64 none t) :
    prefixSafe (15+8*k) := by
  apply root_prefixSafe_of_empty k d
  · rw [←hr]; exact hc.sound.1
  · rw [←hr]; exact hc.sound.2.2.1

theorem universal_depth_of_adjacent {k d t : Nat} {w : Word}
    (hr : list w=rootPrefix k) (hc : AdjacentChain d w 64 none t) :
    ∀ j,sixAvoid d (rootPrefix j) := by
  apply G16MassCompressed.safe_heads_of_witness d (k+1)
  · change sixAvoid d (rootPrefix k++[64])
    rw [←hr]; exact hc.sound.2.1
  · change iter d (rootPrefix k++[64])≠[]
    rw [←hr,hc.sound.2.2.2]
    simp [list,toWord,G16MassCompressed.list]

theorem first_live_of_adjacent {k d t : Nat} {w : Word}
    (hr : list w=rootPrefix k) (hc : AdjacentChain d w 64 none t) :
    G16MassRankCert.FirstLive d (k+1) := by
  apply G16MassRankCert.firstLive_of_adjacent d k
  · rw [←hr]; exact hc.sound.2.2.1
  · change iter d (rootPrefix k++[64])≠[]
    rw [←hr,hc.sound.2.2.2]
    simp [list,toWord,G16MassCompressed.list]

#print axioms adjacent_survives_each
#print axioms AdjacentChain.sound
#print axioms source_safe_of_adjacent
#print axioms universal_depth_of_adjacent
#print axioms first_live_of_adjacent
end G16MassAdjacentSingle
