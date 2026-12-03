import H081CarrierDescent

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Each stable contraction prepends one even-length flag block. -/
def historyBlock (l : Nat) : List Bool :=
  List.replicate (2*l-1) false ++ [true]

/-- Chronological contraction parameters; later blocks occur nearer
the left head, i.e. in reverse chronological order. -/
def historyFlags : List Nat → List Bool → List Bool
  | [], F => F
  | l::ls, F => historyFlags ls (historyBlock l ++ F)

def historyStack : List Nat → List Nat → List Nat
  | [], R => R
  | l::ls, R => l::boostRuns l (historyStack ls R)

/-- An arbitrary finite sequence of stable contracting carrier steps,
with a recorded arithmetic history. No cutoff on its depth. -/
inductive StableHistory : Nat → List Nat → Nat → Prop
  | stop (C : Nat) : StableHistory C [] C
  | step (l : Nat) {ls : List Nat} {C : Nat} (hl : 0<l) :
      StableHistory (3*l+3) ls C → StableHistory (4*l+2) (l::ls) C

theorem stable_history_positive {C ls D} (h : StableHistory C ls D) :
    ∀ l ∈ ls, 0<l := by
  induction h with
  | stop => simp
  | step l hl h ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hl
    · exact ih x hx

theorem stable_history_live {C ls D} (hh : StableHistory C ls D) (F : List Bool) :
    ∃ t, LiveAt t (carrierState C .stable F)
      (carrierState D .stable (historyFlags ls F)) := by
  induction hh generalizing F with
  | stop C => exact ⟨0,live_exact rfl⟩
  | @step l ls D hl hh ih =>
    let s := 2*l+1
    have hs : 2≤s := by omega
    have he : (3*s+CarrierKind.stable.d/2)%2=0 := by
      simp only [CarrierKind.d]; unfold s; omega
    obtain ⟨t,ht,h1⟩ := carrier_contract s .stable F hs he
    have h1' : LiveAt t (carrierState (4*l+2) .stable F)
        (carrierState (3*l+3) .stable (historyBlock l ++ F)) := by
      simpa only [s,CarrierKind.d,CarrierKind.next,historyBlock,List.append_assoc,List.singleton_append,
        show 2*(2*l+1)=4*l+2 by omega,
        show (3*(2*l+1)+6/2)/2=3*l+3 by omega,
        show 2*l+1-2=2*l-1 by omega] using h1
    obtain ⟨u,h2⟩ := ih (historyBlock l ++ F)
    exact ⟨t+u,live_join h1' h2⟩

/-- At the odd-one exit the phase-one head has been removed. Each
whole flag block is now processed as one emission; the right suffix
is preserved exactly, and the original next run is boosted by 3*l. -/
theorem history_block_emit (l : Nat) (hl : 0<l) (W R : List Nat) :
    ∃ t, 0<t ∧ LiveAt t
      (sect (List.replicate (2*l-1) 1 ++ 2::W) 3 R)
      (sect W 3 (l::boostRuns l R)) := by
  let k := l-1
  have he : 2*l-1=2*k+1 := by omega
  rw [he,List.replicate_succ,List.cons_append]
  have h1 := sect_reset_pairs_any 1 k (2::W) R
  have h2 := reset_two (1+k) W (boostRuns k R) (by omega)
  rw [boostRuns_succ,show 1+k=l by omega,show k+1=l by omega] at h2
  have h1' : LiveAt (pairCost 1 k)
      (sect (1::(List.replicate (2*k) 1 ++ 2::W)) 3 R)
      (sect (l::2::W) 3 (boostRuns k R)) := by
    simpa only [show 1+k=l by omega] using h1
  have h := live_join h1' h2
  exact ⟨_,by omega,h⟩

/-- The order of the emitted right stack is chronological, although
the stored left word is reverse chronological. -/
theorem history_emit_all (ls : List Nat) (F : List Bool) (R : List Nat)
    (hp : ∀ l ∈ ls, 0<l) :
    ∃ t, LiveAt t (sect ((historyFlags ls F).map flagDigit) 3 R)
      (sect (F.map flagDigit) 3 (historyStack ls R)) := by
  induction ls generalizing F R with
  | nil => exact ⟨0,live_exact rfl⟩
  | cons l ls ih =>
    have hl := hp l (by simp)
    obtain ⟨t,h1⟩ := ih (historyBlock l ++ F) R (fun x hx => hp x (by simp [hx]))
    have h1' : LiveAt t (sect ((historyFlags (l::ls) F).map flagDigit) 3 R)
        (sect (List.replicate (2*l-1) 1 ++ 2::F.map flagDigit) 3
          (historyStack ls R)) := by
      simpa only [historyFlags,historyBlock,List.map_append,flags_unary,List.map_cons,List.map_nil,
        flagDigit,ite_true,List.append_assoc,List.singleton_append] using h1
    obtain ⟨u,hu,h2⟩ := history_block_emit l hl (F.map flagDigit) (historyStack ls R)
    exact ⟨t+u,live_join h1' h2⟩

/-- Positive unary reset word with an arbitrary untouched right stack. -/
theorem history_unary_finish (h : Nat) (hh : 0<h) (R : List Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect (List.replicate h 1) 3 R)
      (sect [] 1 (((h+1)/2)::boostRuns (h/2+1) R)) := by
  let v := h/2
  by_cases he : h%2=0
  · let k := v-1
    have hk : h=2*k+2 := by omega
    rw [hk,List.replicate_succ]
    have h1 := finish_odd 1 k R (by decide)
    have h1' : LiveAt (pairCost 1 k+(9+6*(1+k))+(8+1+k))
        (sect (1::List.replicate (2*k+1) 1) 3 R)
        (sect [] 1 (((2*k+2+1)/2)::boostRuns ((2*k+2)/2+1) R)) := by
      simpa only [show (2*k+2+1)/2=1+k by omega,
        show (2*k+2)/2+1=k+2 by omega] using h1
    exact ⟨_,by omega,h1'⟩
  · have hk : h=2*v+1 := by omega
    rw [hk,List.replicate_succ]
    have h1 := finish_even 1 v R (by decide)
    have h1' : LiveAt (pairCost 1 v+(8+1+v))
        (sect (1::List.replicate (2*v) 1) 3 R)
        (sect [] 1 (((2*v+1+1)/2)::boostRuns ((2*v+1)/2+1) R)) := by
      simpa only [show (2*v+1+1)/2=1+v by omega,
        show (2*v+1)/2+1=v+1 by omega] using h1
    exact ⟨_,by omega,h1'⟩

/-- Closed-form stack output of arbitrarily long stable carrier histories
ending in the odd-one exit, starting with an ordinary unary left suffix.
All transition counts are exact compositions of accepted macro theorems. -/
theorem stable_history_odd_one_return (C D h : Nat) (ls : List Nat)
    (hh : StableHistory C ls D) (hD : D%4=1) (hp : 0<h) :
    ∃ t, 0<t ∧ LiveAt t (carrierState C .stable (List.replicate h false))
      (sect [] 1 (((h+1)/2)::boostRuns (h/2+1)
        (historyStack ls [13*(D/4)+8,3*(D/4)+9]))) := by
  let q := D/4
  let m := 3*D+5
  let F := List.replicate h false
  let G := historyFlags ls F
  have hd : D=4*q+1 := by omega
  have hm : m+1=3*D+6 := by omega
  obtain ⟨t,h1⟩ := stable_history_live hh F
  have h2 := sect_odd_burst_one q m (G.map flagDigit) [6] (by omega)
  rw [← hd,hm] at h2
  have h2' : LiveAt ((12*q+6+5*m)+pairCost m q+(10+m+q))
      (carrierState D .stable G)
      (sect (G.map flagDigit) 3 [13*q+8,3*q+9]) := by
    simpa only [carrierState,CarrierKind.d,CarrierKind.e,boostRuns,
      show m+q=13*q+8 by omega,show 6+3*(q+1)=3*q+9 by omega] using h2
  obtain ⟨u,h3⟩ := history_emit_all ls F [13*q+8,3*q+9] (stable_history_positive hh)
  rw [show F.map flagDigit=List.replicate h 1 by exact flags_unary h] at h3
  obtain ⟨v,hv,h4⟩ := history_unary_finish h hp (historyStack ls [13*q+8,3*q+9])
  exact ⟨_,by omega,live_join (live_join (live_join h1 h2') h3) h4⟩

#print axioms stable_history_live
#print axioms history_emit_all
#print axioms stable_history_odd_one_return
end BB6Coverage.Agent47H081
