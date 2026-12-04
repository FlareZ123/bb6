import AdmissibleFrontier

namespace H023.Frontier

/-- A left-moving first contact with a blank D cell is transferred to
a D1 contact with arbitrary tail, with the original right ray unchanged. -/
theorem first_contact_D_patch (c : Cfg) (r tail : Stream)
    (hl : leftward c = true)
    (hs : step c = some (D zero false r)) :
    step (cfgPatch c 0 (cons true tail)) = some (D tail true r) := by
  rcases c with ⟨q,l,a,v⟩
  cases q <;> cases a <;> simp_all [leftward,step,left,D,cfgPatch]

/-- Every member of a gate family replays the same certified first
contact, irrespective of its alternating tail. -/
theorem gate_D_contact {b t : Nat} {c : Cfg} {r : Stream}
    (path : SafePath S (b+1) t c 0)
    (hl : leftward c = true)
    (hs : step c = some (D zero false r)) (k : Nat) :
    run (4+t+1) (gate b k) = some (D (pair false true k zero) true r) := by
  have h := path.run_patch (cons true (pair false true k zero))
  have h' := first_contact_D_patch c r (pair false true k zero) hl hs
  rw [show 4+t+1=4+(t+1) by omega,run_add,gate_entry]
  change run (t+1) (cfgPatch S (b+1) (cons true (pair false true k zero))) = _
  rw [run_add,h]
  simp [run,h']

/-- The gate family is closed when its first contact is a T word
with even trailing alternating parameter and terminal length exactly
the gate's buffer length plus one. The cycle has variable positive time. -/
theorem T_self_contact {b t : Nat} {c : Cfg} (P i : Nat)
    (path : SafePath S (b+1) t c 0)
    (hl : leftward c = true)
    (hs : step c = some (D zero false (fourRoot (P+1) (2*i) (b+6)))) :
    ∀ k, ∃ n, 0<n ∧ run n (gate b k) = some (gate b (k+P+4+2*i)) := by
  intro k
  have h1 := gate_D_contact path hl hs k
  have h2 := contact_four_transfer k P (2*i) (b+6)
  have h3 := four_to_two (k+1+(P+1)) (2*i) (b+6)
  have h4 := internal_even_reduce (k+1+(P+1)+2) i (b+5)
  have h4' : run (2*(k+1+(P+1)+2)+2+14*i+3*(b+5+1)+18)
      (root (twoRoot (k+1+(P+1)+2) (2*i) (b+6))) =
      some (gate b (k+P+4+2*i)) := by
    simpa only [twoRoot,gate,show b+5+1=b+6 by omega,
      show k+1+(P+1)+2+1+2*i=k+P+4+2*i+1 by omega] using h4
  exact ⟨_,by omega,join h1 (join h2 (join h3 h4'))⟩

/-- Positive-time parameterized closure excludes a halt at any query,
even if return times depend arbitrarily on the parameter. -/
theorem live_of_family {f : Nat → Cfg}
    (h : ∀ k, ∃ n k', 0<n ∧ run n (f k) = some (f k')) :
    ∀ t k, run t (f k) ≠ none := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro k ht
    obtain ⟨n,k',hn,hr⟩ := h k
    by_cases hle : n≤t
    · have he : t=n+(t-n) := by omega
      rw [he,run_add,hr] at ht
      exact ih (t-n) (by omega) k' ht
    · have he : n=t+(n-t) := by omega
      rw [he,run_add,ht] at hr
      contradiction

theorem T_self_contact_live {b t : Nat} {c : Cfg} (P i : Nat)
    (path : SafePath S (b+1) t c 0)
    (hl : leftward c = true)
    (hs : step c = some (D zero false (fourRoot (P+1) (2*i) (b+6)))) :
    ∀ k n, run n (gate b k) ≠ none := by
  have h : ∀ k, ∃ n k', 0<n ∧ run n (gate b k) = some (gate b k') := by
    intro k
    obtain ⟨n,hn,hr⟩ := T_self_contact P i path hl hs k
    exact ⟨n,_,hn,hr⟩
  intro k n
  exact live_of_family h n k

/-- An eligible request born at a historical T root can only redirect
to that root's depth or an earlier depth, unless it exceeds the
frontier (a separate frame-renewal certificate). -/
theorem T_redirect_le (d born : Nat)
    (hd : d%4=3) (hb : born%4=3)
    (h : d≤born+2) :
    d≤born := by omega

/-- A non-self T redirection strictly decreases depth. In particular
a sequence of such eligible redirections has finite length. -/
theorem T_strict_chain_bound (d : Nat → Nat) (n : Nat)
    (hd : ∀ i≤n, d i%4=3)
    (h : ∀ i<n, d (i+1)<d i) :
    4*n+3≤d 0 := by
  induction n with
  | zero =>
    have hh := hd 0 (by omega)
    omega
  | succ n ih =>
    have hh := ih (fun i hi => hd i (by omega)) (fun i hi => h i (by omega))
    -- Strengthen to sum of gaps by independent induction below.
    have hgap : ∀ j≤n+1, 4*j+d j≤d 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have h1 := hd j (by omega)
        have h2 := hd (j+1) hj
        have h3 := h j (by omega)
        omega
    have hg := hgap (n+1) (by omega)
    have hlast := hd (n+1) (by omega)
    omega

#print axioms T_redirect_le
#print axioms T_strict_chain_bound
#print axioms first_contact_D_patch
#print axioms gate_D_contact
#print axioms T_self_contact
#print axioms live_of_family
#print axioms T_self_contact_live
end H023.Frontier
