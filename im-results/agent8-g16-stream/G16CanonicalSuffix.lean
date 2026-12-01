import G16Period

namespace G16CanonicalSuffix
open G16Period

/-- After k active inputs, any two ordered, same-residue states at
    quotient distance at most 2^k are at quotient distance at most one. -/
theorem long_gap (ss : List Nat) (a d : Nat) (hd : d≤2^ss.length) :
    ∃ e≤1, word ss (a+5*d)=word ss a+5*e := by
  induction ss generalizing a d with
  | nil => exact ⟨d,by simpa using hd,rfl⟩
  | cons s ss ih =>
    obtain ⟨e,he,hb⟩ := active_gap s a d
    have hpow : e≤2^ss.length := by
      simp only [List.length_cons,Nat.pow_succ] at hd
      omega
    obtain ⟨f,hf,hEq⟩ := ih (active s a) e hpow
    exact ⟨f,hf,by simp only [word,he,hEq]⟩

/-- The state after a sufficiently long prefix is exactly one of the
    two same-residue endpoint trajectories. No approximation is used. -/
theorem endpoint_selection (ss : List Nat) (lo x hi : Nat)
    (hl : lo≤x) (hh : x≤hi) (hrl : lo%5=x%5) (hrh : hi%5=x%5)
    (hgap : hi-lo≤5*2^ss.length) :
    word ss x=word ss lo ∨ word ss x=word ss hi := by
  let d := (hi-lo)/5
  let e := (x-lo)/5
  let f := (hi-x)/5
  have hd : hi=lo+5*d := by dsimp [d]; omega
  have he : x=lo+5*e := by dsimp [e]; omega
  have hf : hi=x+5*f := by dsimp [f]; omega
  have hd' : d≤2^ss.length := by omega
  obtain ⟨u,hu,huEq⟩ := long_gap ss lo d hd'
  obtain ⟨v,hvEq,_⟩ := word_gap ss lo e
  obtain ⟨w,hwEq,_⟩ := word_gap ss x f
  rw [←hd] at huEq
  rw [←he] at hvEq
  rw [←hf] at hwEq
  omega

/-- Same-residue endpoints of a finite cap. -/
def lowRep (x : Nat) : Nat := 3+(x-3)%5
def highRep (M x : Nat) : Nat := M-(M-x)%5

theorem endpoint_reps (M x : Nat) (hx : 3≤x) (hM : x≤M) :
    3≤lowRep x ∧ lowRep x≤x ∧ x≤highRep M x ∧ highRep M x≤M ∧
    lowRep x%5=x%5 ∧ highRep M x%5=x%5 ∧ lowRep x<8 ∧ M<highRep M x+5 := by
  unfold lowRep highRep
  omega

theorem cap_endpoint_selection (ss : List Nat) (M x : Nat) (hx : 3≤x) (hM : x≤M)
    (hcap : M≤5*2^ss.length) :
    word ss x=word ss (lowRep x) ∨ word ss x=word ss (highRep M x) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,_,_⟩ := endpoint_reps M x hx hM
  exact endpoint_selection ss _ _ _ h2 h3 h5 h6 (by omega)

/-- Output signal, retaining only kind and exact conserved signal mass.
    True denotes a carry; its signed offset is mass-6. -/
def emit (s a : Nat) : Bool × Nat :=
  if (a+s)%2=0 then (true,(a+s)/2+4)
  else (false,((a+s)+3)/2)

def run : List Nat → Nat → Nat × List (Bool × Nat)
  | [], a => (a,[])
  | s::ss,a =>
    let t := run ss (active s a)
    (t.1,emit s a::t.2)

theorem run_state (ss : List Nat) (a : Nat) : (run ss a).1=word ss a := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => exact ih (active s a)

theorem run_length (ss : List Nat) (a : Nat) : (run ss a).2.length=ss.length := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => simp [run,ih]

theorem run_append (xs ys : List Nat) (a : Nat) :
    run (xs++ys) a =
      ((run ys (word xs a)).1, (run xs a).2++(run ys (word xs a)).2) := by
  induction xs generalizing a with
  | nil => rfl
  | cons s ss ih => simp [run,word,ih]

/-- Exact suffix reuse for a compressed transduction: only the short
    distinguishing prefix needs arbitrary-state expansion. -/
theorem canonical_splice (prefix suffix : List Nat) (M x : Nat)
    (hx : 3≤x) (hM : x≤M) (hcap : M≤5*2^prefix.length) :
    ∃ b, (b=lowRep x ∨ b=highRep M x) ∧
      run (prefix++suffix) x =
      ((run suffix (word prefix b)).1,
        (run prefix x).2++(run suffix (word prefix b)).2) := by
  rcases cap_endpoint_selection prefix M x hx hM hcap with h|h
  · exact ⟨lowRep x,Or.inl rfl,by rw [run_append,h]⟩
  · exact ⟨highRep M x,Or.inr rfl,by rw [run_append,h]⟩

theorem active_cap (s a M : Nat) (ha : 3≤a) (hM : a≤M) (hs : s+9≤M) :
    3≤active s a ∧ active s a≤M := by
  unfold active
  split <;> omega

theorem word_cap (ss : List Nat) (a M : Nat) (ha : 3≤a) (hM : a≤M)
    (hs : ∀ s∈ss, s+9≤M) : 3≤word ss a ∧ word ss a≤M := by
  induction ss generalizing a with
  | nil => exact ⟨ha,hM⟩
  | cons s ss ih =>
    obtain ⟨hl,hh⟩ := active_cap s a M ha hM (hs s (by simp))
    exact ih _ hl hh (fun v hv => hs v (List.mem_cons_of_mem _ hv))

theorem emit_mass (s a : Nat) :
    active s a+(emit s a).2=a+s+6 := by
  unfold active emit
  split <;> simp_all <;> omega

theorem emit_carry_nonneg (s a : Nat) (ha : 3≤a) (h : (emit s a).1=true) :
    6≤(emit s a).2 := by
  unfold emit at *
  split at h
  · rename_i he
    simp [he]
    omega
  · contradiction

#print axioms long_gap
#print axioms endpoint_selection
#print axioms endpoint_reps
#print axioms cap_endpoint_selection
#print axioms canonical_splice
#print axioms word_cap
#print axioms emit_mass
#print axioms emit_carry_nonneg
end G16CanonicalSuffix
