import SweepPumping

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56LE0RA.Counter
open BB6Coverage BB6Coverage.Agent31Pump

/-- A positive-time closed section invariant implies nonhalting of every
completion, via the original sparse zipper semantics. -/
theorem never_of_closed (p : PartialMachine) (Inv : Z0 → Prop)
    (first : ∃ k z, Inv z ∧ run0 p k ⟨0,[],[]⟩ = some z)
    (closed : ∀ z, Inv z → ∃ k z', 0 < k ∧ Inv z' ∧ run0 p k z = some z')
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  open BB6Coverage.Agent50Zipper in
  intro n
  have live : ∀ n, ∃ k z, n ≤ k ∧ Inv z ∧ run0 p k ⟨0,[],[]⟩ = some z := by
    intro j
    induction j with
    | zero =>
      obtain ⟨k,z,hi,hr⟩ := first
      exact ⟨k,z,by omega,hi,hr⟩
    | succ j ih =>
      obtain ⟨k,z,hk,hi,hr⟩ := ih
      obtain ⟨t,z',ht,hi',hr'⟩ := closed z hi
      exact ⟨k+t,z',by omega,hi',join0 hr hr'⟩
  obtain ⟨t,z,ht,_,hr⟩ := live n
  have hz : (zrun p t start).map project = some z := (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some c =>
    have H := zrun_sound p m hm t start c h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

/-- A block macro may read its current bit and the fixed remaining block,
then finish on the first bit of its untouched suffix. The rightmost cell is
not required to exist explicitly: the zipper reads implicit zero padding.
Iterating the macro transfers any number of copies, with arbitrary tails. -/
theorem scan (p : PartialMachine) (q : Fin 6) (b : Bool) (I O : List Bool) (k : Nat)
    (one : ∀ L R, run0 p k ⟨q,b::L,I++R⟩ =
      some ⟨q,R.headD false::(O++L),R.tail⟩)
    (n : Nat) (L R : List Bool) :
    run0 p (k*n) ⟨q,(rep (b::I) n++R).headD false::L,(rep (b::I) n++R).tail⟩ =
      some ⟨q,R.headD false::(rep O n++L),R.tail⟩ := by
  induction n generalizing L with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h := one L (rep (b::I) n++R)
    have g := join0 h (ih (O++L))
    have he : rep O n ++ (O++L) = O ++ (rep O n++L) := by
      simpa only [List.append_assoc] using congrArg (fun x => x ++ L) (rep_snoc O n)
    rw [he] at g
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    simpa only [rep,List.cons_append,List.headD_cons,List.tail_cons,List.append_assoc] using g

/-- Generic digit-language decomposition: all leading maximal digits can
be collected into one unbounded run, with a nonmaximal suffix. -/
inductive Code (D : List (List Bool)) (T : List (List Bool)) : List Bool → Prop where
  | terminal {r} : r ∈ T → Code D T r
  | cons {d r} : d ∈ D → Code D T r → Code D T (d++r)

theorem code_prefix {D T : List (List Bool)} {d r : List Bool} (hd : d ∈ D)
    (hr : Code D T r) (n : Nat) : Code D T (rep d n ++ r) := by
  induction n with
  | zero => exact hr
  | succ n ih => simpa only [rep,List.append_assoc] using Code.cons hd ih

theorem split {D T : List (List Bool)} {d r : List Bool} (hr : Code D T r) :
    ∃ n s, r = rep d n ++ s ∧
      (s ∈ T ∨ ∃ a R, a ∈ D ∧ a ≠ d ∧ Code D T R ∧ s = a++R) := by
  induction hr with
  | @terminal r ht => exact ⟨0,r,rfl,Or.inl ht⟩
  | @cons a r ha hr ih =>
    by_cases e : a = d
    · subst a
      obtain ⟨n,s,he,hs⟩ := ih
      exact ⟨n+1,s,by simp [rep,he,List.append_assoc],hs⟩
    · exact ⟨0,a++r,rfl,Or.inr ⟨a,r,ha,e,hr,rfl⟩⟩

#print axioms never_of_closed
#print axioms scan
#print axioms split
end BB6.Agent4Raw56LE0RA.Counter
