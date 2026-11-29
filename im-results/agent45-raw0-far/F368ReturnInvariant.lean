import F368Coverage
import F368BackShape
namespace F368

/-- Sufficient reachability invariant over A-at-right-end tapes.
    The only unproved obligation is preservation of an appropriate Inv,
    not agreement with the primitive transition system. -/
def ReturnClosed (Inv : Tape → Prop) : Prop :=
  ∀ l, Inv l → ∃ n l', 0 < n ∧ Inv l' ∧
    run n (a l blank) = some (a l' blank)

theorem return_reaches (Inv : Tape → Prop) (h : ReturnClosed Inv)
    (k : Nat) (l : Tape) (hl : Inv l) :
    ∃ n l', k ≤ n ∧ Inv l' ∧ run n (a l blank) = some (a l' blank) := by
  induction k generalizing l with
  | zero => exact ⟨0,l,by omega,hl,rfl⟩
  | succ k ih =>
    obtain ⟨t,v,ht,hv,hr⟩ := h l hl
    obtain ⟨n,w,hn,hw,hr'⟩ := ih v hv
    exact ⟨t+n,w,by omega,hw,run_comp hr hr'⟩

theorem return_nonhalt (Inv : Tape → Prop) (h : ReturnClosed Inv)
    (hblank : Inv blank) : ∀ n, (run n (a blank blank)).isSome = true := by
  intro n
  obtain ⟨t,v,ht,_,hr⟩ := return_reaches Inv h n blank hblank
  cases e : run n (a blank blank) with
  | some c => rfl
  | none =>
    have he : t = n+(t-n) := by omega
    rw [he,run_add,e] at hr
    contradiction

theorem return_closes_completion (Inv : Tape → Prop) (h : ReturnClosed Inv)
    (hblank : Inv blank) (m : BB6.Coverage.SimpleMachine) (hm : completion m) :
    ∀ n, (BB6.Coverage.run (BB6.Coverage.tick m) n).isSome = true := by
  apply nonhalt_completion m hm
  exact (no_primitive_halt_iff (.A blank blank)).mp (return_nonhalt Inv h hblank)

/-- For aligned inputs the successor and cost are already kernel-proved;
    only the invariant membership test remains. -/
theorem aligned_return_closed (Inv : Tape → Prop) (xs : List Bool)
    (h : Inv (pairScan xs).left) :
    ∃ n l', 0 < n ∧ Inv l' ∧
      run n (a (pairs xs blank) blank) = some (a l' blank) :=
  ⟨4+(pairScan xs).ticks,(pairScan xs).left,by omega,h,pairScan_round xs⟩

#print axioms return_closes_completion
#print axioms aligned_return_closed
end F368
