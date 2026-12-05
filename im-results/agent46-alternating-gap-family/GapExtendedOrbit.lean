import GapExtendedClock
namespace BB6Coverage.Agent46GapExt
open BB6Coverage Agent31Pump
open BB6Coverage.Agent46Gap (ZEq zeq_symm run_congr step_none_congr)

def HaltsIn (v : Variant) (n : Nat) (z : Z0) : Prop :=
  (run0 (table v) n z).isSome = true ∧ run0 (table v) (n+1) z = none

theorem exec_then_halt {v n k a b} (h : Exec v n a b) (g : HaltsIn v k b) :
    HaltsIn v (n+k) a := by
  obtain ⟨z,hz,hzb⟩ := h
  rcases g with ⟨hg,hh⟩
  cases hb : run0 (table v) k b with
  | none => simp [hb] at hg
  | some t =>
    obtain ⟨u,hu,htu⟩ := run_congr (table v) k (zeq_symm hzb) hb
    have hrun := join0 hz hu
    rw [run0_add,hb] at hh
    change run0 (table v) 1 t = none at hh
    have hs : step0 (table v) t = none := by
      cases he : step0 (table v) t with
      | none => rfl
      | some x => rw [run0,he] at hh; contradiction
    have hsu := step_none_congr (table v) htu hs
    constructor
    · rw [hrun]; rfl
    · rw [run0_add,hrun]
      change run0 (table v) 1 u = none
      rw [run0,hsu]; rfl

def addReturn (n : Nat) : ReturnResult → ReturnResult
  | .halted k => .halted (n+k)
  | .live k G => .live (n+k) G

def iterate (v : Variant) : Nat → List Nat → ReturnResult
  | 0,G => .live 0 G
  | k+1,G =>
    match canonical v G with
    | .halted n => .halted n
    | .live n H => addReturn n (iterate v k H)

def resultSound (v : Variant) (G : List Nat) : ReturnResult → Prop
  | .halted n => HaltsIn v n (C G)
  | .live n H => Exec v n (C G) (C H)

theorem iterate_sound (v : Variant) (k : Nat) (G : List Nat) :
    resultSound v G (iterate v k G) := by
  induction k generalizing G with
  | zero => exact reflE _ _
  | succ k ih =>
    rw [iterate]
    cases he : canonical v G with
    | halted n => exact canonical_halt v G n he
    | live n H =>
      change resultSound v G (addReturn n (iterate v k H))
      have hs := canonical_live v G H n he
      have hi := ih H
      cases hh : iterate v k H with
      | halted m =>
        rw [hh] at hi
        exact exec_then_halt hs hi
      | live m J =>
        rw [hh] at hi
        exact joinE hs hi

theorem root_exec (v : Variant) : Exec v 32 ⟨0,[],[]⟩ (C [2,0,2]) :=
  exactE (root v)

theorem root_iterate_live (v : Variant) (k n : Nat) (G : List Nat)
    (h : iterate v k [2,0,2] = .live n G) :
    Exec v (32+n) ⟨0,[],[]⟩ (C G) := by
  have hi := iterate_sound v k [2,0,2]
  rw [h] at hi
  exact joinE (root_exec v) hi

theorem root_iterate_halt (v : Variant) (k n : Nat)
    (h : iterate v k [2,0,2] = .halted n) :
    HaltsIn v (32+n) ⟨0,[],[]⟩ := by
  have hi := iterate_sound v k [2,0,2]
  rw [h] at hi
  exact exec_then_halt (root_exec v) hi

/-- Integer-scaled quadratic potential using the conservative source clock.
    Growth by at least 3 pays for a whole canonical return. -/
def potential (s : Nat) : Nat := 7*s*s+67*s

theorem potential_mono {r s : Nat} (h : r ≤ s) : potential r ≤ potential s := by
  unfold potential
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 7 h) h) (Nat.mul_le_mul_left 67 h)

theorem potential_step (s : Nat) : potential s + 6*(7*s+44) ≤ potential (s+3) := by
  simp [potential,Nat.mul_add,Nat.add_mul] <;> omega

theorem canonical_potential (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) : potential (span G)+6*n ≤ potential (span H) := by
  have hc := canonical_clock v G
  rw [h] at hc
  change n ≤ 7*span G+44 at hc
  have hs := canonical_span v G H n h
  have hp := potential_step (span G)
  have hm := potential_mono hs
  omega

theorem iterate_live_bound (v : Variant) (k n : Nat) (G H : List Nat)
    (h : iterate v k G = .live n H) :
    k ≤ n ∧ span G + 3*k ≤ span H ∧ potential (span G)+6*n ≤ potential (span H) := by
  induction k generalizing n G H with
  | zero => simp [iterate] at h; rcases h with ⟨rfl,rfl⟩; simp
  | succ k ih =>
    rw [iterate] at h
    cases he : canonical v G with
    | halted m => rw [he] at h; contradiction
    | live m J =>
      rw [he] at h
      change addReturn m (iterate v k J) = .live n H at h
      cases hj : iterate v k J with
      | halted t => rw [hj] at h; contradiction
      | live t K =>
        rw [hj] at h
        simp only [addReturn,ReturnResult.live.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        have hp := canonical_positive v G J m he
        have hs := canonical_span v G J m he
        have hpot := canonical_potential v G J m he
        obtain ⟨ht,hk,hc⟩ := ih t J K hj
        exact ⟨by omega,by omega,by omega⟩

theorem iterate_halt_split (v : Variant) (k n : Nat) (G : List Nat)
    (h : iterate v k G = .halted n) :
    ∃ j u H c, j<k ∧ iterate v j G = .live u H ∧
      canonical v H = .halted c ∧ n=u+c := by
  induction k generalizing n G with
  | zero => simp [iterate] at h
  | succ k ih =>
    rw [iterate] at h
    cases he : canonical v G with
    | halted m =>
      rw [he] at h
      have hm : m=n := ReturnResult.halted.inj h
      exact ⟨0,0,G,m,by omega,rfl,he,by omega⟩
    | live m J =>
      rw [he] at h
      change addReturn m (iterate v k J) = .halted n at h
      cases hj : iterate v k J with
      | live t H => rw [hj] at h; contradiction
      | halted t =>
        rw [hj] at h
        have ht : m+t=n := ReturnResult.halted.inj h
        obtain ⟨j,u,H,c,hj',hu,hc,ht'⟩ := ih t J hj
        refine ⟨j+1,m+u,H,c,by omega,?_,hc,by omega⟩
        simp [iterate,he,hu,addReturn]

theorem halted_clock_bound (v : Variant) (k n : Nat) (G : List Nat)
    (h : iterate v k G = .halted n) :
    ∃ j u H c, j<k ∧ iterate v j G = .live u H ∧
      canonical v H = .halted c ∧ n=u+c ∧
      potential (span G)+6*n ≤ potential (span H+3) := by
  obtain ⟨j,u,H,c,hj,hu,hc,hn⟩ := iterate_halt_split v k n G h
  have hp := (iterate_live_bound v j u G H hu).2.2
  have hq := canonical_clock v H
  rw [hc] at hq
  change c ≤ 7*span H+44 at hq
  have hs := potential_step (span H)
  exact ⟨j,u,H,c,hj,hu,hc,hn,by omega⟩

theorem root_potential : potential (span [2,0,2]) = 812 := by decide

#print axioms iterate_sound
#print axioms iterate_live_bound
#print axioms root_iterate_live
#print axioms root_iterate_halt
#print axioms halted_clock_bound
#print axioms root_potential
end BB6Coverage.Agent46GapExt
