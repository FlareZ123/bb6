import RosterMerge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.RosterMerge
open BB6.Coverage
def table (rows : List Nat) : SimpleMachine :=
  fun q b => decodeInstruction (Fin.ofNat 25 ((rows[2*q.val+b.toNat]?).getD 0))
def perm (p : List Nat) (q : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (p[q.val]?.getD 0)
/-- Standard six-row notation, interpreted with the final halt attempt counted. -/
def parseCodes : List Char → List Nat
  | w::d::q::xs =>
      (if w = '-' then 0 else
        1 + 12 * (if w = '1' then 1 else 0) +
        6 * (if d = 'R' then 1 else 0) + (q.toNat - 'A'.toNat)) :: parseCodes xs
  | _ => []
def literal (s : String) : SimpleMachine :=
  table (parseCodes (s.toList.filter (· != '_')))
def fastRun (m : SimpleMachine) : Nat → Option RelCfg → Option RelCfg
  | 0,c => c
  | n+1,c => fastRun m n (c.bind (step m))
theorem fastRun_eq (m : SimpleMachine) (n : Nat) (c : Option RelCfg) :
    fastRun m n c = runR m n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [fastRun,ih]
    have h := runR_add m 1 n c
    rw [show 1+n=n+1 by omega] at h
    exact h.symm
structure Witness where
  first : String
  second : String
  canon : List Nat
  f₁ : List Nat
  f₂ : List Nat
  flip₁ : Bool
  flip₂ : Bool
  a : Nat
  b : Nat
  deriving Repr
def wrun₁ (w : Witness) : Option RelCfg :=
  fastRun (table w.canon) w.a (some (root (perm w.f₁ 0)))
def wrun₂ (w : Witness) : Option RelCfg :=
  fastRun (table w.canon) w.b (some (root (perm w.f₂ 0)))
def Valid (w : Witness) : Prop :=
  conjugates (literal w.first) (table w.canon) (perm w.f₁) w.flip₁ ∧
  conjugates (literal w.second) (table w.canon) (perm w.f₂) w.flip₂ ∧
  wrun₁ w = wrun₂ w ∧ (wrun₁ w).isSome = true
instance (w : Witness) : Decidable (Valid w) := by
  unfold Valid conjugates
  infer_instance
theorem valid_clock (w : Witness) (h : Valid w) (n : Nat) :
    HaltsAt (tick (literal w.first)) (w.a+n) ↔
      HaltsAt (tick (literal w.second)) (w.b+n) := by
  rcases h with ⟨hc₁,hc₂,he,hl⟩
  cases hz : wrun₁ w with
  | none => simp [hz] at hl
  | some z =>
    have h₁ : runR (table w.canon) w.a (some (root (perm w.f₁ 0))) = some z := by
      simpa [wrun₁,fastRun_eq] using hz
    have h₂ : runR (table w.canon) w.b (some (root (perm w.f₂ 0))) = some z := by
      rw [hz] at he
      simpa [wrun₂,fastRun_eq] using he.symm
    exact merge_halt _ _ _ _ _ _ _ hc₁ hc₂ _ _ z h₁ h₂ n
theorem valid_offset (w : Witness) (h : Valid w) (n : Nat)
    (hn : HaltsAt (tick (literal w.first)) n) :
    ∃ k, HaltsAt (tick (literal w.second)) k ∧
      (k : Int) - n = (w.b : Int) - w.a := by
  rcases h with ⟨hc₁,hc₂,he,hl⟩
  cases hz : wrun₁ w with
  | none => simp [hz] at hl
  | some z =>
    have h₁ : runR (table w.canon) w.a (some (root (perm w.f₁ 0))) = some z := by
      simpa [wrun₁,fastRun_eq] using hz
    have h₂ : runR (table w.canon) w.b (some (root (perm w.f₂ 0))) = some z := by
      rw [hz] at he
      simpa [wrun₂,fastRun_eq] using he.symm
    exact merge_dominates _ _ _ _ _ _ _ hc₁ hc₂ _ _ z h₁ h₂ _ hn
def Witness.reverse (w : Witness) : Witness :=
  ⟨w.second,w.first,w.canon,w.f₂,w.f₁,w.flip₂,w.flip₁,w.b,w.a⟩
theorem reverse_valid (w : Witness) (h : Valid w) : Valid w.reverse := by
  rcases h with ⟨hc₁,hc₂,he,hl⟩
  exact ⟨hc₂,hc₁,he.symm,by rw [show wrun₁ w.reverse = wrun₂ w from rfl,← he]; exact hl⟩
def Bounded (s : String) (B delay : Nat) : Prop :=
  ∀ n, HaltsAt (tick (literal s)) n → n+delay≤B
theorem valid_bound (w : Witness) (h : Valid w) (B d₁ d₂ : Nat)
    (hle : w.a+d₁≤w.b+d₂) (hb : Bounded w.second B d₂) :
    Bounded w.first B d₁ := by
  intro n hn
  obtain ⟨k,hk,he⟩ := valid_offset w h n hn
  have hb' := hb k hk
  omega
def f321Witness : Witness :=
  ⟨"1RB0RD_1RC1RF_1LD---_1LE1RA_0LF0LB_0LA0RC",
   "1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD",
   [2,3,4,11,23,20,21,12,18,0,13,22],
   [3,2,4,5,0,1],[4,5,0,1,3,2],false,true,157,128⟩
theorem f321Valid : Valid f321Witness := by decide
theorem f321Exact (n : Nat) :
    HaltsAt (tick (literal f321Witness.first)) (157+n) ↔
      HaltsAt (tick (literal f321Witness.second)) (128+n) :=
  valid_clock f321Witness f321Valid n
#print axioms valid_clock
#print axioms valid_bound
#print axioms f321Exact
end BB6.RosterMerge
