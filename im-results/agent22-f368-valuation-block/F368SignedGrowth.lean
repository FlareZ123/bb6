import F368GrammarRise
namespace F368.Grammar.SignedGrowth
open Rise (Out)
set_option maxHeartbeats 6000000

def wt : Tok → Int
  | .u | .v => 5
  | .capB => 3
  | .c => 1
  | .b => -4

def W : List Tok → Int
  | [] => 0
  | x::w => wt x + W w

def gain : Scan → Int
  | .D => 3
  | .P => 8
  | .E => 3
  | .M k => 5*(k:Int)+11

theorem W_vs (n : Nat) (w : List Tok) : W (List.replicate n Tok.v ++ w) = 5*(n:Int)+W w := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,W,wt,ih] <;> omega

theorem addFour_min (w : List Tok) (hb : bLead w = true) : W w+3 ≤ W (addFour w) := by
  induction w with
  | nil => simp [bLead] at hb
  | cons x w ih =>
    cases x <;> simp [bLead,addFour,W,wt] at hb ⊢ <;> try omega
    have h := ih hb
    omega

theorem out_gain (h : Out p w g) : W w + gain p ≤ W g := by
  induction h <;> simp [W,wt,gain,W_vs] at * <;> try omega
  case pC w h g he hd hb ihe ihd =>
    have ha := addFour_min g hb
    omega

def Q (w : List Tok) : Prop := ∀ g, Out .D w g → W w+5 ≤ W g
def Strong (w : List Tok) : Prop := Q w ∧ ∀ g, Out .P w g → W w+10 ≤ W g

theorem strong_u {w : List Tok} : Strong (.u::w) ↔ Strong w := by
  constructor
  · intro h
    constructor
    · intro g hg
      have hh := h.1 _ (Out.dU hg)
      simp [W,wt] at hh
      omega
    · intro g hg
      have hh := h.2 _ (Out.pU hg)
      simp [W,wt] at hh
      omega
  · intro h
    constructor
    · intro g hg
      cases hg with
      | dU he => have hh := h.1 _ he; simp [W,wt]; omega
    · intro g hg
      cases hg with
      | pU he => have hh := h.2 _ he; simp [W,wt]; omega

theorem strong_v {w : List Tok} : Strong (.v::w) ↔ Strong w := by
  constructor
  · intro h
    constructor
    · intro g hg
      have hh := h.2 _ (Out.pV hg)
      simp [W,wt] at hh
      omega
    · intro g hg
      have hh := h.1 _ (Out.dV hg)
      simp [W,wt] at hh
      omega
  · intro h
    constructor
    · intro g hg
      cases hg with
      | dV he => have hh := h.2 _ he; simp [W,wt]; omega
    · intro g hg
      cases hg with
      | pV he => have hh := h.1 _ he; simp [W,wt]; omega

theorem strong_B {w : List Tok} (hq : Q w) : Strong (.capB::w) := by
  constructor
  · intro g hg
    cases hg with
    | dB he => have h := out_gain he; simp [gain,W,wt] at h ⊢; omega
  · intro g hg
    cases hg with
    | pB he => have h := hq _ he; simp [W,wt]; omega

theorem strong_b {w : List Tok} (hq : Q w) : Strong (.b::w) := by
  constructor
  · intro g hg
    cases hg
    simp [W,wt] <;> omega
  · intro g hg
    cases hg with
    | pb he => have h := hq _ he; simp [W,wt]; omega

theorem Q_of_strong_B {w : List Tok} (h : Strong (.capB::w)) : Q w := by
  intro g hg
  have hh := h.2 _ (Out.pB hg)
  simp [W,wt] at hh
  omega

theorem Q_nil : Q [] := by
  intro g hg
  cases hg
  decide

theorem addFour_strong {w : List Tok} (hb : bLead w = true) (hs : Strong w)
    (he : W (addFour w) = W w+3) : Strong (addFour w) := by
  induction w with
  | nil => simp [bLead] at hb
  | cons x w ih =>
    cases x with
    | u =>
      apply strong_u.mpr
      apply ih hb (strong_u.mp hs)
      simp [addFour,W,wt] at he
      omega
    | v => exact strong_u.mpr (strong_B (strong_v.mp hs).1)
    | capB => exact strong_u.mpr (strong_u.mpr (strong_b (Q_of_strong_B hs)))
    | c => simp [bLead] at hb
    | b => simp [addFour,W,wt] at he <;> omega

def DeficitClaim (p : Scan) (w g : List Tok) : Prop :=
  match p with
  | .D | .P => W g = W w+gain p → Strong g
  | _ => True

theorem deficit_protect (h : Out p w g) : DeficitClaim p w g := by
  induction h with
  | dZ => simp [DeficitClaim,gain,W,wt]
  | dU h ih =>
    intro he
    apply strong_v.mpr
    apply ih
    simp [W,wt] at he
    simp [gain] at *
    omega
  | dV h ih =>
    intro he
    apply ih
    simp [W,wt,gain] at he ⊢
    omega
  | dB h _ =>
    intro he
    have hh := out_gain h
    simp [W,wt,gain] at he hh
    omega
  | dC => simp [DeficitClaim,gain,W,wt] <;> omega
  | db => simp [DeficitClaim,gain,W,wt] <;> omega
  | eZ | eU | eV | eB | eC | eb => trivial
  | pZ =>
    intro _
    exact strong_u.mpr (strong_B Q_nil)
  | pU h ih =>
    intro he
    apply strong_u.mpr
    apply ih
    simp [W,wt,gain] at he ⊢
    omega
  | pV h ih =>
    intro he
    apply strong_u.mpr
    apply strong_v.mpr
    apply ih
    simp [W,wt,gain] at he ⊢
    omega
  | pB h ih =>
    intro he
    apply strong_u.mpr
    apply strong_B
    have hh := ih (by simp [W,wt,gain] at he ⊢; omega)
    exact hh.1
  | pb h ih =>
    intro he
    apply strong_u.mpr
    apply strong_b
    have hh := ih (by simp [W,wt,gain] at he ⊢; omega)
    exact hh.1
  | pC he hd hb _ ihd =>
    intro hmin
    have h1 := out_gain he
    have h2 := out_gain hd
    have h3 := addFour_min _ hb
    simp [W,wt,gain] at hmin h1 h2
    exact addFour_strong hb (ihd (by simp [gain]; omega)) (by omega)
  | mZ | mU | mV | mB | mb => trivial

/-- A deficit of one unit must be repaid on the very next successful D. -/
theorem D_deficit_repaid (h1 : Out .D w g) (h2 : Out .D g t)
    (hmin : W g = W w+3) : W w+8 ≤ W t := by
  have hs := deficit_protect h1 hmin
  have hc := hs.1 _ h2
  omega

inductive DChain : Nat → List Tok → List Tok → Prop where
  | nil (w : List Tok) : DChain 0 w w
  | snoc {n : Nat} {w g t : List Tok} : DChain n w g → Out .D g t → DChain (n+1) w t

theorem chain_credit (h : DChain n w g) :
    W w + 4*(n:Int) ≤ W g ∨ (W g+1 = W w+4*(n:Int) ∧ Strong g) := by
  induction h with
  | nil => simp
  | @snoc n w g t hp hd ih =>
    have hmin := out_gain hd
    simp [gain] at hmin
    rcases ih with hi | ⟨he,hs⟩
    · by_cases hfull : W w+4*((n+1:Nat):Int) ≤ W t
      · exact Or.inl hfull
      · right
        have he : W t = W g+3 := by omega
        exact ⟨by omega,deficit_protect hd he⟩
    · have hh := hs.1 _ hd
      left
      omega

theorem chain_bound (h : DChain n w g) : W w+4*(n:Int) ≤ W g+1 := by
  rcases chain_credit h with h | ⟨h,_⟩ <;> omega

theorem chain_append {n m : Nat} {w g t : List Tok} (h : DChain n w g) (h' : DChain m g t) :
    DChain (n+m) w t := by
  induction h' with
  | nil => simpa using h
  | snoc hp hd ih => exact DChain.snoc (ih h) hd

/-- AA starts with a surplus of one. Every successful root path therefore
    achieves at least four units per return, even outside the capped graph. -/
theorem root_bound (h : DChain n [] g) : 4*(n:Int) ≤ W g := by
  have first : ∀ {n w g}, DChain (n+1) w g → ∃ t, Out .D w t ∧ DChain n t g := by
    intro n w g h
    induction n generalizing g with
    | zero =>
      cases h with
      | snoc hp hd => cases hp; exact ⟨_,hd,DChain.nil _⟩
    | succ n ih =>
      cases h with
      | snoc hp hd =>
        obtain ⟨t,ht,ht'⟩ := ih hp
        exact ⟨t,ht,DChain.snoc ht' hd⟩
  cases n with
  | zero => cases h; decide
  | succ n =>
    obtain ⟨t,ht,hr⟩ := first h
    cases ht
    have h := chain_bound hr
    simp [W,wt] at h
    omega

/-- If the last successful full return has gain at least four, it cannot
    leave an unpaid deficit. This applies in particular to every clean step. -/
theorem chain_last_clean (h : DChain n w g) (hd : Out .D g t)
    (hc : W g+4 ≤ W t) : W w+4*((n+1:Nat):Int) ≤ W t := by
  rcases chain_credit h with hi | ⟨he,hs⟩
  · omega
  · have h := hs.1 _ hd
    omega

#print axioms out_gain
#print axioms deficit_protect
#print axioms root_bound
#print axioms chain_last_clean
end F368.Grammar.SignedGrowth
