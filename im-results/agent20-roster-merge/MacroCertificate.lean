import MacroPotential

namespace BB6.RosterMacro
open BB6.Coverage
open BB6.RosterMerge (RelCfg literal root runR fastRun fastRun_eq Bounded)

/-- One potential and one encoded pair of positive lengths per local word. -/
structure CertRow where
  potential : Nat
  costs : List Nat
  deriving Repr

structure Certificate where
  first : String
  second : String
  flip₁ : Bool
  flip₂ : Bool
  a : Nat
  b : Nat
  radius : Nat
  limit : Nat
  rows : List (Option CertRow)
  deriving Repr

def row (c : Certificate) (q p : Fin 6) : Option CertRow :=
  (c.rows[6*q.val+p.val]?).getD none

def relation (c : Certificate) : Rel := fun q p => (row c q p).isSome

def potential (c : Certificate) : Potential :=
  fun q p => ((row c q p).map (·.potential)).getD 0

def mask : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*mask bs

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [false::w,true::w]

theorem mem_words (w : List Bool) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons b bs ih =>
    simp only [List.length_cons,words,List.mem_flatMap]
    exact ⟨bs,ih,by cases b <;> simp⟩

def firstMachine (c : Certificate) : SimpleMachine := reflected (literal c.first) c.flip₁
def secondMachine (c : Certificate) : SimpleMachine := reflected (literal c.second) c.flip₂

def code (c : Certificate) (q p : Fin 6) (w : List Bool) : Nat :=
  ((row c q p).map fun r => (r.costs[mask w]?).getD 0).getD 0

def RuleCheck (c : Certificate) (q p : Fin 6) (w : List Bool) : Prop :=
  let a := code c q p w / 32
  let b := code c q p w % 32
  0<a ∧ 0<b ∧ a≤c.limit ∧ b≤c.limit ∧
    PotentialOutcome (firstMachine c) (secondMachine c) (relation c) (potential c) c.radius q p w a b

instance (c : Certificate) (q p : Fin 6) (w : List Bool) : Decidable (RuleCheck c q p w) := by
  unfold RuleCheck
  infer_instance

def RulesCheck (c : Certificate) : Prop :=
  ∀ q p : Fin 6, relation c q p=true → ∀ w ∈ words (2*c.radius+1), RuleCheck c q p w

instance (c : Certificate) : Decidable (RulesCheck c) := by
  unfold RulesCheck
  infer_instance

theorem checked_rules (c : Certificate) (h : RulesCheck c) :
    PotentialRules (firstMachine c) (secondMachine c) (relation c) (potential c) c.radius c.limit := by
  intro q p hr w hw
  have hm := mem_words w
  rw [hw] at hm
  exact ⟨code c q p w / 32,code c q p w % 32,h q p hr w hm⟩

def prefix₁ (c : Certificate) : Option RelCfg :=
  fastRun (firstMachine c) c.a (some (root 0))
def prefix₂ (c : Certificate) : Option RelCfg :=
  fastRun (secondMachine c) c.b (some (root 0))

def RootCheck (c : Certificate) (d₁ d₂ : Nat) : Prop :=
  match prefix₁ c,prefix₂ c with
  | some x,some y => x.l=y.l ∧ x.r=y.r ∧ relation c x.q y.q=true ∧
      c.a+d₁+potential c x.q y.q≤c.b+d₂
  | _,_ => False

instance (c : Certificate) (d₁ d₂ : Nat) : Decidable (RootCheck c d₁ d₂) := by
  unfold RootCheck
  split <;> infer_instance

theorem certificate_bound (c : Certificate) (h : RulesCheck c) (B d₁ d₂ : Nat)
    (hroot : RootCheck c d₁ d₂) (hb : Bounded c.second B d₂) :
    Bounded c.first B d₁ := by
  unfold RootCheck at hroot
  cases hx : prefix₁ c <;> cases hy : prefix₂ c <;> simp [hx,hy] at hroot
  case some.some x y =>
    have hx' : runR (firstMachine c) c.a (some (root 0))=some x := by
      simpa [prefix₁,fastRun_eq] using hx
    have hy' : runR (secondMachine c) c.b (some (root 0))=some y := by
      simpa [prefix₂,fastRun_eq] using hy
    rcases hroot with ⟨hl,hr,hR,hoff⟩
    intro n hn
    obtain ⟨k,hk,hcost⟩ := root_potential_clock (literal c.first) (literal c.second)
      c.flip₁ c.flip₂ (relation c) (potential c) c.radius c.limit (checked_rules c h)
      c.a c.b x y hx' hy' hl hr hR n hn
    have hkb := hb k hk
    omega

#print axioms checked_rules
#print axioms certificate_bound
end BB6.RosterMacro
