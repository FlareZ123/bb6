import Raw55OLF1LE990Scan
import Raw45PadZipper

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9OLF990Gap
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent24Raw45Pad
open BB6.Agent9Raw55OLF1LE990 (table B rep_add erase)

/-- A left symbol 0 is one zero; m+1 is a run of m+1 ones
followed by its own zero separator. Symbols are nearest first. -/
def lbits : List Nat → List Bool
  | [] => []
  | 0::L => false::lbits L
  | (m+1)::L => rep [true] (m+1)++false::lbits L

/-- A right symbol g is g zeros followed by a one. Trailing
implicit blanks are represented by the empty list. -/
def rbits : List Nat → List Bool
  | [] => []
  | g::R => rep [false] g++true::rbits R

inductive Cfg where
  | e (L R : List Nat)
  | s (L : List Nat) (n : Nat) (R : List Nat)
  | p (L R : List Nat)
  deriving DecidableEq, Repr

def phys : Cfg → Z0
  | .e L R => ⟨4,false::lbits L,rbits R⟩
  | .s L n R => B (rep [true] n++false::lbits L) (rbits R)
  | .p L R => ⟨4,lbits L,true::rbits R⟩

/-- Abstract scan/cap/erase rules. The only omitted scan pattern is
s(L,n,1::0::R), which reaches the missing A1 transition. -/
inductive Edge : Cfg → Nat → Cfg → Prop where
  | begin (L R) : Edge (.e L R) 1 (.s L 0 R)
  | one (L n R) : Edge (.s L n (0::R)) 1 (.s L (n+1) R)
  | packet (L n g R) :
      Edge (.s L n (1::(g+1)::R)) 3 (.s L (n+3) (g::R))
  | packetEnd (L n) : Edge (.s L n [1]) 3 (.s L (n+3) [])
  | capOneZero (L n g R) :
      Edge (.s L n (2::(g+1)::R)) 3 (.e (0::0::(n+1)::L) (g::R))
  | capOneZeroEnd (L n) :
      Edge (.s L n [2]) 3 (.e (0::0::(n+1)::L) [])
  | capOneOne (L n g R) :
      Edge (.s L n (2::0::g::R)) 5 (.e ((n+1)::L) (0::(g+1)::R))
  | capOneOneEnd (L n) :
      Edge (.s L n [2,0]) 5 (.e ((n+1)::L) [0])
  | capZero0 (L g R) :
      Edge (.s L 0 ((g+3)::R)) 7 (.e L (0::1::g::R))
  | capZero0End (L) :
      Edge (.s L 0 []) 7 (.e L [0,1])
  | capZeroPos (L n g R) :
      Edge (.s L (n+1) ((g+3)::R)) (n+9) (.p L ((n+1)::1::g::R))
  | capZeroPosEnd (L n) :
      Edge (.s L (n+1) []) (n+9) (.p L [n+1,1])
  | popZero (L R) : Edge (.p (0::L) R) 0 (.e L (0::R))
  | popBlank (R) : Edge (.p [] R) 0 (.e [] (0::R))
  | popRun (L n R) : Edge (.p ((n+1)::L) R) (n+2) (.p L ((n+1)::R))

def Bad : Cfg → Prop
  | .s _ _ (1::0::_) => True
  | _ => False

theorem bad_or_step (c : Cfg) : Bad c ∨ ∃ k c', Edge c k c' := by
  cases c with
  | e L R => exact Or.inr ⟨1,_,Edge.begin L R⟩
  | p L R =>
    cases L with
    | nil => exact Or.inr ⟨0,_,Edge.popBlank R⟩
    | cons a L =>
      cases a with
      | zero => exact Or.inr ⟨0,_,Edge.popZero L R⟩
      | succ n => exact Or.inr ⟨n+2,_,Edge.popRun L n R⟩
  | s L n R =>
    cases R with
    | nil =>
      cases n with
      | zero => exact Or.inr ⟨7,_,Edge.capZero0End L⟩
      | succ n => exact Or.inr ⟨n+9,_,Edge.capZeroPosEnd L n⟩
    | cons a R =>
      cases a with
      | zero => exact Or.inr ⟨1,_,Edge.one L n R⟩
      | succ a =>
        cases a with
        | zero =>
          cases R with
          | nil => exact Or.inr ⟨3,_,Edge.packetEnd L n⟩
          | cons b R =>
            cases b with
            | zero => exact Or.inl trivial
            | succ g => exact Or.inr ⟨3,_,Edge.packet L n g R⟩
        | succ a =>
          cases a with
          | zero =>
            cases R with
            | nil => exact Or.inr ⟨3,_,Edge.capOneZeroEnd L n⟩
            | cons b R =>
              cases b with
              | zero =>
                cases R with
                | nil => exact Or.inr ⟨5,_,Edge.capOneOneEnd L n⟩
                | cons g R => exact Or.inr ⟨5,_,Edge.capOneOne L n g R⟩
              | succ g => exact Or.inr ⟨3,_,Edge.capOneZero L n g R⟩
          | succ g =>
            cases n with
            | zero => exact Or.inr ⟨7,_,Edge.capZero0 L g R⟩
            | succ n => exact Or.inr ⟨n+9,_,Edge.capZeroPos L n g R⟩

/-- Removing the last explicit left bit and reaching the implicit
blank is handled with the same zero-padded tape equivalence. -/
theorem erase_any (k : Nat) (L R : List Bool) :
    Reach table (k+2) ⟨4,true::(rep [true] k++false::L),R⟩
      ⟨4,L,true::(rep [false] (k+1)++R)⟩ := by
  cases L with
  | cons v L => exact exactReach (erase k v L R)
  | nil =>
    have h := exactReach (erase k false [] R)
    apply outCongr (inCongr h ?_) ?_
    · exact ⟨rfl,sideCons rfl (sideAppend (rep [true] k) (sideCons rfl (sideSymm zeroEq))),sideRefl _⟩
    · exact ⟨rfl,sideSymm zeroEq,sideRefl _⟩

theorem B_same (L : List Bool) {R R' : List Bool} (h : SideEq R R') :
    Same (B L R) (B L R') :=
  ⟨rfl,sideCons (sideHead h) (sideRefl L),sideTail h⟩

theorem sideZeros (n : Nat) : SideEq [] (rep [false] n) := by
  induction n with
  | zero => exact sideRefl []
  | succ n ih =>
    exact sideTrans zeroEq (sideCons rfl ih)

theorem one_bits (n : Nat) (L R : List Bool) :
    run0 table 1 (B (rep [true] n++false::L) (true::R)) =
      some (B (rep [true] (n+1)++false::L) R) := by
  rfl

theorem packet_bits (n : Nat) (L R : List Bool) :
    run0 table 3 (B (rep [true] n++false::L) (false::true::false::R)) =
      some (B (rep [true] (n+3)++false::L) R) := by
  rfl

theorem cap10_bits (n : Nat) (L R : List Bool) :
    run0 table 3 (B (rep [true] n++false::L) (false::false::true::false::R)) =
      some ⟨4,false::false::false::(rep [true] (n+1)++false::L),R⟩ := by
  rfl

theorem cap11_bits (n : Nat) (L R : List Bool) :
    run0 table 5 (B (rep [true] n++false::L) (false::false::true::true::R)) =
      some ⟨4,false::(rep [true] (n+1)++false::L),true::false::R⟩ := by
  rfl

theorem cap0_bits (L R : List Bool) :
    run0 table 7 (B (false::L) (false::false::false::R)) =
      some ⟨4,false::L,true::false::true::R⟩ := by rfl

theorem capPos_bits (n : Nat) (L R : List Bool) :
    Reach table (n+9)
      (B (rep [true] (n+1)++false::L) (false::false::false::R))
      ⟨4,L,true::(rep [false] (n+1)++true::false::true::R)⟩ := by
  have h1 : run0 table 7
      (B (rep [true] (n+1)++false::L) (false::false::false::R)) =
      some ⟨4,true::(rep [true] n++false::L),true::false::true::R⟩ := by rfl
  have h2 := erase_any n L (true::false::true::R)
  have h := joinR (exactReach h1) h2
  rw [show n+9=7+(n+2) by omega]
  exact h

theorem rbits_succ (g : Nat) (R : List Nat) :
    rbits ((g+1)::R) = false::rbits (g::R) := by rfl

theorem rbits_three (g : Nat) (R : List Nat) :
    rbits ((g+3)::R) = false::false::false::rbits (g::R) := by rfl

/-- Each symbolic transition is an authentic padded primitive computation,
with its displayed exact clock. No bound on a list or count is used. -/
theorem sound {c d : Cfg} {k : Nat} (h : Edge c k d) :
    Reach table k (phys c) (phys d) := by
  cases h with
  | begin L R => exact exactReach rfl
  | one L n R => exact exactReach (one_bits n (lbits L) (rbits R))
  | packet L n g R => exact exactReach (packet_bits n (lbits L) (rbits (g::R)))
  | packetEnd L n =>
    have h := exactReach (packet_bits n (lbits L) [])
    exact inCongr h (B_same _ (sideSymm (padFalse [false,true])))
  | capOneZero L n g R => exact exactReach (cap10_bits n (lbits L) (rbits (g::R)))
  | capOneZeroEnd L n =>
    have h := exactReach (cap10_bits n (lbits L) [])
    exact inCongr h (B_same _ (sideSymm (padFalse [false,false,true])))
  | capOneOne L n g R => exact exactReach (cap11_bits n (lbits L) (rbits (g::R)))
  | capOneOneEnd L n =>
    have h := exactReach (cap11_bits n (lbits L) [])
    exact outCongr h ⟨rfl,sideRefl _,sideSymm (padFalse [true])⟩
  | capZero0 L g R => exact exactReach (cap0_bits (lbits L) (rbits (g::R)))
  | capZero0End L =>
    have h := exactReach (cap0_bits (lbits L) [])
    exact inCongr h (B_same _ (sideSymm (sideZeros 3)))
  | capZeroPos L n g R => exact capPos_bits n (lbits L) (rbits (g::R))
  | capZeroPosEnd L n =>
    have h := capPos_bits n (lbits L) []
    exact inCongr h (B_same _ (sideSymm (sideZeros 3)))
  | popZero L R => exact exactReach rfl
  | popBlank R => exact outCongr (reachRefl table _) ⟨rfl,zeroEq,sideRefl _⟩
  | popRun L n R => exact erase_any n (lbits L) (true::rbits R)

/-- An unsafe abstract scan genuinely reaches A1 after two primitive
moves from the represented B scan state. -/
theorem bad_sound (L : List Nat) (n : Nat) (R : List Nat) :
    run0 table 2 (phys (.s L n (1::0::R))) =
      some ⟨0,true::true::true::(rep [true] n++false::lbits L),rbits R⟩ := by rfl

/-- First genuine E/0 section with an empty left ray up to padding. -/
def seed : Cfg := .e [] [0,1,1]
theorem entry : Reach table 10 ⟨0,[],[]⟩ (phys seed) := by
  refine ⟨⟨4,[],[true,false,true,false,true]⟩,rfl,?_⟩
  exact ⟨rfl,zeroEq,sideRefl _⟩

/-- Zero-cost edges are only a marker change from pop to entry.
Hence every pair of consecutive edges has positive total cost. -/
theorem two_positive {a b c : Cfg} {j k : Nat}
    (h : Edge a j b) (g : Edge b k c) : 0 < j+k := by
  cases h <;> try omega
  · cases g <;> omega
  · cases g <;> omega

/-- The gap machine is a complete decision interface: a safe inductive
invariant gives arbitrarily long genuine primitive executions. -/
theorem progress (I : Cfg → Prop)
    (safe : ∀ c, I c → ¬ Bad c)
    (closed : ∀ {c d k}, I c → Edge c k d → I d)
    (c : Cfg) (hc : I c) :
    ∃ d k, I d ∧ 0 < k ∧ Reach table k (phys c) (phys d) := by
  rcases bad_or_step c with h | ⟨j,b,h⟩
  · exact False.elim (safe c hc h)
  have hb := closed hc h
  rcases bad_or_step b with g | ⟨k,d,g⟩
  · exact False.elim (safe b hb g)
  exact ⟨d,j+k,closed hb g,two_positive h g,joinR (sound h) (sound g)⟩

theorem arbitrary (I : Cfg → Prop)
    (init : I seed) (safe : ∀ c, I c → ¬ Bad c)
    (closed : ∀ {c d k}, I c → Edge c k d → I d)
    (n : Nat) :
    ∃ t c, n ≤ t ∧ I c ∧ Reach table t ⟨0,[],[]⟩ (phys c) := by
  induction n with
  | zero => exact ⟨10,seed,by omega,init,entry⟩
  | succ n ih =>
    obtain ⟨t,c,ht,hc,hr⟩ := ih
    obtain ⟨d,k,hd,hk,hs⟩ := progress I safe closed c hc
    exact ⟨t+k,d,by omega,hd,joinR hr hs⟩

/-- The only remaining obligation is a safe inductive invariant of the
integer-list rules. A certificate discharges every completion at once. -/
theorem never_of_invariant (I : Cfg → Prop)
    (init : I seed) (safe : ∀ c, I c → ¬ Bad c)
    (closed : ∀ {c d k}, I c → Edge c k d → I d)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have advance (c : {x : Cfg // I x}) :
      ∃ d : {x : Cfg // I x}, ∃ k, 0 < k ∧ Reach table k (phys c.val) (phys d.val) := by
    obtain ⟨d,k,hd,hk,hs⟩ := progress I safe closed c.val c.property
    exact ⟨⟨d,hd⟩,k,hk,hs⟩
  let next (c : {x : Cfg // I x}) := Classical.choose (advance c)
  let clock (c : {x : Cfg // I x}) := Classical.choose (Classical.choose_spec (advance c))
  let family : Nat → {x : Cfg // I x} := Nat.rec ⟨seed,init⟩ (fun _ c => next c)
  have spec (c : {x : Cfg // I x}) :
      0 < clock c ∧ Reach table (clock c) (phys c.val) (phys (next c).val) :=
    Classical.choose_spec (Classical.choose_spec (advance c))
  exact BB6.Agent24Raw45Pad.never_of_growth table (fun n => phys (family n).val)
    10 (fun n => clock (family n)) entry
    (fun n => (spec (family n)).1) (fun n => (spec (family n)).2) m hm

#print axioms arbitrary
#print axioms bad_or_step
#print axioms sound
#print axioms bad_sound
#print axioms entry
#print axioms two_positive
#print axioms never_of_invariant
end BB6.Agent9OLF990Gap
