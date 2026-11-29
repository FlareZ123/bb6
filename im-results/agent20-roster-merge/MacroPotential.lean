import MacroWindow

namespace BB6.RosterMacro
open BB6.Coverage
open BB6.RosterMerge (RelCfg get agrees OptionAgrees conjugates transform runR root RHalt source_halt_iff fastRun fastRun_eq)

abbrev Potential := Fin 6 → Fin 6 → Nat

/-- A live macro pays its cost difference by a decrease in a finite
    state-pair potential. The terminal macro has no successor credit. -/
def PotentialOutcome (m t : SimpleMachine) (R : Rel) (P : Potential) (radius : Nat)
    (q p : Fin 6) (word : List Bool) (a b : Nat) : Prop :=
  match winRun m a ⟨q,radius,word⟩, winRun t b ⟨p,radius,word⟩ with
  | some none,some none => a ≤ b + P q p
  | some (some x),some (some y) =>
    x.h=y.h ∧ x.cells=y.cells ∧ R x.q y.q=true ∧ a+P x.q y.q≤b+P q p
  | _,_ => False

instance (m t : SimpleMachine) (R : Rel) (P : Potential) (radius : Nat)
    (q p : Fin 6) (word : List Bool) (a b : Nat) :
    Decidable (PotentialOutcome m t R P radius q p word a b) := by
  unfold PotentialOutcome
  split <;> infer_instance

def PotentialRules (m t : SimpleMachine) (R : Rel) (P : Potential) (radius limit : Nat) : Prop :=
  ∀ q p, R q p=true → ∀ word : List Bool, word.length=2*radius+1 →
  ∃ a b, 0<a ∧ 0<b ∧ a≤limit ∧ b≤limit ∧
    PotentialOutcome m t R P radius q p word a b

theorem potential_step (m t : SimpleMachine) (R : Rel) (P : Potential) (radius limit : Nat)
    (rules : PotentialRules m t R P radius limit) (c d : Config) (h : Related R c d) :
    ∃ a b, 0<a ∧ 0<b ∧
      ((Halt m (some c) a ∧ Halt t (some d) b ∧ a≤b+P c.state d.state) ∨
       ∃ x y, Run m a (some c)=some x ∧ Run t b (some d)=some y ∧
        Related R x y ∧ a+P x.state y.state≤b+P c.state d.state) := by
  rcases c with ⟨q,hc,tape⟩
  rcases d with ⟨p,hd,tape'⟩
  rcases h with ⟨hh,ht,hr⟩
  dsimp at hh ht hr
  subst hd
  subst tape'
  let base := hc-(radius:Int)
  let word := windowOf tape base (2*radius+1)
  have len : word.length=2*radius+1 := window_length _ _ _
  obtain ⟨a,b,ha,hb,_,_,hlocal⟩:=rules q p hr word len
  refine ⟨a,b,ha,hb,?_⟩
  have e₁ : lift base tape ⟨q,radius,word⟩ = ⟨q,hc,tape⟩ := by
    unfold word
    rw [lift_window]
    congr 1 <;> simp [base]
  have e₂ : lift base tape ⟨p,radius,word⟩ = ⟨p,hc,tape⟩ := by
    unfold word
    rw [lift_window]
    congr 1 <;> simp [base]
  unfold PotentialOutcome at hlocal
  cases hx : winRun m a ⟨q,radius,word⟩ <;>
    cases hy : winRun t b ⟨p,radius,word⟩ <;> simp [hx,hy] at hlocal
  case some.some ox oy =>
    cases ox <;> cases oy <;> simp at hlocal
    case none.none =>
      left
      exact ⟨e₁ ▸ winRun_halt m _ a hx base tape,e₂ ▸ winRun_halt t _ b hy base tape,hlocal⟩
    case some.some x y =>
      right
      refine ⟨lift base tape x,lift base tape y,?_,?_,?_,?_⟩
      · simpa [e₁] using winRun_sound m _ a (some x) hx base tape
      · simpa [e₂] using winRun_sound t _ b (some y) hy base tape
      · rcases hlocal with ⟨hh,ht,hr,_⟩
        exact ⟨by simp [lift,hh],by simp [lift,ht],hr⟩
      · exact hlocal.2.2.2

/-- Additive, all-time domination of the first primitive clock, conditional
    solely on the finite local potential inequalities. -/
theorem potential_halt_transport (m t : SimpleMachine) (R : Rel) (P : Potential)
    (radius limit : Nat) (rules : PotentialRules m t R P radius limit)
    (n : Nat) (c d : Config) (h : Related R c d) (hn : Halt m (some c) n) :
    ∃ k, Halt t (some d) k ∧ n≤k+P c.state d.state := by
  induction n using Nat.strongRecOn generalizing c d with
  | ind n ih =>
    obtain ⟨a,b,ha,hb,he⟩:=potential_step m t R P radius limit rules c d h
    rcases he with ⟨h₁,h₂,hcost⟩|⟨x,y,hx,hy,hr,hcost⟩
    · have hn' := halt_unique m (some c) n a hn h₁
      exact ⟨b,h₂,hn' ▸ hcost⟩
    · have hlt := halt_later m (some c) n a x hn hx
      have hsum : n=a+(n-a) := by omega
      have ht : Halt m (some x) (n-a) := (halt_after m _ a x hx _).mp (hsum ▸ hn)
      obtain ⟨k,hk,hkcost⟩:=ih (n-a) (by omega) x y hr ht
      refine ⟨b+k,(halt_after t _ b y hy k).mpr hk,?_⟩
      omega

/-- Normalize an arbitrary finite relative tape to absolute head position zero. -/
def relativeTape (z : RelCfg) (x : Int) : Bool :=
  if x<0 then get z.l (-x-1).toNat else get z.r x.toNat

def absolute (z : RelCfg) : Config := ⟨z.q,0,relativeTape z⟩

theorem absolute_agrees (z : RelCfg) : agrees id false (absolute z) z := by
  refine ⟨rfl,?_,?_⟩
  · intro n
    unfold absolute relativeTape RosterMerge.leftPos
    simp
  · intro n
    unfold absolute relativeTape RosterMerge.rightPos
    simp
    omega

theorem identity_conjugates (m : SimpleMachine) : conjugates m m id false := by
  intro q b
  change m q b = transform id false (m q b)
  unfold transform
  cases h : m q b with
  | none => rfl
  | some v => rcases v with ⟨w,d,r⟩; cases d <;> rfl

theorem prepared_agrees (m : SimpleMachine) (c : Config) (z : RelCfg)
    (h : agrees id false c z) (n : Nat) :
    OptionAgrees id false (Run m n (some c)) (runR m n (some z)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Run,runR]
    cases hc : Run m n (some c) <;> cases hz : runR m n (some z) <;>
      rw [hc,hz] at ih <;> try contradiction
    · trivial
    · exact RosterMerge.step_agrees m m id false (identity_conjugates m) _ _ ih

theorem prepared_live (m : SimpleMachine) (z : RelCfg) (n : Nat) :
    (Run m n (some (absolute z))).isSome = (runR m n (some z)).isSome := by
  have h := prepared_agrees m (absolute z) z (absolute_agrees z) n
  cases hc : Run m n (some (absolute z)) <;> cases hz : runR m n (some z) <;>
    rw [hc,hz] at h <;> simp [OptionAgrees] at h <;> rfl

theorem prepared_halt_iff (m : SimpleMachine) (z : RelCfg) (n : Nat) :
    Halt m (some (absolute z)) n ↔ RHalt m (some z) n := by
  unfold Halt RHalt
  simp only [prepared_live]

theorem absolute_related (R : Rel) (x y : RelCfg)
    (hl : x.l=y.l) (hr : x.r=y.r) (hR : R x.q y.q=true) :
    Related R (absolute x) (absolute y) := by
  exact ⟨rfl,by funext i; simp [absolute,relativeTape,hl,hr],hR⟩

def reflected (m : SimpleMachine) (flip : Bool) : SimpleMachine :=
  fun q b => transform id flip (m q b)

theorem reflected_conjugates (m : SimpleMachine) (flip : Bool) :
    conjugates m (reflected m flip) id flip := by
  intro q b
  rfl

/-- Source-clock transport after finite rooted prefixes and independent
    reflection. The offset retains the root potential exactly. -/
theorem root_potential_clock (m t : SimpleMachine) (flip₁ flip₂ : Bool)
    (R : Rel) (P : Potential) (radius limit : Nat)
    (rules : PotentialRules (reflected m flip₁) (reflected t flip₂) R P radius limit)
    (a b : Nat) (x y : RelCfg)
    (hx : runR (reflected m flip₁) a (some (root 0))=some x)
    (hy : runR (reflected t flip₂) b (some (root 0))=some y)
    (hl : x.l=y.l) (hr : x.r=y.r) (hR : R x.q y.q=true)
    (n : Nat) (hn : HaltsAt (tick m) n) :
    ∃ k, HaltsAt (tick t) k ∧ n+b≤k+a+P x.q y.q := by
  have h₁ : RHalt (reflected m flip₁) (some (root 0)) n :=
    (source_halt_iff m _ id flip₁ (reflected_conjugates m flip₁) n).mp hn
  have hna : a<n := by
    by_cases hlt : a<n
    · exact hlt
    · have h := RosterMerge.prefix_live (reflected m flip₁) a n _ x hx (by omega)
      rw [h₁.1] at h
      contradiction
  have he : n=a+(n-a) := by omega
  have h₂ : RHalt (reflected m flip₁) (some x) (n-a) :=
    (RosterMerge.halt_after_prefix (reflected m flip₁) _ a x hx _).mp (he ▸ h₁)
  have h₃ := (prepared_halt_iff (reflected m flip₁) x (n-a)).mpr h₂
  obtain ⟨k,hk,hcost⟩ := potential_halt_transport _ _ R P radius limit rules _ _ _
    (absolute_related R x y hl hr hR) h₃
  change n-a ≤ k+P x.q y.q at hcost
  have h₄ := (prepared_halt_iff (reflected t flip₂) y k).mp hk
  have h₅ := (RosterMerge.halt_after_prefix (reflected t flip₂) _ b y hy k).mpr h₄
  refine ⟨b+k,(source_halt_iff t _ id flip₂ (reflected_conjugates t flip₂) _).mpr h₅,?_⟩
  omega

#print axioms potential_halt_transport
#print axioms root_potential_clock
end BB6.RosterMacro
