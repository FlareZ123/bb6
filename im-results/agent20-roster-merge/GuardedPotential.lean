import GuardedMacro

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterGuarded
open BB6.Coverage BB6.RosterMacro
open BB6.RosterMerge (RelCfg literal root runR fastRun fastRun_eq RHalt source_halt_iff Bounded)

abbrev GuardPotential := Fin 6 → Fin 6 → List Bool → Nat

def PotentialOutcome (m t : SimpleMachine) (G : Guard) (P : GuardPotential) (r : Nat)
    (q p : Fin 6) (w : List Bool) (a b : Nat) : Prop :=
  match winRun m a ⟨q,r,w⟩, winRun t b ⟨p,r,w⟩ with
  | some none,some none => a≤b+P q p w
  | some (some x),some (some y) =>
      x.h=y.h ∧ x.cells=y.cells ∧
      ∀ v ∈ words (2*r+1), Compatible r x v → G x.q y.q v=true ∧ a+P x.q y.q v≤b+P q p w
  | _,_ => False

instance (m t : SimpleMachine) (G : Guard) (P : GuardPotential) (r : Nat)
    (q p : Fin 6) (w : List Bool) (a b : Nat) : Decidable (PotentialOutcome m t G P r q p w a b) := by
  unfold PotentialOutcome
  split <;> infer_instance

def PotentialRules (m t : SimpleMachine) (G : Guard) (P : GuardPotential) (r : Nat) : Prop :=
  ∀ q p w, w.length=2*r+1 → G q p w=true →
  ∃ a b, 0<a ∧ 0<b ∧ PotentialOutcome m t G P r q p w a b

theorem potential_step (m t : SimpleMachine) (G : Guard) (P : GuardPotential) (r : Nat)
    (rules : PotentialRules m t G P r) (c d : Config) (h : Guarded G r c d) :
    ∃ a b, 0<a ∧ 0<b ∧
      ((Halt m (some c) a ∧ Halt t (some d) b ∧ a≤b+P c.state d.state (localWord r c)) ∨
       ∃ x y, Run m a (some c)=some x ∧ Run t b (some d)=some y ∧ Guarded G r x y ∧
       a+P x.state y.state (localWord r x)≤b+P c.state d.state (localWord r c)) := by
  rcases c with ⟨q,hc,tape⟩
  rcases d with ⟨p,hd,tape'⟩
  rcases h with ⟨hh,ht,hg⟩
  dsimp at hh ht
  subst hd
  subst tape'
  let base := hc-(r:Int)
  let w := windowOf tape base (2*r+1)
  have len : w.length=2*r+1 := window_length _ _ _
  have hg' : G q p w=true := hg
  obtain ⟨a,b,ha,hb,hlocal⟩ := rules q p w len hg'
  refine ⟨a,b,ha,hb,?_⟩
  have e₁ : lift base tape ⟨q,r,w⟩ = ⟨q,hc,tape⟩ := by
    unfold w
    rw [lift_window]
    congr 1 <;> simp [base]
  have e₂ : lift base tape ⟨p,r,w⟩ = ⟨p,hc,tape⟩ := by
    unfold w
    rw [lift_window]
    congr 1 <;> simp [base]
  unfold PotentialOutcome at hlocal
  cases hx : winRun m a ⟨q,r,w⟩ <;>
    cases hy : winRun t b ⟨p,r,w⟩ <;> simp [hx,hy] at hlocal
  case some.some ox oy =>
    cases ox <;> cases oy <;> simp at hlocal
    case none.none =>
      exact Or.inl ⟨e₁ ▸ winRun_halt m _ a hx base tape,e₂ ▸ winRun_halt t _ b hy base tape,hlocal⟩
    case some.some x y =>
      right
      rcases hlocal with ⟨hh,ht,hnext⟩
      have hlen : (localWord r (lift base tape x)).length=2*r+1 :=
        window_length _ _ _
      have hm := mem_words (localWord r (lift base tape x))
      rw [hlen] at hm
      have hn := hnext _ hm (compatible_actual r base tape x)
      refine ⟨lift base tape x,lift base tape y,?_,?_,?_,hn.2⟩
      · simpa [e₁] using winRun_sound m _ a (some x) hx base tape
      · simpa [e₂] using winRun_sound t _ b (some y) hy base tape
      · exact ⟨by simp [lift,hh],by simp [lift,ht],hn.1⟩

theorem potential_halt_transport (m t : SimpleMachine) (G : Guard) (P : GuardPotential) (r : Nat)
    (rules : PotentialRules m t G P r) (n : Nat) (c d : Config)
    (h : Guarded G r c d) (hn : Halt m (some c) n) :
    ∃ k, Halt t (some d) k ∧ n≤k+P c.state d.state (localWord r c) := by
  induction n using Nat.strongRecOn generalizing c d with
  | ind n ih =>
    obtain ⟨a,b,ha,hb,he⟩ := potential_step m t G P r rules c d h
    rcases he with ⟨h₁,h₂,hcost⟩|⟨x,y,hx,hy,hr,hcost⟩
    · have he := halt_unique m (some c) n a hn h₁
      exact ⟨b,h₂,he ▸ hcost⟩
    · have hlt := halt_later m (some c) n a x hn hx
      have hsum : n=a+(n-a) := by omega
      have ht : Halt m (some x) (n-a) := (halt_after m _ a x hx _).mp (hsum ▸ hn)
      obtain ⟨k,hk,hkcost⟩ := ih (n-a) (by omega) x y hr ht
      exact ⟨b+k,(halt_after t _ b y hy k).mpr hk,by omega⟩

theorem root_potential_clock (m t : SimpleMachine) (flip₁ flip₂ : Bool)
    (G : Guard) (P : GuardPotential) (r : Nat)
    (rules : PotentialRules (reflected m flip₁) (reflected t flip₂) G P r)
    (a b : Nat) (x y : RelCfg)
    (hx : runR (reflected m flip₁) a (some (root 0))=some x)
    (hy : runR (reflected t flip₂) b (some (root 0))=some y)
    (hl : x.l=y.l) (hr : x.r=y.r)
    (hg : G x.q y.q (localWord r (absolute x))=true)
    (n : Nat) (hn : HaltsAt (tick m) n) :
    ∃ k, HaltsAt (tick t) k ∧ n+b≤k+a+P x.q y.q (localWord r (absolute x)) := by
  have h₁ : RHalt (reflected m flip₁) (some (root 0)) n :=
    (source_halt_iff m _ id flip₁ (reflected_conjugates m flip₁) n).mp hn
  have hna : a<n := by
    by_cases hlt : a<n
    · exact hlt
    · have h := BB6.RosterMerge.prefix_live (reflected m flip₁) a n _ x hx (by omega)
      rw [h₁.1] at h
      contradiction
  have he : n=a+(n-a) := by omega
  have h₂ : RHalt (reflected m flip₁) (some x) (n-a) :=
    (BB6.RosterMerge.halt_after_prefix (reflected m flip₁) _ a x hx _).mp (he ▸ h₁)
  have h₃ := (prepared_halt_iff (reflected m flip₁) x (n-a)).mpr h₂
  have hrel : Guarded G r (absolute x) (absolute y) :=
    ⟨rfl,by funext i; simp [absolute,relativeTape,hl,hr],hg⟩
  obtain ⟨k,hk,hcost⟩ := potential_halt_transport _ _ G P r rules _ _ _ hrel h₃
  have h₄ := (prepared_halt_iff (reflected t flip₂) y k).mp hk
  have h₅ := (BB6.RosterMerge.halt_after_prefix (reflected t flip₂) _ b y hy k).mpr h₄
  exact ⟨b+k,(source_halt_iff t _ id flip₂ (reflected_conjugates t flip₂) _).mpr h₅,by omega⟩

#print axioms potential_halt_transport
#print axioms root_potential_clock
end BB6.RosterGuarded
