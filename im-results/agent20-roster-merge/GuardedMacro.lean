import MacroWeighted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterGuarded
open BB6.Coverage BB6.RosterMacro
open BB6.RosterMerge (RelCfg literal root runR fastRun fastRun_eq RHalt source_halt_iff Bounded)

/-- The admissible local words may depend on both states. -/
abbrev Guard := Fin 6 → Fin 6 → List Bool → Bool

def localWord (r : Nat) (c : Config) : List Bool :=
  windowOf c.tape (c.head-(r:Int)) (2*r+1)

def Guarded (G : Guard) (r : Nat) (c d : Config) : Prop :=
  c.head=d.head ∧ c.tape=d.tape ∧ G c.state d.state (localWord r c)=true

/-- All completions of the recentered window agree on the overlap.
The remaining cells may be arbitrary, including at the tape frontier. -/
def Compatible (r : Nat) (x : Win) (w : List Bool) : Prop :=
  ∀ i : Fin (2*r+1),
    let j : Int := (i.val:Int)+x.h-(r:Int)
    0≤j ∧ j.toNat<x.cells.length → BB6.RosterMerge.get w i.val=BB6.RosterMerge.get x.cells j.toNat

instance (r : Nat) (x : Win) (w : List Bool) : Decidable (Compatible r x w) := by
  unfold Compatible
  infer_instance

theorem compatible_actual (r : Nat) (base : Int) (outside : Int → Bool) (x : Win) :
    Compatible r x (localWord r (lift base outside x)) := by
  intro i
  dsimp only
  intro hi
  unfold localWord windowOf BB6.RosterMerge.get
  simp only [List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some]
  change (lift base outside x).tape (base+x.h-(r:Int)+(i.val:Int)) =
    x.cells[((i.val:Int)+x.h-(r:Int)).toNat]?.getD false
  unfold lift
  dsimp only
  have e : base+x.h-(r:Int)+(i.val:Int)-base=(i.val:Int)+x.h-(r:Int) := by omega
  simp only [e,hi,if_true,BB6.RosterMerge.get]

def Outcome (m t : SimpleMachine) (G : Guard) (r : Nat)
    (q p : Fin 6) (w : List Bool) (a b : Nat) : Prop :=
  match winRun m a ⟨q,r,w⟩, winRun t b ⟨p,r,w⟩ with
  | some none,some none => True
  | some (some x),some (some y) =>
      x.h=y.h ∧ x.cells=y.cells ∧
      ∀ v ∈ words (2*r+1), Compatible r x v → G x.q y.q v=true
  | _,_ => False

instance (m t : SimpleMachine) (G : Guard) (r : Nat)
    (q p : Fin 6) (w : List Bool) (a b : Nat) : Decidable (Outcome m t G r q p w a b) := by
  unfold Outcome
  split <;> infer_instance

def Rules (m t : SimpleMachine) (G : Guard) (r : Nat) : Prop :=
  ∀ q p w, w.length=2*r+1 → G q p w=true →
  ∃ a b, 0<a ∧ 0<b ∧ a≤b ∧ Outcome m t G r q p w a b

theorem guarded_step (m t : SimpleMachine) (G : Guard) (r : Nat)
    (rules : Rules m t G r) (c d : Config) (h : Guarded G r c d) :
    ∃ a b, 0<a ∧ 0<b ∧ a≤b ∧
      ((Halt m (some c) a ∧ Halt t (some d) b) ∨
       ∃ x y, Run m a (some c)=some x ∧ Run t b (some d)=some y ∧ Guarded G r x y) := by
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
  obtain ⟨a,b,ha,hb,hcost,hlocal⟩ := rules q p w len hg'
  refine ⟨a,b,ha,hb,hcost,?_⟩
  have e₁ : lift base tape ⟨q,r,w⟩ = ⟨q,hc,tape⟩ := by
    unfold w
    rw [lift_window]
    congr 1 <;> simp [base]
  have e₂ : lift base tape ⟨p,r,w⟩ = ⟨p,hc,tape⟩ := by
    unfold w
    rw [lift_window]
    congr 1 <;> simp [base]
  unfold Outcome at hlocal
  cases hx : winRun m a ⟨q,r,w⟩ <;>
    cases hy : winRun t b ⟨p,r,w⟩ <;> simp [hx,hy] at hlocal
  case some.some ox oy =>
    cases ox <;> cases oy <;> simp at hlocal
    case none.none =>
      exact Or.inl ⟨e₁ ▸ winRun_halt m _ a hx base tape,e₂ ▸ winRun_halt t _ b hy base tape⟩
    case some.some x y =>
      right
      refine ⟨lift base tape x,lift base tape y,?_,?_,?_⟩
      · simpa [e₁] using winRun_sound m _ a (some x) hx base tape
      · simpa [e₂] using winRun_sound t _ b (some y) hy base tape
      · rcases hlocal with ⟨hh,ht,hnext⟩
        refine ⟨by simp [lift,hh],by simp [lift,ht],?_⟩
        change G x.q y.q (localWord r (lift base tape x))=true
        have hlen : (localWord r (lift base tape x)).length=2*r+1 :=
          window_length _ _ _
        have hm := mem_words (localWord r (lift base tape x))
        rw [hlen] at hm
        exact hnext _ hm (compatible_actual r base tape x)

theorem guarded_halt_transport (m t : SimpleMachine) (G : Guard) (r : Nat)
    (rules : Rules m t G r) (n : Nat) (c d : Config)
    (h : Guarded G r c d) (hn : Halt m (some c) n) :
    ∃ k, Halt t (some d) k ∧ n≤k := by
  induction n using Nat.strongRecOn generalizing c d with
  | ind n ih =>
    obtain ⟨a,b,ha,hb,hcost,he⟩ := guarded_step m t G r rules c d h
    rcases he with ⟨h₁,h₂⟩|⟨x,y,hx,hy,hr⟩
    · have he := halt_unique m (some c) n a hn h₁
      exact ⟨b,h₂,he ▸ hcost⟩
    · have hlt := halt_later m (some c) n a x hn hx
      have hsum : n=a+(n-a) := by omega
      have ht : Halt m (some x) (n-a) := (halt_after m _ a x hx _).mp (hsum ▸ hn)
      obtain ⟨k,hk,hkcost⟩ := ih (n-a) (by omega) x y hr ht
      exact ⟨b+k,(halt_after t _ b y hy k).mpr hk,by omega⟩

theorem root_guarded_clock (m t : SimpleMachine) (flip₁ flip₂ : Bool)
    (G : Guard) (r : Nat)
    (rules : Rules (reflected m flip₁) (reflected t flip₂) G r)
    (a b : Nat) (x y : RelCfg)
    (hx : runR (reflected m flip₁) a (some (root 0))=some x)
    (hy : runR (reflected t flip₂) b (some (root 0))=some y)
    (hl : x.l=y.l) (hr : x.r=y.r)
    (hg : G x.q y.q (localWord r (absolute x))=true)
    (n : Nat) (hn : HaltsAt (tick m) n) :
    ∃ k, HaltsAt (tick t) k ∧ n+b≤k+a := by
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
  obtain ⟨k,hk,hcost⟩ := guarded_halt_transport _ _ G r rules _ _ _ hrel h₃
  have h₄ := (prepared_halt_iff (reflected t flip₂) y k).mp hk
  have h₅ := (BB6.RosterMerge.halt_after_prefix (reflected t flip₂) _ b y hy k).mpr h₄
  exact ⟨b+k,(source_halt_iff t _ id flip₂ (reflected_conjugates t flip₂) _).mpr h₅,by omega⟩

#print axioms guarded_halt_transport
#print axioms root_guarded_clock
end BB6.RosterGuarded
