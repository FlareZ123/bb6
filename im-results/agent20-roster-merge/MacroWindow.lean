
import RosterWitness

namespace BB6.RosterMacro
open BB6.Coverage
open BB6.RosterMerge (get)

def Run (m : SimpleMachine) : Nat → Option Config → Option Config
  | 0,c => c
  | n+1,c => (Run m n c).bind (tick m)

theorem Run_add (m : SimpleMachine) (a b : Nat) (c : Option Config) :
    Run m (a+b) c = Run m b (Run m a c) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,Run,Run,ih]

@[simp] theorem Run_none (m : SimpleMachine) (n : Nat) : Run m n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Run,ih]

def Halt (m : SimpleMachine) (c : Option Config) (n : Nat) : Prop :=
  (Run m n c).isSome = false ∧ ∀ k<n, (Run m k c).isSome = true

theorem prefix_live (m : SimpleMachine) (a k : Nat) (c : Option Config) (z : Config)
    (h : Run m a c = some z) (hk : k≤a) : (Run m k c).isSome = true := by
  cases e : Run m k c with
  | some z => rfl
  | none =>
    have hsum : a=k+(a-k) := by omega
    rw [hsum,Run_add,e,Run_none] at h
    contradiction

theorem halt_after (m : SimpleMachine) (c : Option Config) (a : Nat) (z : Config)
    (h : Run m a c = some z) (n : Nat) :
    Halt m c (a+n) ↔ Halt m (some z) n := by
  unfold Halt
  rw [Run_add,h]
  constructor
  · intro hh
    refine ⟨hh.1,fun k hk => ?_⟩
    have e := hh.2 (a+k) (by omega)
    rw [Run_add,h] at e
    exact e
  · intro hh
    refine ⟨hh.1,fun k hk => ?_⟩
    by_cases hka : k≤a
    · exact prefix_live m a k c z h hka
    · have e : k=a+(k-a) := by omega
      rw [e,Run_add,h]
      exact hh.2 (k-a) (by omega)

theorem halt_unique (m : SimpleMachine) (c : Option Config) (n k : Nat)
    (hn : Halt m c n) (hk : Halt m c k) : n=k := by
  rcases Nat.lt_trichotomy n k with h|h|h
  · have hh := hk.2 n h
    rw [hn.1] at hh
    contradiction
  · exact h
  · have hh := hn.2 k h
    rw [hk.1] at hh
    contradiction

theorem halt_later (m : SimpleMachine) (c : Option Config) (n a : Nat) (z : Config)
    (hn : Halt m c n) (ha : Run m a c = some z) : a<n := by
  by_cases h : a<n
  · exact h
  · have e := prefix_live m a n c z ha (by omega)
    rw [hn.1] at e
    contradiction

structure Win where
  q : Fin 6
  h : Int
  cells : List Bool
  deriving DecidableEq, Repr

def inside (w : Win) : Prop := 0≤w.h ∧ w.h.toNat<w.cells.length
instance (w : Win) : Decidable (inside w) := by unfold inside; infer_instance

/-- Outer none means an unknown read; inner none means the first halting attempt. -/
def winTick (m : SimpleMachine) (w : Win) : Option (Option Win) :=
  if inside w then
    match m w.q (get w.cells w.h.toNat) with
    | none => some none
    | some (v,d,q) => some (some ⟨q,if d then w.h+1 else w.h-1,w.cells.set w.h.toNat v⟩)
  else none

/-- A first halt is certified only at its exact time, not after it. -/
def winRun (m : SimpleMachine) (n : Nat) (w : Win) : Option (Option Win) :=
  match n with
  | 0 => some (some w)
  | n+1 => match winRun m n w with
    | some (some z) => winTick m z
    | _ => none

def lift (base : Int) (outside : Int → Bool) (w : Win) : Config :=
  ⟨w.q,base+w.h,fun x =>
    if 0≤x-base ∧ (x-base).toNat<w.cells.length then get w.cells (x-base).toNat
    else outside x⟩

private theorem lift_move (base : Int) (outside : Int → Bool) (w : Win)
    (hi : inside w) (v d : Bool) (q : Fin 6) :
    lift base outside ⟨q,if d then w.h+1 else w.h-1,w.cells.set w.h.toNat v⟩ =
      ⟨q,if d then base+w.h+1 else base+w.h-1,
        fun p => if p=base+w.h then v else (lift base outside w).tape p⟩ := by
  unfold lift
  congr 1
  · cases d <;> simp <;> omega
  · funext x
    simp only [List.length_set]
    by_cases hx : x=base+w.h
    · subst x
      have he : base+w.h-base=w.h := by omega
      have hh : 0≤w.h ∧ w.h.toNat<w.cells.length := hi
      simp only [he,hh,ite_true,RosterMerge.get,List.getElem?_set_self hi.2,Option.getD_some]
      simp
    · have hn : x-base≠w.h := by omega
      by_cases hc : 0≤x-base ∧ (x-base).toNat<w.cells.length
      · have hne : (x-base).toNat≠w.h.toNat := by
          have h1 := hi.1
          have h2 := hc.1
          omega
        simp only [hc,ite_true,hx,ite_false,RosterMerge.get,List.getElem?_set,Ne.symm hne]
      · simp only [hx,hc,ite_false]

theorem winTick_sound (m : SimpleMachine) (w : Win) (z : Option Win)
    (h : winTick m w = some z) (base : Int) (outside : Int → Bool) :
    tick m (lift base outside w) = z.map (lift base outside) := by
  unfold winTick at h
  split at h
  next hi =>
    have hr : (lift base outside w).tape (lift base outside w).head = (get w.cells w.h.toNat) := by
      have he : base+w.h-base=w.h := by omega
      have hh : 0≤w.h ∧ w.h.toNat<w.cells.length := hi
      simp only [lift,he,hh,ite_true]
      simp
    unfold tick
    rw [hr]
    change (match m w.q (get w.cells w.h.toNat) with
      | none => none
      | some (v,d,q) => some (⟨q, if d then base+w.h+1 else base+w.h-1,
        fun p => if p=base+w.h then v else (lift base outside w).tape p⟩ : Config)) = _
    cases hm : m w.q (get w.cells w.h.toNat) with
    | none =>
      simp [hm] at h
      subst z
      rfl
    | some i =>
      rcases i with ⟨v,d,q⟩
      simp [hm] at h
      subst z
      exact congrArg some (lift_move base outside w hi v d q).symm
  next hno => contradiction

theorem winRun_sound (m : SimpleMachine) (w : Win) (n : Nat) (z : Option Win)
    (h : winRun m n w = some z) (base : Int) (outside : Int → Bool) :
    Run m n (some (lift base outside w)) = z.map (lift base outside) := by
  induction n generalizing z with
  | zero =>
    simp [winRun] at h
    subst z
    rfl
  | succ n ih =>
    unfold winRun at h
    cases hr : winRun m n w with
    | none => simp [hr] at h
    | some o =>
      cases o with
      | none => simp [hr] at h
      | some w' =>
        have he := ih (some w') hr
        simp only [Option.map_some] at he
        rw [Run,he]
        exact winTick_sound m w' z (by simpa [hr] using h) base outside

theorem winRun_halt (m : SimpleMachine) (w : Win) (n : Nat)
    (h : winRun m n w = some none) (base : Int) (outside : Int → Bool) :
    Halt m (some (lift base outside w)) n := by
  cases n with
  | zero => simp [winRun] at h
  | succ n =>
    refine ⟨?_,fun k hk => ?_⟩
    · rw [winRun_sound m w (n+1) none h base outside]; rfl
    · unfold winRun at h
      cases hr : winRun m n w with
      | none => simp [hr] at h
      | some o =>
        cases o with
        | none => simp [hr] at h
        | some w' =>
          have he := winRun_sound m w n (some w') hr base outside
          exact prefix_live m n k _ _ he (by omega)

def windowOf (tape : Int → Bool) (base : Int) (width : Nat) : List Bool :=
  List.ofFn (fun i : Fin width => tape (base+Int.ofNat i.val))

theorem window_length (tape : Int → Bool) (base : Int) (width : Nat) :
    (windowOf tape base width).length=width := by simp [windowOf]

theorem lift_window (tape : Int → Bool) (base h : Int) (q : Fin 6) (width : Nat) :
    lift base tape ⟨q,h,windowOf tape base width⟩ = ⟨q,base+h,tape⟩ := by
  unfold lift
  congr 1
  funext x
  by_cases hc : 0≤x-base ∧ (x-base).toNat<(windowOf tape base width).length
  · have hlt : (x-base).toNat<width := by simpa [window_length] using hc.2
    simp only [hc,ite_true,windowOf,RosterMerge.get,List.getElem?_ofFn,hlt,dite_true,Option.getD_some]
    simp only [List.length_ofFn,hlt,and_self,ite_true]
    change tape (base + (↑(x-base).toNat : Int)) = tape x
    rw [Int.toNat_of_nonneg hc.1]
    congr 1 <;> omega
  · simp only [hc,ite_false]


abbrev Rel := Fin 6 → Fin 6 → Bool

def Related (R : Rel) (c d : Config) : Prop :=
  c.head=d.head ∧ c.tape=d.tape ∧ R c.state d.state=true

def LocalOutcome (m t : SimpleMachine) (R : Rel) (radius : Nat)
    (q p : Fin 6) (word : List Bool) (a b : Nat) : Prop :=
  match winRun m a ⟨q,radius,word⟩, winRun t b ⟨p,radius,word⟩ with
  | some none,some none => True
  | some (some x),some (some y) => x.h=y.h ∧ x.cells=y.cells ∧ R x.q y.q=true
  | _,_ => False

instance (m t : SimpleMachine) (R : Rel) (radius : Nat)
    (q p : Fin 6) (word : List Bool) (a b : Nat) :
    Decidable (LocalOutcome m t R radius q p word a b) := by
  unfold LocalOutcome
  split <;> infer_instance

def Rules (m t : SimpleMachine) (R : Rel) (radius limit ratio : Nat) : Prop :=
  ∀ q p, R q p=true → ∀ word : List Bool, word.length=2*radius+1 →
  ∃ a b, 0<a ∧ 0<b ∧ a≤limit ∧ b≤limit ∧ a≤ratio*b ∧
    LocalOutcome m t R radius q p word a b

theorem macro_step (m t : SimpleMachine) (R : Rel) (radius limit ratio : Nat)
    (rules : Rules m t R radius limit ratio)
    (c d : Config) (h : Related R c d) :
    ∃ a b, 0<a ∧ 0<b ∧ a≤ratio*b ∧
      ((Halt m (some c) a ∧ Halt t (some d) b) ∨
       ∃ x y, Run m a (some c)=some x ∧ Run t b (some d)=some y ∧ Related R x y) := by
  rcases c with ⟨q,hc,tape⟩
  rcases d with ⟨p,hd,tape'⟩
  rcases h with ⟨hh,ht,hr⟩
  dsimp at hh ht hr
  subst hd
  subst tape'
  let base := hc-(radius:Int)
  let word := windowOf tape base (2*radius+1)
  have len : word.length=2*radius+1 := window_length _ _ _
  obtain ⟨a,b,ha,hb,_,_,hcost,hlocal⟩:=rules q p hr word len
  refine ⟨a,b,ha,hb,hcost,?_⟩
  have e₁ : lift base tape ⟨q,radius,word⟩ = ⟨q,hc,tape⟩ := by
    unfold word
    rw [lift_window]
    congr 1 <;> simp [base]
  have e₂ : lift base tape ⟨p,radius,word⟩ = ⟨p,hc,tape⟩ := by
    unfold word
    rw [lift_window]
    congr 1 <;> simp [base]
  unfold LocalOutcome at hlocal
  cases hx : winRun m a ⟨q,radius,word⟩ <;>
    cases hy : winRun t b ⟨p,radius,word⟩ <;> simp [hx,hy] at hlocal
  case some.some ox oy =>
    cases ox <;> cases oy <;> simp at hlocal
    case none.none =>
      left
      exact ⟨e₁ ▸ winRun_halt m _ a hx base tape,e₂ ▸ winRun_halt t _ b hy base tape⟩
    case some.some x y =>
      right
      refine ⟨lift base tape x,lift base tape y,?_,?_,?_⟩
      · simpa [e₁] using winRun_sound m _ a (some x) hx base tape
      · simpa [e₂] using winRun_sound t _ b (some y) hy base tape
      · rcases hlocal with ⟨hh,ht,hr⟩
        exact ⟨by simp [lift,hh],by simp [lift,ht],hr⟩

theorem macro_halt_transport (m t : SimpleMachine) (R : Rel) (radius limit ratio : Nat)
    (rules : Rules m t R radius limit ratio)
    (n : Nat) (c d : Config) (h : Related R c d) (hn : Halt m (some c) n) :
    ∃ k, Halt t (some d) k ∧ n≤ratio*k := by
  induction n using Nat.strongRecOn generalizing c d with
  | ind n ih =>
    obtain ⟨a,b,ha,hb,hcost,he⟩:=macro_step m t R radius limit ratio rules c d h
    rcases he with ⟨h₁,h₂⟩|⟨x,y,hx,hy,hr⟩
    · have hn' := halt_unique m (some c) n a hn h₁
      exact ⟨b,h₂,hn' ▸ hcost⟩
    · have hlt := halt_later m (some c) n a x hn hx
      have hsum : n=a+(n-a) := by omega
      have ht : Halt m (some x) (n-a) := (halt_after m _ a x hx _).mp (hsum ▸ hn)
      obtain ⟨k,hk,hkcost⟩:=ih (n-a) (by omega) x y hr ht
      refine ⟨b+k,(halt_after t _ b y hy k).mpr hk,?_⟩
      rw [Nat.mul_add]
      omega

theorem Rules.reverse (m t : SimpleMachine) (R : Rel) (radius limit ratio : Nat)
    (rules : Rules m t R radius limit ratio) :
    Rules t m (fun q p => R p q) radius limit limit := by
  intro q p hr word hlen
  obtain ⟨a,b,ha,hb,hal,hbl,_,hl⟩:=rules p q hr word hlen
  refine ⟨b,a,hb,ha,hbl,hal,?_,?_⟩
  · have h := Nat.mul_le_mul_left limit (show 1≤a by omega)
    omega
  · unfold LocalOutcome at *
    cases hx : winRun m a ⟨p,radius,word⟩ <;>
      cases hy : winRun t b ⟨q,radius,word⟩ <;> simp [hx,hy] at hl ⊢
    case some.some x y =>
      cases x <;> cases y <;> simp at hl ⊢
      exact ⟨hl.1.symm,hl.2.1.symm,hl.2.2⟩

theorem macro_halts_iff (m t : SimpleMachine) (R : Rel) (radius limit ratio : Nat)
    (rules : Rules m t R radius limit ratio) (c d : Config) (h : Related R c d) :
    (∃ n, Halt m (some c) n) ↔ (∃ k, Halt t (some d) k) := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk,_⟩:=macro_halt_transport m t R radius limit ratio rules n c d h hn
    exact ⟨k,hk⟩
  · rintro ⟨n,hn⟩
    have hr : Related (fun q p => R p q) d c := ⟨h.1.symm,h.2.1.symm,h.2.2⟩
    obtain ⟨k,hk,_⟩:=macro_halt_transport t m _ radius limit limit
      (Rules.reverse m t R radius limit ratio rules) n d c hr hn
    exact ⟨k,hk⟩

#print axioms macro_halt_transport
#print axioms macro_halts_iff
end BB6.RosterMacro

