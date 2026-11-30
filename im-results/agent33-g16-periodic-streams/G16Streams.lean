import Std

namespace G16

/-- Natural-number port of the common G16 specification, upstream
    bb6-reductions/g16/rocq/theories/Spec.v. -/
def top : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p =>
      if p % 2 = 0 then (p/2+1) :: top n (p/2-1)
      else [(p+1)/2+3, (p+1)/2]

def carry (r : Nat) : List Nat → List Nat
  | [] => []
  | [a] => if r % 2 = 0 then (r/2+2) :: top (a+r/2) (a+r/2)
           else [(r+9)/2, a+(r+3)/2]
  | a::b::t => if r % 2 = 0 then (r/2+2) :: carry (a+r/2-2) (b::t)
               else (r+9)/2 :: (a+(r+3)/2) :: b :: t

def step : List Nat → List Nat
  | [] => []
  | x::t => carry (x+2) t

def carryP (r : Nat) : List Nat → Option Nat
  | [] => none
  | [a] => if r % 2 = 0 then some (a+r/2) else none
  | a::b::t => if r % 2 = 0 then carryP (a+r/2-2) (b::t) else none

def topP : List Nat → Option Nat
  | [] => none
  | x::t => carryP (x+2) t

/-- Active signal u is the half of the incoming carry at the preceding level.
    Using u rather than u-2 retains exact natural subtraction at small values. -/
inductive Signal where
  | passive (v : Nat)
  | active (u : Nat)
  deriving DecidableEq, Repr

def trans (x : Nat) : Option Signal → Nat × Option Signal
  | none => (x, none)
  | some (.passive v) => (x+v, none)
  | some (.active u) =>
      let r := x+u-2
      if r % 2 = 0 then (r/2+2, some (.active (r/2)))
      else ((r+9)/2, some (.passive ((r+3)/2)))

/-- A one-step stream network updates the existing internal levels from
    right to left. The final run consumes the active signal as a top event. -/
def network (s : Option Signal) : List Nat → List Nat × Option Nat
  | [] => ([], none)
  | [x] => match s with
    | none => ([x],none)
    | some (.passive v) => ([x+v],none)
    | some (.active u) => (top (x+u) (x+u),some (x+u))
  | x::y::ys =>
      let (z,o) := trans x s
      let (t,p) := network o (y::ys)
      (z::t,p)

theorem network_none (xs : List Nat) : network none xs = (xs,none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp [network,trans,ih]

theorem network_passive (x v : Nat) (xs : List Nat) :
    network (some (.passive v)) (x::xs) = ((x+v)::xs,none) := by
  cases xs with
  | nil => rfl
  | cons y ys => simp [network,trans,network_none]

/-- Single carry is the source map and source event observation combined. -/
theorem network_active (x u : Nat) (xs : List Nat) (h : xs ≠ []) :
    network (some (.active u)) (x::xs) =
      (carry (x+u-2) xs, carryP (x+u-2) xs) := by
  induction xs generalizing x u with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      by_cases hp : (x+u-2) % 2 = 0
      · rw [network,trans,ite_eq_left hp,carry,carryP,ite_eq_left hp,ite_eq_left hp]
        rfl
      · rw [network,trans,ite_eq_right hp,carry,carryP,ite_eq_right hp,ite_eq_right hp]
        rfl
    | cons b bs =>
      by_cases hp : (x+u-2) % 2 = 0
      · rw [network,trans,ite_eq_left hp,carry,carryP,ite_eq_left hp,ite_eq_left hp]
        change (((x+u-2)/2+2) :: (network (some (.active ((x+u-2)/2))) (a::b::bs)).1,
          (network (some (.active ((x+u-2)/2))) (a::b::bs)).2) = _
        rw [ih a ((x+u-2)/2) (by simp)]
      · rw [network,trans,ite_eq_right hp,carry,carryP,ite_eq_right hp,ite_eq_right hp]
        change (((x+u-2+9)/2) :: (network (some (.passive ((x+u-2+3)/2))) (a::b::bs)).1,
          (network (some (.passive ((x+u-2+3)/2))) (a::b::bs)).2) = _
        rw [network_passive]

theorem network_step (x y : Nat) (xs : List Nat) :
    network (some (.active 4)) (x::y::xs) =
      (step (x::y::xs), topP (x::y::xs)) := by
  rw [network_active x 4 (y::xs) (by simp)]
  have e : x+4-2=x+2 := by omega
  simp [e,step,topP]

/-- Run a finite block of input signals at a single level. None entries
    preserve physical time without triggering any change. -/
def block (x : Nat) : List (Option Signal) → Nat × List (Option Signal)
  | [] => (x,[])
  | s::ss =>
      let (y,o) := trans x s
      let (z,os) := block y ss
      (z,o::os)

theorem block_append (x : Nat) (a b : List (Option Signal)) :
    block x (a++b) =
      let (y,o) := block x a
      let (z,p) := block y b
      (z,o++p) := by
  induction a generalizing x with
  | nil => rfl
  | cons s a ih => simp [block,ih]

def repeatWord (w : List (Option Signal)) : Nat → List (Option Signal)
  | 0 => []
  | n+1 => w ++ repeatWord w n

/-- A same-state aligned periodic input block can be replayed arbitrarily
    many times, with exactly the corresponding output word. -/
theorem block_periodic (x : Nat) (w o : List (Option Signal))
    (h : block x w = (x,o)) (n : Nat) :
    block x (repeatWord w n) = (x,repeatWord o n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatWord,block_append,h,ih]

theorem block_length (x : Nat) (w : List (Option Signal)) :
    (block x w).2.length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons s ss ih => simp [block,ih]

def active : Option Signal → Bool
  | some (.active _) => true
  | _ => false

def passiveMass : Option Signal → Nat
  | some (.passive v) => v
  | _ => 0

/-- Without active inputs, the level never emits anything. -/
theorem block_passive (x : Nat) (w : List (Option Signal))
    (h : ∀ s ∈ w, active s = false) :
    block x w = (x+(w.map passiveMass).sum,List.replicate w.length none) := by
  induction w generalizing x with
  | nil => simp [block]
  | cons s ss ih =>
    have hs := h s (by simp)
    have ht : ∀ t ∈ ss, active t = false := by
      intro t hm; exact h t (by simp [hm])
    cases s with
    | none => simp [block,trans,ih _ ht,passiveMass,List.replicate_succ]
    | some s =>
      cases s with
      | active u => simp [active] at hs
      | passive v => simp [block,trans,ih _ ht,passiveMass,Nat.add_assoc,List.replicate_succ]

/-- Two initial states subjected to the same signal cannot separate beyond
    this symmetric additive bound. An active signal contracts it. -/
def Near (d x y : Nat) : Prop := x ≤ y+d ∧ y ≤ x+d

theorem near_mono {d e x y : Nat} (h : Near d x y) (hd : d ≤ e) : Near e x y := by
  unfold Near at *; omega

theorem active_contract (d x y u : Nat) (h : Near d x y) :
    Near ((d-1)/2+3) (trans x (some (.active u))).1 (trans y (some (.active u))).1 := by
  unfold Near at *
  simp only [trans]
  by_cases hx : (x+u-2)%2=0 <;> by_cases hy : (y+u-2)%2=0 <;>
    simp [hx,hy] <;> omega

theorem trans_near (d x y : Nat) (s : Option Signal) (hd : 5 ≤ d) (h : Near d x y) :
    Near d (trans x s).1 (trans y s).1 := by
  cases s with
  | none => exact h
  | some s =>
    cases s with
    | passive v => simp [trans,Near] at *; omega
    | active u => exact near_mono (active_contract d x y u h) (by omega)

def stateBlock (x : Nat) (w : List (Option Signal)) : Nat := (block x w).1

theorem stateBlock_cons (x : Nat) (s : Option Signal) (w : List (Option Signal)) :
    stateBlock x (s::w) = stateBlock (trans x s).1 w := by rfl

theorem block_near (d x y : Nat) (w : List (Option Signal)) (hd : 5 ≤ d)
    (h : Near d x y) : Near d (stateBlock x w) (stateBlock y w) := by
  induction w generalizing x y with
  | nil => exact h
  | cons s w ih =>
    rw [stateBlock_cons,stateBlock_cons]
    exact ih _ _ (trans_near d x y s hd h)

theorem block_contract (d x y : Nat) (w : List (Option Signal)) (hd : 5 ≤ d)
    (h : Near d x y) (ha : ∃ s ∈ w, active s = true) :
    Near ((d-1)/2+3) (stateBlock x w) (stateBlock y w) := by
  induction w generalizing x y with
  | nil => simp at ha
  | cons s w ih =>
    rw [stateBlock_cons,stateBlock_cons]
    by_cases hs : active s = true
    · cases s with
      | none => simp [active] at hs
      | some s =>
        cases s with
        | passive v => simp [active] at hs
        | active u => exact block_near _ _ _ w (by omega) (active_contract d x y u h)
    · apply ih _ _ (trans_near d x y s hd h)
      obtain ⟨t,hm,ht⟩ := ha
      simp only [List.mem_cons] at hm
      rcases hm with e | hm
      · subst t; contradiction
      · exact ⟨t,hm,ht⟩

def iterateBlock (w : List (Option Signal)) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => iterateBlock w n (stateBlock x w)

theorem iterate_near (d x y n : Nat) (w : List (Option Signal)) (hd : 5 ≤ d)
    (h : Near d x y) : Near d (iterateBlock w n x) (iterateBlock w n y) := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih _ _ (block_near d x y w hd h)

theorem iterate_contract (d x y n : Nat) (w : List (Option Signal)) (hd : 5 ≤ d)
    (h : Near d x y) (ha : ∃ s ∈ w, active s = true) :
    Near ((d-1)/2+3) (iterateBlock w (n+1) x) (iterateBlock w (n+1) y) := by
  exact iterate_near _ _ _ n w (by omega) (block_contract d x y w hd h ha)

/-- All states fixed by the same positive iterate of a periodically driven
    level lie in an interval of diameter at most five. In particular, every
    recurrent orbit of the period-boundary map has length at most six. -/
theorem fixed_iterate_near (x y n : Nat) (w : List (Option Signal))
    (hx : iterateBlock w (n+1) x = x) (hy : iterateBlock w (n+1) y = y)
    (ha : ∃ s ∈ w, active s = true) : Near 5 x y := by
  by_cases h : Near 5 x y
  · exact h
  · exfalso
    let d := max (x-y) (y-x)
    have hd : 5 ≤ d := by unfold Near at h; dsimp [d]; omega
    have hn : Near d x y := by unfold Near; dsimp [d]; omega
    have hc := iterate_contract d x y n w hd hn ha
    rw [hx,hy] at hc
    unfold Near at h hc
    dsimp [d] at *
    omega

/-- Distinguished element of a triple with diameter at most five. The table
    depends only on sorted gaps. It is invariant under every injective active
    update, as well as under translation. -/
def marker (x y z : Nat) : Nat :=
  let a := min x (min y z)
  let c := max x (max y z)
  let b := x+y+z-a-c
  match b-a,c-a with
  | 1,2 => b
  | 1,3 => c
  | 2,4 => b
  | 3,4 => c
  | _,_ => a

theorem marker_rotate (x y z : Nat) : marker x y z = marker y z x := by
  unfold marker
  have ha : min x (min y z) = min y (min z x) := by omega
  have hc : max x (max y z) = max y (max z x) := by omega
  have hs : x+y+z = y+z+x := by omega
  rw [ha,hc,hs]

theorem marker_translate (x y z k : Nat) :
    marker (k+x) (k+y) (k+z) = k+marker x y z := by
  unfold marker
  let a := min x (min y z)
  let c := max x (max y z)
  let b := x+y+z-a-c
  have ha : min (k+x) (min (k+y) (k+z)) = k+a := by dsimp [a]; omega
  have hc : max (k+x) (max (k+y) (k+z)) = k+c := by dsimp [c]; omega
  simp only [ha,hc]
  change (match (k+x+(k+y)+(k+z)-(k+a)-(k+c))-(k+a), (k+c)-(k+a) with
    | 1,2 => k+x+(k+y)+(k+z)-(k+a)-(k+c)
    | 1,3 => k+c
    | 2,4 => k+x+(k+y)+(k+z)-(k+a)-(k+c)
    | 3,4 => k+c
    | _,_ => k+a) = k+(match b-a,c-a with
    | 1,2 => b
    | 1,3 => c
    | 2,4 => b
    | 3,4 => c
    | _,_ => a)
  have hb : k+x+(k+y)+(k+z)-(k+a)-(k+c) = k+b := by dsimp [b,a,c]; omega
  rw [hb,show k+b-(k+a)=b-a by omega, show k+c-(k+a)=c-a by omega]
  split <;> rfl

theorem marker_mem (x y z : Nat) : marker x y z = x ∨ marker x y z = y ∨ marker x y z = z := by
  generalize hm : marker x y z = m
  unfold marker at hm
  dsimp only at hm
  split at hm <;> omega

def smallUpdate (p d : Nat) : Nat := (p+d)/2+2+3*((p+d)%2)

theorem active_shift (a d u : Nat) (ha : 2 ≤ a) :
    (trans (a+d) (some (.active u))).1 = (a+u-2)/2+smallUpdate ((a+u-2)%2) d := by
  unfold smallUpdate
  simp only [trans]
  split <;> omega

/-- A tiny finite check (2*6^3 input tuples) of the distinguished-element
    table. This is kernel reduction, not a native_decide axiom. -/
theorem marker_small : ∀ (p : Fin 2) (x y z : Fin 6),
    x.val ≠ y.val → y.val ≠ z.val → z.val ≠ x.val →
    smallUpdate p.val x.val ≠ smallUpdate p.val y.val →
    smallUpdate p.val y.val ≠ smallUpdate p.val z.val →
    smallUpdate p.val z.val ≠ smallUpdate p.val x.val →
    marker (smallUpdate p.val x.val) (smallUpdate p.val y.val) (smallUpdate p.val z.val) =
      smallUpdate p.val (marker x.val y.val z.val) := by decide

theorem marker_active (x y z u : Nat)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hxy : Near 5 x y) (hyz : Near 5 y z) (hzx : Near 5 z x)
    (dxy : x ≠ y) (dyz : y ≠ z) (dzx : z ≠ x)
    (exy : (trans x (some (.active u))).1 ≠ (trans y (some (.active u))).1)
    (eyz : (trans y (some (.active u))).1 ≠ (trans z (some (.active u))).1)
    (ezx : (trans z (some (.active u))).1 ≠ (trans x (some (.active u))).1) :
    marker (trans x (some (.active u))).1 (trans y (some (.active u))).1
      (trans z (some (.active u))).1 = (trans (marker x y z) (some (.active u))).1 := by
  let a := min x (min y z)
  have ha : 2 ≤ a := by dsimp [a]; omega
  let X : Fin 6 := ⟨x-a, by unfold Near at *; dsimp [a]; omega⟩
  let Y : Fin 6 := ⟨y-a, by unfold Near at *; dsimp [a]; omega⟩
  let Z : Fin 6 := ⟨z-a, by unfold Near at *; dsimp [a]; omega⟩
  let p : Fin 2 := ⟨(a+u-2)%2, by omega⟩
  have xeq : a+X.val = x := by dsimp [X,a]; omega
  have yeq : a+Y.val = y := by dsimp [Y,a]; omega
  have zeq : a+Z.val = z := by dsimp [Z,a]; omega
  simp only [← xeq,← yeq,← zeq] at dxy dyz dzx exy eyz ezx ⊢
  rw [marker_translate,active_shift a X.val u ha,active_shift a Y.val u ha,
    active_shift a Z.val u ha,active_shift a (marker X.val Y.val Z.val) u ha,
    marker_translate]
  rw [active_shift a X.val u ha,active_shift a Y.val u ha] at exy
  rw [active_shift a Y.val u ha,active_shift a Z.val u ha] at eyz
  rw [active_shift a Z.val u ha,active_shift a X.val u ha] at ezx
  have hm := marker_small p X Y Z (by omega) (by omega) (by omega)
    (by dsimp [p]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega)
  exact congrArg ((a+u-2)/2+·) hm

theorem trans_lower (x : Nat) (s : Option Signal) (hx : 2 ≤ x) : 2 ≤ (trans x s).1 := by
  cases s with
  | none => exact hx
  | some s =>
    cases s with
    | passive v => simp [trans]; omega
    | active u => simp [trans]; split <;> omega

theorem block_lower (x : Nat) (w : List (Option Signal)) (hx : 2 ≤ x) : 2 ≤ stateBlock x w := by
  induction w generalizing x with
  | nil => exact hx
  | cons s w ih => rw [stateBlock_cons]; exact ih _ (trans_lower x s hx)

theorem marker_trans (x y z : Nat) (s : Option Signal)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hxy : Near 5 x y) (hyz : Near 5 y z) (hzx : Near 5 z x)
    (dxy : x ≠ y) (dyz : y ≠ z) (dzx : z ≠ x)
    (exy : (trans x s).1 ≠ (trans y s).1)
    (eyz : (trans y s).1 ≠ (trans z s).1)
    (ezx : (trans z s).1 ≠ (trans x s).1) :
    marker (trans x s).1 (trans y s).1 (trans z s).1 = (trans (marker x y z) s).1 := by
  cases s with
  | none => rfl
  | some s =>
    cases s with
    | passive v => simp [trans,Nat.add_comm _ v,marker_translate]
    | active u => exact marker_active x y z u hx hy hz hxy hyz hzx dxy dyz dzx exy eyz ezx

theorem marker_block (x y z : Nat) (w : List (Option Signal))
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hxy : Near 5 x y) (hyz : Near 5 y z) (hzx : Near 5 z x)
    (exy : stateBlock x w ≠ stateBlock y w)
    (eyz : stateBlock y w ≠ stateBlock z w)
    (ezx : stateBlock z w ≠ stateBlock x w) :
    marker (stateBlock x w) (stateBlock y w) (stateBlock z w) = stateBlock (marker x y z) w := by
  induction w generalizing x y z with
  | nil => rfl
  | cons s w ih =>
    rw [stateBlock_cons,stateBlock_cons,stateBlock_cons,stateBlock_cons]
    simp only [stateBlock_cons] at exy eyz ezx
    have dxy : (trans x s).1 ≠ (trans y s).1 := fun h => exy (by rw [h])
    have dyz : (trans y s).1 ≠ (trans z s).1 := fun h => eyz (by rw [h])
    have dzx : (trans z s).1 ≠ (trans x s).1 := fun h => ezx (by rw [h])
    rw [ih _ _ _ (trans_lower x s hx) (trans_lower y s hy) (trans_lower z s hz)
      (trans_near 5 x y s (by decide) hxy) (trans_near 5 y z s (by decide) hyz)
      (trans_near 5 z x s (by decide) hzx) exy eyz ezx]
    rw [marker_trans x y z s hx hy hz hxy hyz hzx
      (fun h => dxy (by rw [h])) (fun h => dyz (by rw [h])) (fun h => dzx (by rw [h])) dxy dyz dzx]

/-- Every finite period word containing an active update rules out a
    genuine three-cycle, for arbitrary (not merely authentic) states ≥ 2. -/
theorem no_three_cycle (x y z : Nat) (w : List (Option Signal))
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (dxy : x ≠ y) (dyz : y ≠ z) (dzx : z ≠ x)
    (xy : stateBlock x w = y) (yz : stateBlock y w = z) (zx : stateBlock z w = x)
    (ha : ∃ s ∈ w, active s = true) : False := by
  have fx : iterateBlock w 3 x = x := by simp [iterateBlock,xy,yz,zx]
  have fy : iterateBlock w 3 y = y := by simp [iterateBlock,xy,yz,zx]
  have fz : iterateBlock w 3 z = z := by simp [iterateBlock,xy,yz,zx]
  have hxy := fixed_iterate_near x y 2 w fx fy ha
  have hyz := fixed_iterate_near y z 2 w fy fz ha
  have hzx := fixed_iterate_near z x 2 w fz fx ha
  have hm := marker_block x y z w hx hy hz hxy hyz hzx
    (by rw [xy,yz]; exact dyz) (by rw [yz,zx]; exact dzx) (by rw [zx,xy]; exact dxy)
  rw [xy,yz,zx,← marker_rotate x y z] at hm
  rcases marker_mem x y z with h | h | h <;> rw [h] at hm <;> omega

theorem iterate_add (w : List (Option Signal)) (i j x : Nat) :
    iterateBlock w (i+j) x = iterateBlock w j (iterateBlock w i x) := by
  induction i generalizing x with
  | zero => simp [iterateBlock]
  | succ i ih =>
    rw [show i+1+j=(i+j)+1 by omega]
    exact ih (stateBlock x w)

theorem iterate_lower (w : List (Option Signal)) (n x : Nat) (hx : 2 ≤ x) :
    2 ≤ iterateBlock w n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih _ (block_lower x w hx)

def ExactPeriod (w : List (Option Signal)) (x p : Nat) : Prop :=
  0 < p ∧ iterateBlock w p x = x ∧
  ∀ n, 0 < n → n < p → iterateBlock w n x ≠ x

theorem exact_period_distinct {w : List (Option Signal)} {x p i j : Nat}
    (hp : ExactPeriod w x p) (hij : i < j) (hj : j < p) :
    iterateBlock w i x ≠ iterateBlock w j x := by
  intro he
  have h := congrArg (iterateBlock w (p-j)) he
  rw [← iterate_add,← iterate_add,show j+(p-j)=p by omega,hp.2.1] at h
  exact hp.2.2 (i+(p-j)) (by omega) (by omega) h

theorem iterate_fixed {w : List (Option Signal)} {x p : Nat}
    (hp : iterateBlock w p x = x) (i : Nat) :
    iterateBlock w p (iterateBlock w i x) = iterateBlock w i x := by
  rw [← iterate_add,Nat.add_comm,iterate_add,hp]

theorem exact_period_le_six (w : List (Option Signal)) (x p : Nat)
    (hp : ExactPeriod w x p) (ha : ∃ s ∈ w, active s = true) : p ≤ 6 := by
  let l := (List.range p).map (fun i => iterateBlock w i x)
  have hl : l.length = p := by simp [l]
  have hne : l ≠ [] := by intro h; rw [h] at hl; simp at hl; have := hp.1; omega
  let m := l.min hne
  have hm : m ∈ l := List.min_mem hne
  have nd : l.Nodup := by
    unfold l List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    exact exact_period_distinct hp hij (by simpa using hj)
  have hs : l ⊆ List.range' m 6 := by
    intro y hy
    have hmy : m ≤ y := List.min_le_of_mem hy
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hy
    obtain ⟨j,hj,hme⟩ := List.mem_map.mp hm
    have py := iterate_fixed hp.2.1 i
    have pm := iterate_fixed hp.2.1 j
    rw [he] at py
    rw [hme] at pm
    have pe : p = (p-1)+1 := by have := hp.1; omega
    rw [pe] at py pm
    have hn := fixed_iterate_near y m (p-1) w py pm ha
    apply List.mem_range'.mpr
    exact ⟨y-m, by unfold Near at hn; omega, by omega⟩
  have h := nd.length_le_of_subset hs
  simpa [hl] using h

theorem stateBlock_append (x : Nat) (a b : List (Option Signal)) :
    stateBlock x (a++b) = stateBlock (stateBlock x a) b := by
  simp [stateBlock,block_append]

theorem exact_period_not_three (w : List (Option Signal)) (x : Nat)
    (hx : 2 ≤ x) (hp : ExactPeriod w x 3)
    (ha : ∃ s ∈ w, active s = true) : False := by
  let y := stateBlock x w
  let z := stateBlock y w
  have hxy : x ≠ y := Ne.symm (hp.2.2 1 (by decide) (by decide))
  have hxz : x ≠ z := Ne.symm (hp.2.2 2 (by decide) (by decide))
  have hyz : y ≠ z := exact_period_distinct hp (i:=1) (j:=2) (by decide) (by decide)
  exact no_three_cycle x y z w hx (block_lower x w hx) (block_lower y w (block_lower x w hx))
    hxy hyz hxz.symm rfl rfl hp.2.1 ha

theorem exact_period_not_six (w : List (Option Signal)) (x : Nat)
    (hx : 2 ≤ x) (hp : ExactPeriod w x 6)
    (ha : ∃ s ∈ w, active s = true) : False := by
  let y := iterateBlock w 2 x
  let z := iterateBlock w 4 x
  have hxy : x ≠ y := Ne.symm (hp.2.2 2 (by decide) (by decide))
  have hxz : x ≠ z := Ne.symm (hp.2.2 4 (by decide) (by decide))
  have hyz : y ≠ z := exact_period_distinct hp (i:=2) (j:=4) (by decide) (by decide)
  have xy : stateBlock x (w++w) = y := by rw [stateBlock_append]; rfl
  have yz : stateBlock y (w++w) = z := by
    rw [stateBlock_append]
    rfl
  have zx : stateBlock z (w++w) = x := by
    rw [stateBlock_append]
    exact hp.2.1
  have ha' : ∃ s ∈ w++w, active s = true := by
    obtain ⟨s,hs,hsa⟩ := ha
    exact ⟨s,List.mem_append_left _ hs,hsa⟩
  exact no_three_cycle x y z (w++w) hx (iterate_lower w 2 x hx) (iterate_lower w 4 x hx)
    hxy hyz hxz.symm xy yz zx ha'

/-- Universal multiplier restriction. Every minimal positive period of a
    level driven by a repeating input word with an active signal belongs to
    {1,2,4,5}; this does not depend on the word's length or carry magnitudes. -/
theorem period_multipliers (w : List (Option Signal)) (x p : Nat)
    (hx : 2 ≤ x) (hp : ExactPeriod w x p)
    (ha : ∃ s ∈ w, active s = true) : p=1 ∨ p=2 ∨ p=4 ∨ p=5 := by
  have hle := exact_period_le_six w x p hp ha
  have hpos := hp.1
  have h3 : p ≠ 3 := by intro h; subst p; exact exact_period_not_three w x hx hp ha
  have h6 : p ≠ 6 := by intro h; subst p; exact exact_period_not_six w x hx hp ha
  omega

end G16
