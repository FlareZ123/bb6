import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLDR0
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def tab : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨false,false,3⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | _,_ => none

def P : List Bool := [true,true,false,false]
def X : List Bool := [true,true,false,true]
def Y : List Bool := [true,false]
def H : List Bool := [false,true,false,false,true,false,false]
def I : List Bool := [false,true,true,true]
def J : List Bool := [false,true,true,true,true,true,true]
def G : List Bool := P ++ P ++ H
def V : List Bool := P ++ Y ++ H
def K : List Bool := X ++ H
def S : List Bool := J ++ I ++ I
def T1 : List Bool := [false,true]
def T2 : List Bool := [false,true,false,false,true]
def T3 : List Bool := [false,true,false,false,true,false,true,false,true]
def Z (n : Nat) : List Bool := rep [false] n

def F (L R : List Bool) : Z0 := ⟨1,false::L,R⟩
def U (L R : List Bool) : Z0 := ⟨1,[true,true,true]++L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def B (R : List Bool) : Z0 := ⟨1,[],R⟩

-- The Bool index is true iff at least one nonterminal atom is present.
-- The three guarded atoms must be followed by a nonterminal word.
inductive Lang : Bool → List Bool → Prop
  | e0 (n : Nat) : Lang false (Z n)
  | e1 (n : Nat) : Lang false (T1 ++ Z n)
  | e2 (n : Nat) : Lang false (T2 ++ Z n)
  | e3 (n : Nat) : Lang false (T3 ++ Z n)
  | p {b R} : Lang b R → Lang true (P ++ R)
  | x {b R} : Lang b R → Lang true (X ++ R)
  | y {b R} : Lang b R → Lang true (Y ++ R)
  | k {R} : Lang true R → Lang true (K ++ R)
  | v {R} : Lang true R → Lang true (V ++ R)
  | g {R} : Lang true R → Lang true (G ++ R)

inductive Stack : List Bool → Prop
  | nil : Stack []
  | p {L} : Stack L → Stack (I ++ L)
  | g {L} : Stack L → Stack (S ++ L)

-- Every bridge is a literal kernel reduction with arbitrary untouched tails.
theorem scanP (L R : List Bool) :
  run0 tab 4 (F L (P++R)) = some (F (I++L) R) := rfl
theorem scanG (L R : List Bool) :
  run0 tab 19 (F L (G++R)) = some (F (S++L) R) := rfl
theorem stopX (L R : List Bool) :
  run0 tab 6 (F L (X++R)) = some (U L (Y++R)) := rfl
theorem stopY (L R : List Bool) :
  run0 tab 5 (F L (Y++R)) = some (D L ([true,false,false]++R)) := rfl
theorem stopK (L R : List Bool) :
  run0 tab 6 (F L (K++R)) = some (U L (Y++H++R)) := rfl
theorem stopV (L R : List Bool) :
  run0 tab 10 (F L (V++R)) = some (U L (P++H++R)) := rfl
theorem uP (L R : List Bool) :
  run0 tab 4 (U (I++L) R) = some (U L (P++R)) := rfl
theorem uG (L R : List Bool) :
  run0 tab 21 (U (S++L) R) = some (U L (K++P++R)) := rfl
theorem dP (L R : List Bool) :
  run0 tab 1 (D (I++L) R) = some (U L (true::R)) := rfl
theorem dG (L R : List Bool) :
  run0 tab 18 (D (S++L) R) = some (U L (K++true::R)) := rfl
theorem uFin (R : List Bool) :
  run0 tab 4 (U [] R) = some (B (P++R)) := rfl
theorem dFin (R : List Bool) :
  run0 tab 1 (D [] R) = some (B (true::R)) := rfl

-- Terminal bridge consumes one I block. Padding is explicitly included.
theorem terminal0 (L : List Bool) (n : Nat) :
    ∃ R, run0 tab 19 (F (I++L) (Z n)) = some (D L R) ∧ Lang true (true::R) := by
  cases n with
  | zero => exact ⟨_,rfl,Lang.x (Lang.e1 3)⟩
  | succ n => cases n with
    | zero => exact ⟨_,rfl,Lang.x (Lang.e1 3)⟩
    | succ n => cases n with
      | zero => exact ⟨_,rfl,Lang.x (Lang.e1 3)⟩
      | succ n => exact ⟨_,rfl,Lang.x (Lang.e1 (n+3))⟩
theorem terminal1 (L : List Bool) (n : Nat) :
    ∃ R, run0 tab 25 (F (I++L) (T1++Z n)) = some (D L R) ∧ Lang true (true::R) := by
  cases n with
  | zero => exact ⟨_,rfl,Lang.x (Lang.e2 2)⟩
  | succ n => cases n with
    | zero => exact ⟨_,rfl,Lang.x (Lang.e2 2)⟩
    | succ n => cases n with
      | zero => exact ⟨_,rfl,Lang.x (Lang.e2 2)⟩
      | succ n => exact ⟨_,rfl,Lang.x (Lang.e2 (n+2))⟩
theorem terminal2 (L : List Bool) (n : Nat) :
    ∃ R, run0 tab 43 (F (I++L) (T2++Z n)) = some (D L R) ∧ Lang true (true::R) := by
  cases n with
  | zero => exact ⟨_,rfl,Lang.x (Lang.e3 3)⟩
  | succ n => cases n with
    | zero => exact ⟨_,rfl,Lang.x (Lang.e3 3)⟩
    | succ n => cases n with
      | zero => exact ⟨_,rfl,Lang.x (Lang.e3 3)⟩
      | succ n => cases n with
        | zero => exact ⟨_,rfl,Lang.x (Lang.e3 3)⟩
        | succ n => cases n with
          | zero => exact ⟨_,rfl,Lang.x (Lang.e3 3)⟩
          | succ n => exact ⟨_,rfl,Lang.x (Lang.e3 (n+3))⟩
theorem terminal3 (L : List Bool) (n : Nat) :
    ∃ R, run0 tab 29 (F (I++L) (T3++Z n)) = some (D L R) ∧ Lang true (true::R) :=
  ⟨_,rfl,Lang.k (Lang.y (Lang.e1 n))⟩

-- A reverse U frame owes one P to its right word. A reverse D frame owes
-- one 1. These exact debts are necessary for the guarded K/V/G atoms.
theorem revU {L : List Bool} (hs : Stack L) (R : List Bool)
    (hr : Lang true (P++R)) :
    ∃ t W, 0<t ∧ run0 tab t (U L R) = some (B W) ∧ Lang true W := by
  induction hs generalizing R with
  | nil => exact ⟨4,_,by decide,uFin R,hr⟩
  | @p L h ih =>
    obtain ⟨t,W,ht,hw,hg⟩ := ih (P++R) (Lang.p hr)
    exact ⟨4+t,W,by omega,join0 (uP L R) hw,hg⟩
  | @g L h ih =>
    obtain ⟨t,W,ht,hw,hg⟩ := ih (K++P++R) (Lang.p (Lang.k hr))
    exact ⟨21+t,W,by omega,join0 (uG L R) hw,hg⟩

theorem revD {L : List Bool} (hs : Stack L) (R : List Bool)
    (hr : Lang true (true::R)) :
    ∃ t W, 0<t ∧ run0 tab t (D L R) = some (B W) ∧ Lang true W := by
  cases hs with
  | nil => exact ⟨1,_,by decide,dFin R,hr⟩
  | @p L h =>
    obtain ⟨t,W,ht,hw,hg⟩ := revU h (true::R) (Lang.p hr)
    exact ⟨1+t,W,by omega,join0 (dP L R) hw,hg⟩
  | @g L h =>
    obtain ⟨t,W,ht,hw,hg⟩ := revU h (K++true::R) (Lang.p (Lang.k hr))
    exact ⟨18+t,W,by omega,join0 (dG L R) hw,hg⟩

theorem finishTerminal {L R : List Bool} {t : Nat} (hs : Stack L)
    (h : ∃ R', run0 tab t (F (I++L) R) = some (D L R') ∧ Lang true (true::R')) :
    ∃ n W, 0<n ∧ run0 tab n (F (I++L) R) = some (B W) ∧ Lang true W := by
  obtain ⟨R',hr,hg⟩ := h
  obtain ⟨n,W,hn,hw,hW⟩ := revD hs R' hg
  exact ⟨t+n,W,by omega,join0 hr hw,hW⟩

theorem forward {b : Bool} {R : List Bool} (h : Lang b R) (L : List Bool)
    (hs : Stack L) (guard : b = true ∨ ∃ K, L = I++K ∧ Stack K) :
    ∃ t W, 0<t ∧ run0 tab t (F L R) = some (B W) ∧ Lang true W := by
  induction h generalizing L with
  | e0 n =>
    rcases guard with h|⟨K,rfl,hK⟩
    · cases h
    · exact finishTerminal hK (terminal0 K n)
  | e1 n =>
    rcases guard with h|⟨K,rfl,hK⟩
    · cases h
    · exact finishTerminal hK (terminal1 K n)
  | e2 n =>
    rcases guard with h|⟨K,rfl,hK⟩
    · cases h
    · exact finishTerminal hK (terminal2 K n)
  | e3 n =>
    rcases guard with h|⟨K,rfl,hK⟩
    · cases h
    · exact finishTerminal hK (terminal3 K n)
  | @p b R h ih =>
    obtain ⟨t,W,ht,hw,hW⟩ := ih (I++L) (Stack.p hs) (Or.inr ⟨L,rfl,hs⟩)
    exact ⟨4+t,W,by omega,join0 (scanP L R) hw,hW⟩
  | @g R h ih =>
    obtain ⟨t,W,ht,hw,hW⟩ := ih (S++L) (Stack.g hs) (Or.inl rfl)
    exact ⟨19+t,W,by omega,join0 (scanG L R) hw,hW⟩
  | @x b R h ih =>
    obtain ⟨t,W,ht,hw,hW⟩ := revU hs (Y++R) (Lang.p (Lang.y h))
    exact ⟨6+t,W,by omega,join0 (stopX L R) hw,hW⟩
  | @y b R h ih =>
    obtain ⟨t,W,ht,hw,hW⟩ := revD hs ([true,false,false]++R) (Lang.p h)
    exact ⟨5+t,W,by omega,join0 (stopY L R) hw,hW⟩
  | @k R h ih =>
    obtain ⟨t,W,ht,hw,hW⟩ := revU hs (Y++H++R) (Lang.v h)
    exact ⟨6+t,W,by omega,join0 (stopK L R) hw,hW⟩
  | @v R h ih =>
    obtain ⟨t,W,ht,hw,hW⟩ := revU hs (P++H++R) (Lang.g h)
    exact ⟨10+t,W,by omega,join0 (stopV L R) hw,hW⟩

theorem next {R : List Bool} (h : Lang true R) :
    ∃ t W, 0<t ∧ run0 tab t (B R) = some (B W) ∧ Lang true W := by
  obtain ⟨t,W,ht,hw,hW⟩ := forward h [] Stack.nil (Or.inl rfl)
  cases t with
  | zero => omega
  | succ t => exact ⟨t+1,W,ht,hw,hW⟩

theorem seed : run0 tab 12 ⟨0,[],[]⟩ = some (B (X++Z 2)) := rfl

theorem prefixes (n : Nat) :
    ∃ t R, n ≤ t ∧ run0 tab t ⟨0,[],[]⟩ = some (B R) ∧ Lang true R := by
  induction n with
  | zero => exact ⟨12,_,by omega,seed,Lang.x (Lang.e0 2)⟩
  | succ n ih =>
    obtain ⟨t,R,ht,hr,hg⟩ := ih
    obtain ⟨s,W,hs,hw,hW⟩ := next hg
    exact ⟨t+s,W,by omega,join0 hr hw,hW⟩

theorem never (m : Machine) (hm : compatible tab m) : NeverHalts m := by
  intro a
  obtain ⟨t,R,ha,hr,_⟩ := prefixes a
  have hz : (zrun tab t BB6Coverage.Agent31Pump.start).map project = some (B R) :=
    (run_project tab t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun tab t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound tab m hm t BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent32Raw30OneREZeroLDR0
