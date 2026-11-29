import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child033Counter6
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def P : List Bool := [false,true,false,false]
def Q : List Bool := [true,true,false,true]
def W : List Bool := [true,false,false,true]
def S0 : List Bool := [false,false]
def S1 : List Bool := [false,true,true,true,false,false]
def S2 : List Bool := [false,true,false,true,false,false]
inductive Tail where | plain | ones | alt
  deriving DecidableEq, Repr

def next : Tail → Tail
  | .plain => .alt
  | .ones => .plain
  | .alt => .ones

def R (n : Nat) : Tail → List Bool
  | .plain => rep P (n+1) ++ S0
  | .ones => rep P n ++ S1
  | .alt => rep P n ++ S2

def B (l r : List Bool) : Z0 := ⟨1,l,r⟩
def Reach (a b : Z0) : Prop := ∃ k, run0 table k a = some b

theorem Reach.trans {a b c : Z0} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := g
  exact ⟨i+j,join0 hi hj⟩

theorem sweepOne (L T : List Bool) :
    run0 table 4 (B (false::L) (P++T)) = some (B (false::(Q++L)) T) := by rfl

theorem sweep (n : Nat) (L T : List Bool) :
    run0 table (4*n) (B (false::L) (rep P n++T)) = some (B (false::(rep Q n++L)) T) := by
  simpa [B] using sweepR table 1 [false] [] P Q 4 (fun L T => sweepOne L T) n L T

theorem rewriteOne (L T : List Bool) :
    run0 table 4 (B (true::(Q++L)) T) = some (B (false::(W++L)) T) := by rfl

theorem turn0 (L : List Bool) :
    run0 table 16 (B (false::(Q++L)) S0) = some (B (true::L) (R 0 .alt)) := by rfl

theorem turn1 (L : List Bool) :
    run0 table 10 (B (false::L) S1) = some (B (true::L) (R 0 .plain)) := by rfl

theorem turn2 (L : List Bool) :
    run0 table 22 (B (false::L) S2) = some (B (true::L) (R 0 .ones)) := by rfl

theorem turn (n : Nat) (s : Tail) (L : List Bool) :
    Reach (B (false::L) (R n s)) (B (true::(rep Q n++L)) (R 0 (next s))) := by
  cases s with
  | plain =>
    have h1 := sweep (n+1) L S0
    have h2 : run0 table 16 (B (false::(rep Q (n+1)++L)) S0) =
        some (B (true::(rep Q n++L)) (R 0 .alt)) := by
      simpa only [rep,List.append_assoc] using turn0 (rep Q n++L)
    exact ⟨4*(n+1)+16, join0 h1 h2⟩
  | ones => exact ⟨4*n+10,join0 (sweep n L S1) (turn1 (rep Q n++L))⟩
  | alt => exact ⟨4*n+22,join0 (sweep n L S2) (turn2 (rep Q n++L))⟩

theorem carry (L T : List Bool) :
    run0 table 4 (B (true::(W++L)) T) = some (B (true::L) (P++T)) := by rfl

theorem R_succ (n : Nat) (s : Tail) : R (n+1) s = P++R n s := by
  cases s <;> simp [R,rep,List.append_assoc]

theorem clearMany (bound : Nat)
    (H : ∀ j, j < bound → ∀ s L, ∃ s', Reach
      (B (true::(Q++L)) (R j s)) (B (true::L) (R (j+1) s')))
    (n j : Nat) (h : j+n ≤ bound) (s : Tail) (L : List Bool) :
    ∃ s', Reach (B (true::(rep Q n++L)) (R j s))
      (B (true::L) (R (j+n) s')) := by
  induction n generalizing j s with
  | zero => exact ⟨s,0,by simp [run0,rep]⟩
  | succ n ih =>
    obtain ⟨s1,h1⟩ := H j (by omega) s (rep Q n++L)
    obtain ⟨s2,h2⟩ := ih (j+1) (by omega) s1
    refine ⟨s2, ?_⟩
    have hh := h1.trans h2
    simpa only [rep,List.append_assoc,show j+1+n=j+(n+1) by omega] using hh

theorem clear (n : Nat) (s : Tail) (L : List Bool) :
    ∃ s', Reach (B (true::(Q++L)) (R n s)) (B (true::L) (R (n+1) s')) := by
  induction n using Nat.strongRecOn generalizing s L with
  | ind n ih =>
    have h1 : Reach (B (true::(Q++L)) (R n s)) (B (false::(W++L)) (R n s)) := ⟨4,rewriteOne L (R n s)⟩
    have h2 := turn n s (W++L)
    obtain ⟨s',h3⟩ := clearMany n ih n 0 (by omega) (next s) (W++L)
    have h3' : Reach (B (true::(rep Q n++(W++L))) (R 0 (next s)))
        (B (true::(W++L)) (R n s')) := by simpa only [Nat.zero_add] using h3
    have h4 : Reach (B (true::(W++L)) (R n s')) (B (true::L) (R (n+1) s')) := by
      exact ⟨4,by simpa only [R_succ] using carry L (R n s')⟩
    exact ⟨s', ((h1.trans h2).trans h3').trans h4⟩

theorem sweepEmptyOne (T : List Bool) :
    run0 table 4 (B [] (P++T)) = some (B (false::Q) T) := by rfl

theorem sweepEmpty (n : Nat) (T : List Bool) :
    run0 table (4*(n+1)) (B [] (rep P (n+1)++T)) =
      some (B (false::rep Q (n+1)) T) := by
  have h1 := sweepEmptyOne (rep P n++T)
  have h2 := sweep n Q T
  have hh := join0 h1 h2
  have hc : 4*(n+1)=4+4*n := by omega
  simpa only [hc,rep,List.append_assoc,rep_snoc] using hh

theorem turnEmpty (n : Nat) (s : Tail) :
    ∃ k, 0<k ∧ run0 table k (B [] (R n s)) =
      some (B (true::rep Q n) (R 0 (next s))) := by
  cases s with
  | plain =>
    have h1 := sweepEmpty n S0
    have h2 : run0 table 16 (B (false::rep Q (n+1)) S0) =
        some (B (true::rep Q n) (R 0 .alt)) := by
      simpa only [rep,List.append_nil] using turn0 (rep Q n)
    exact ⟨4*(n+1)+16,by omega,join0 h1 h2⟩
  | ones =>
    cases n with
    | zero => exact ⟨10,by decide,rfl⟩
    | succ n =>
      have h1 := sweepEmpty n S1
      exact ⟨4*(n+1)+10,by omega,join0 h1 (turn1 (rep Q (n+1)))⟩
  | alt =>
    cases n with
    | zero => exact ⟨22,by decide,rfl⟩
    | succ n =>
      have h1 := sweepEmpty n S2
      exact ⟨4*(n+1)+22,by omega,join0 h1 (turn2 (rep Q (n+1)))⟩

theorem reset (T : List Bool) : run0 table 2 (B [true] T) = some (B [false,true] T) := by rfl
theorem exit (T : List Bool) : run0 table 4 (B [true,true] T) = some (B [] (P++T)) := by rfl

theorem growth (n : Nat) (s : Tail) :
    ∃ s' k, 0<k ∧ run0 table k (B [] (R n s)) = some (B [] (R (n+1) s')) := by
  obtain ⟨i,hi,h1⟩ := turnEmpty n s
  obtain ⟨s1,j,h2⟩ := clearMany n (fun j _ => clear j) n 0 (by omega) (next s) []
  have h2' : run0 table j (B (true::rep Q n) (R 0 (next s))) =
      some (B [true] (R n s1)) := by simpa only [List.append_nil,Nat.zero_add] using h2
  have h3 := reset (R n s1)
  obtain ⟨k,h4⟩ := turn n s1 [true]
  obtain ⟨s2,l,h5⟩ := clearMany n (fun j _ => clear j) n 0 (by omega) (next s1) [true]
  have h5' : run0 table l (B (true::(rep Q n++[true])) (R 0 (next s1))) =
      some (B [true,true] (R n s2)) := by simpa only [Nat.zero_add] using h5
  have h6 : run0 table 4 (B [true,true] (R n s2)) = some (B [] (R (n+1) s2)) := by
    simpa only [R_succ] using exit (R n s2)
  exact ⟨s2,i+j+2+k+l+4,by omega,join0 (join0 (join0 (join0 (join0 h1 h2') h3) h4) h5') h6⟩

noncomputable def phase : Nat → Tail
  | 0 => .ones
  | n+1 => Classical.choose (growth n (phase n))
noncomputable def family (n : Nat) : Z0 := B [] (R n (phase n))
noncomputable def cost (n : Nat) : Nat := Classical.choose (Classical.choose_spec (growth n (phase n)))

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 15 cost _ _ _ m hm
  · rfl
  · intro n; exact (Classical.choose_spec (Classical.choose_spec (growth n (phase n)))).1
  · intro n; exact (Classical.choose_spec (Classical.choose_spec (growth n (phase n)))).2

#print axioms clear
#print axioms growth
#print axioms never
end BB6.Agent36Raw41Child033Counter6
