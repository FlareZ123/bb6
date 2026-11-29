import Extra25Local

namespace BB6.Agent5Extra25
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
open BB6Coverage.Agent47H081 (WordEq ZEq word_refl word_symm word_cons word_append_zeros zeq_refl zeq_symm zeq_trans run0_eq)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Even (v : Bool) (k : Nat) : Prop :=
  ∀ (P : List Bool) (t : Nat) (B : List Bool),
    Reach v (D (O t++false::P) (3*k) B) (D (true::P) (t+3*k) B)

def Odd (v : Bool) (k : Nat) : Prop :=
  ∀ (P : List Bool) (t j : Nat) (B : List Bool),
    Reach v (D (O t++false::P) (3*k+1) (O j++false::B))
      (D (true::P) (t+3*k+2+2*j) B)

theorem odd0 (v : Bool) : Odd v 0 := by
  intro P t j B
  exact pop v P B t j

theorem even1 (v : Bool) : Even v 1 := by
  intro P t B
  have h := push_one v false (O t++false::P) B
  have g := pop v P B (t+1) 0
  exact trans h g

theorem odd1 (v : Bool) : Odd v 1 := by
  intro P t j B
  have h := push_one v true (O t++false::P) (O j++false::B)
  have g := pop v P B (t+1) (j+1)
  have H := trans h g
  simpa only [show t+1+2+2*(j+1)=t+3*1+2+2*j by omega] using H

/-- Collapse each of the pending length-two runs (now length three after
    the previous return), using only already established smaller even laws. -/
theorem unwind (v : Bool) (N : Nat)
    (small : ∀ i, 0<i → i<N → Even v i)
    (a i : Nat) (L B : List Bool) {z : Z0}
    (hi : 0<i) (hb : i+a≤N)
    (h : Reach v z (D (true::(rep W a++false::L)) (3*i) B)) :
    Reach v z (D (true::false::L) (3*(i+a)) B) := by
  induction a generalizing i with
  | zero => simpa only [rep,List.nil_append,Nat.add_zero] using h
  | succ a ih =>
    have g := small i hi (by omega) (rep W a++false::L) 3 B
    have g' : Reach v (D (true::(rep W (a+1)++false::L)) (3*i) B)
        (D (true::(rep W a++false::L)) (3*(i+1)) B) := by
      rw [show 3*(i+1)=3+3*i by omega]
      exact g
    have H := ih (i+1) (by omega) (by omega) (trans h g')
    simpa only [show i+1+a=i+(a+1) by omega] using H

theorem middle (v s : Bool) (k : Nat) (L B : List Bool)
    (small : ∀ i, 0<i → i<k+2 → Even v i) :
    Reach v (D L (3*(k+2)+bit s) B) (D (true::L) (3*(k+1)+1) (s::B)) := by
  have h := push_many v s k L B
  have h' := unwind v (k+1) (fun i hi hb => small i hi (by omega))
    k 1 L (s::B) (by omega) (by omega) h
  have h'' : Reach v (D L (3*(k+2)+bit s) B)
      (D (true::false::L) (3*(k+1)) (s::B)) := by
    simpa only [show 1+k=k+1 by omega] using h'
  have g := small (k+1) (by omega) (by omega) L 1 (s::B)
  have H := trans h'' g
  simpa only [show 1+3*(k+1)=3*(k+1)+1 by omega] using H

/-- The two return laws are proved simultaneously by strong induction.
    No assumption is made that the output run length is safe. -/
theorem laws (v : Bool) (k : Nat) : (0<k → Even v k) ∧ Odd v k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      exact ⟨fun h => False.elim (by omega),odd0 v⟩
    | succ k =>
      cases k with
      | zero => exact ⟨fun _ => even1 v,odd1 v⟩
      | succ k =>
        have small : ∀ i, 0<i → i<k+2 → Even v i :=
          fun i hi hb => (ih i hb).1 hi
        have oddPrev : Odd v (k+1) := (ih (k+1) (by omega)).2
        constructor
        · intro _ P t B
          have h := middle v false k (O t++false::P) B small
          have g := oddPrev P (t+1) 0 B
          have H := trans h g
          simpa only [bit,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.mul_zero,
            show t+1+3*(k+1)+2+2*0=t+3*(k+2) by omega] using H
        · intro P t j B
          have h := middle v true k (O t++false::P) (O j++false::B) small
          have g := oddPrev P (t+1) (j+1) B
          have H := trans h g
          simpa only [bit,ite_true,
            show t+1+3*(k+1)+2+2*(j+1)=t+3*(k+2)+2+2*j by omega] using H

/-- Only trailing blanks may be omitted; no tape contents are identified
    except via the existing observationally sound padding relation. -/
theorem leftPad (n : Nat) (B : List Bool) :
    ZEq (D [true,false] n B) (D [true] n B) := by
  unfold D atD
  exact ⟨rfl,word_cons _ (word_cons false (word_symm (word_append_zeros [true] 1))),word_refl _⟩

theorem rightPad (L : List Bool) (n : Nat) :
    ZEq (D L (n+1) [false]) (D L (n+1) []) := by
  refine ⟨rfl,word_refl _,?_⟩
  change WordEq (O n++[false,false,false]) (O n++[false,false])
  exact word_symm (by simpa only [List.append_assoc] using
    word_append_zeros (O n++[false,false]) 1)

def family (k : Nat) : Z0 := D [true] (3*k+1) []

theorem grow (v : Bool) (k : Nat) : Reach v (family k) (family (k+1)) := by
  have h := (laws v k).2 [] 1 0 []
  have h' : Reach v (D [true,false] (3*k+1) [false])
      (D [true] (3*(k+1)) []) := by
    simpa only [show 1+3*k+2+2*0=3*(k+1) by omega] using h
  have h'' : Reach v (family k) (D [true] (3*(k+1)) []) := by
    apply adjust _ (zeq_refl _) h'
    exact zeq_trans (leftPad (3*k+1) [false]) (rightPad [true] (3*k))
  have g := (laws v (k+1)).1 (by omega) [] 1 []
  have g' : Reach v (D [true,false] (3*(k+1)) []) (family (k+1)) := by
    simpa only [family,show 1+3*(k+1)=3*(k+1)+1 by omega] using g
  exact trans h'' (adjust (leftPad (3*(k+1)) []) (zeq_refl _) g')

theorem entry (v : Bool) : run0 (p v) 16 ⟨0,[],[]⟩ = some (family 0) := by
  cases v <;> rfl

theorem unbounded (v : Bool) (k : Nat) :
    ∃ t z, k≤t ∧ run0 (p v) t ⟨0,[],[]⟩=some z ∧ ZEq z (family k) := by
  induction k with
  | zero => exact ⟨16,family 0,by omega,entry v,zeq_refl _⟩
  | succ k ih =>
    obtain ⟨t,z,ht,hz,he⟩ := ih
    obtain ⟨n,u,hn,hu,he'⟩ := grow v k
    obtain ⟨a,ha,ha'⟩ := run0_eq (p v) n (zeq_symm he) hu
    exact ⟨t+n,a,by omega,join0 hz ha,zeq_trans (zeq_symm ha') he'⟩

/-- Transport every live prefix to the original blank-tape semantics. -/
theorem never (v : Bool) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  open BB6Coverage.Agent50Zipper in
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := unbounded v n
  have hz : (zrun (p v) t start).map project = some z :=
    (run_project (p v) t start).trans hr
  cases h : zrun (p v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (p v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem cover (v : Bool) (B : Nat) : Cover (WeightedBound B) (p v) :=
  .leaf _ fun m hm => weighted_never B m (never v m hm)

namespace L0
def table : PartialMachine := p false
theorem cover (B : Nat) : Cover (WeightedBound B) table := BB6.Agent5Extra25.cover false B
#print axioms cover
end L0
namespace L1
def table : PartialMachine := p true
theorem cover (B : Nat) : Cover (WeightedBound B) table := BB6.Agent5Extra25.cover true B
#print axioms cover
end L1

#print axioms laws
#print axioms never
#print axioms cover
end BB6.Agent5Extra25
