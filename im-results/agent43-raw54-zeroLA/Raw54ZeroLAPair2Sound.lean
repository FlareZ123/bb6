import Raw54ZeroLAPair2Gaps
import FARCheck
import WeightedTNF
import RootShift
namespace BB6.Agent43Raw54Pair2Sound
open BB6Coverage
open BB6.Agent43Raw54Pair2Gaps

inductive V | v2

def p : V → PartialMachine
| .v2 => FAR.fromCodes [7,16,11,3,13,23,14,16,1,0,24,19]

structure O where
  q : Fin 6
  l : List Bool
  r : List Bool
abbrev A (l r : List Bool) : O := ⟨0,l,r⟩
def move (w : O) (t : Move) : O :=
  if t.right then ⟨t.next,t.write::w.l,w.r.tail⟩
  else ⟨t.next,w.l.tail,w.l.headD false::t.write::w.r.tail⟩
def step (v : V) (w : O) : Option O :=
  match p v (w.q,w.r.headD false) with
  | some (some t) => some (move w t)
  | _ => none
def runO (v : V) : Nat → O → Option O
| 0,w => some w
| n+1,w => (step v w).bind (runO v n)
theorem joinO (v : V) (n m : Nat) (a b c : O) (h : runO v n a = some b)
    (j : runO v m b = some c) : runO v (n+m) a = some c := by
  induction n generalizing a with
  | zero => simp [runO] at h; subst b; simpa only [Nat.zero_add] using j
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega,runO]
    cases e : step v a with
    | none => simp [runO,e] at h
    | some a' => simp [runO,e] at h ⊢; exact ih a' h

def Match (w : O) (c : Config) : Prop := c.state=w.q ∧ FAR.Represents c w.l w.r

theorem step_sound (v : V) (m : Machine) (hm : compatible (p v) m) (a b : O) (c : Config)
    (h : Match a c) (e : step v a = some b) : ∃ d, rawStep m c=some d ∧ Match b d := by
  unfold step at e
  cases hp : p v (a.q,a.r.headD false) with
  | none => simp only [hp] at e; contradiction
  | some tr =>
    cases tr with
    | none => simp only [hp] at e; contradiction
    | some t =>
      have hs : readSlot c = (a.q,a.r.headD false) := by
        exact Prod.ext h.1 (FAR.rep_read h.2)
      have ht := hm _ _ hp
      refine ⟨applyMove c t,by rw [rawStep,hs,ht]; rfl,?_⟩
      simp only [hp,Option.some.injEq] at e
      subst b
      cases he : t.right with
      | false => exact ⟨by simp [move,he,applyMove],by simpa [move,he] using FAR.rep_left h.2 t he⟩
      | true => exact ⟨by simp [move,he,applyMove],by simpa [move,he] using FAR.rep_right h.2 t he⟩

theorem run_sound (v : V) (m : Machine) (hm : compatible (p v) m) (n : Nat)
    (a b : O) (c : Config) (h : Match a c) (e : runO v n a = some b) :
    ∃ d, run m n c=some d ∧ Match b d := by
  induction n generalizing a c with
  | zero => simp [runO] at e; subst b; exact ⟨c,rfl,h⟩
  | succ n ih =>
    cases hs : step v a with
    | none => simp [runO,hs] at e
    | some a' =>
      obtain ⟨d,hd,hm'⟩ := step_sound v m hm a a' c h hs
      obtain ⟨f,hf,hf'⟩ := ih a' d hm' (by simpa [runO,hs] using e)
      refine ⟨f,?_,hf'⟩
      rw [show n+1=1+n by omega,run_append]
      simpa [run,hd] using hf

def Reach (v : V) (a b : O) : Prop := ∀ m, compatible (p v) m → ∀ c, Match a c →
    ∃ n d, 0<n ∧ run m n c=some d ∧ Match b d

theorem exact_reach {v : V} {n : Nat} {a b : O} (h : 0<n) (e : runO v n a=some b) : Reach v a b := by
  intro m hm c hc
  obtain ⟨d,hd,hd'⟩ := run_sound v m hm n a b c hc e
  exact ⟨n,d,h,hd,hd'⟩
theorem Reach.trans {v : V} {a b c : O} (h : Reach v a b) (j : Reach v b c) : Reach v a c := by
  intro m hm x hx
  obtain ⟨n,y,hn,hy,hy'⟩ := h m hm x hx
  obtain ⟨k,z,hk,hz,hz'⟩ := j m hm y hy'
  refine ⟨n+k,z,by omega,?_,hz'⟩
  rw [run_append,hy]; exact hz

def ps : Nat → List Bool | 0 => [] | n+1 => true::true::ps n
abbrev zs (n : Nat) := List.replicate n false

def leftBits : List Nat → List Bool
| [] => []
| k::L => ps k ++ false::leftBits L
def rightBits : List Nat → List Bool
| [] => []
| g::R => zs g ++ true::true::rightBits R
def bits (g : G) : O := A (leftBits g.l) (rightBits g.r)

theorem zz (n : Nat) (R : List Bool) : zs n ++ false::false::R = zs (n+2) ++ R := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (false::·) ih

theorem sweep (v : V) (k : Nat) (L R : List Bool) :
    runO v (2*k) (A (ps k ++ L) (true::R)) = some (A L (true::(zs (2*k) ++ R))) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h : runO v 2 (A (ps (k+1) ++ L) (true::R)) = some (A (ps k ++ L) (true::false::false::R)) := by cases v <;> rfl
    have j := ih (false::false::R)
    have e := joinO v 2 (2*k) _ _ _ h j
    rw [zz,show 2+2*k=2*(k+1) by omega,show 2*k+2=2*(k+1) by omega] at e
    exact e

def bcost : V → Nat | .v2 => 2

theorem pair1 (v : V) (L R : List Bool) :
    runO v (bcost v) (A L (false::true::R)) = some (A (true::true::L) R) := by cases v <;> rfl

theorem pair3 (v : V) (L R : List Bool) :
    runO v (5+bcost v) (A L (false::false::false::true::true::R)) = some (A (true::true::false::true::true::L) R) := by cases v <;> rfl

theorem four (v : V) (L R : List Bool) :
    runO v 7 (A L (false::false::false::false::R)) = some (A L.tail (L.headD false::false::false::true::true::R)) := by cases v <;> cases L <;> rfl

theorem finish (v : V) (L R : List Bool) :
    runO v 2 (A (false::L) (true::R)) = some (A (false::L) (false::R)) := by cases v <;> rfl

theorem finishD (v : V) (L R : List Bool) :
    runO v 2 (A (true::false::L) (true::R)) = some (A L (false::false::false::R)) := by cases v <;> rfl

theorem zero_pad (L : List Bool) (i : Nat) : FAR.bitAt (L++[false]) i = FAR.bitAt L i := by
  induction L generalizing i with
  | nil => cases i <;> rfl
  | cons a L ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem pad_left {q : Fin 6} {l r : List Bool} {c : Config} (h : Match ⟨q,l,r⟩ c) : Match ⟨q,l++[false],r⟩ c := by
  exact ⟨h.1,fun i => (h.2.1 i).trans (zero_pad l i).symm,h.2.2⟩

theorem pairB1 (v : V) (L R : List Bool) :
    runO v 9 (A L (false::false::true::true::false::true::true::R)) =
      some (A (true::true::false::true::true::true::true::L) R) := by cases v <;> rfl

theorem pairB2 (v : V) (L R : List Bool) :
    runO v 5 (A L (false::false::true::true::false::false::R)) =
      some (A (false::true::true::true::true::L) (false::R)) := by cases v <;> rfl

theorem pairC0 (v : V) (L R : List Bool) :
    runO v 16 (A L (false::false::false::true::true::true::true::false::R)) =
      some (A (false::true::true::false::true::true::L) (false::false::R)) := by cases v <;> rfl

theorem fourEnd (v : V) (L : List Bool) :
    runO v 7 (A L []) = some (A L.tail [L.headD false,false,false,true,true]) := by cases v <;> cases L <;> rfl

theorem zeros_bit (n i : Nat) : FAR.bitAt (zs n) i = false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem edge_sound (v : V) {a b : G} (e : Edge a b) : Reach v (bits a) (bits b) := by
  cases e with
  | d k g L R =>
    cases k with
    | zero =>
      apply exact_reach (n:=7) (by decide)
      simpa [bits,leftBits,rightBits,ps,zs,List.replicate_succ] using four v (false::leftBits L) (zs g ++ true::true::rightBits R)
    | succ k =>
      let l := leftBits L
      let r := zs g ++ true::true::rightBits R
      have h := four v (ps (k+1) ++ false::l) r
      have h' : runO v 7 (A (ps (k+1) ++ false::l) (false::false::false::false::r)) =
          some (A (true::ps k ++ false::l) (true::false::false::true::true::r)) := h
      have aux (n : Nat) : true::ps n = ps n ++ [true] := by
        induction n with
        | zero => rfl
        | succ n ih => exact congrArg (true::true::·) ih
      have eq := aux k
      rw [eq,List.append_assoc] at h'
      have j := sweep v k (true::false::l) (false::false::true::true::r)
      have hj := joinO v 7 (2*k) _ _ _ h' j
      have f := finishD v l (zs (2*k) ++ false::false::true::true::r)
      have hh := joinO v (7+2*k) 2 _ _ _ hj f
      rw [zz] at hh
      apply exact_reach (n:=7+2*k+2) (by omega)
      change runO v (7+2*k+2) (A (ps (k+1) ++ false::l) (zs (g+4) ++ true::true::rightBits R)) =
        some (A l (zs (2*(k+1)+3) ++ true::true::r))
      rw [show 2*(k+1)+3=2*k+2+3 by omega]
      exact hh
  | de g R =>
    apply exact_reach (n:=7) (by decide)
    exact four v [] (zs g ++ true::true::rightBits R)
  | a k g L R =>
    let l := leftBits L
    let r := zs g ++ true::true::rightBits R
    have h := pair1 v (ps k ++ false::l) (true::r)
    have j := sweep v (k+1) (false::l) r
    have hj := joinO v (bcost v) (2*(k+1)) _ _ _ h j
    have f := finish v l (zs (2*(k+1)) ++ r)
    have hh := joinO v _ 2 _ _ _ hj f
    apply exact_reach (n:=bcost v+2*(k+1)+2) (by omega)
    -- merge adjacent zero runs
    have za (a b : Nat) (R : List Bool) : zs a ++ (zs b ++ R) = zs (a+b) ++ R := by
      induction a with
      | zero => simp only [Nat.zero_add]; rfl
      | succ a ih => simpa [List.replicate_succ, Nat.succ_add] using congrArg (false::·) ih
    rw [za] at hh
    change runO v (bcost v+2*(k+1)+2) (A (ps k ++ false::l) (false::true::true::r)) =
      some (A (false::l) (zs (2*k+3+g) ++ true::true::rightBits R))
    rw [show 2*k+3+g=2*(k+1)+g+1 by omega]
    exact hh
  | b1 k L R =>
    apply exact_reach (n:=9) (by decide)
    exact pairB1 v (ps k ++ false::leftBits L) (rightBits R)
  | b2 k g L R =>
    apply exact_reach (n:=5) (by decide)
    exact pairB2 v (ps k ++ false::leftBits L) (zs g ++ true::true::rightBits R)
  | c0 k g L R =>
    apply exact_reach (n:=16) (by decide)
    exact pairC0 v (ps k ++ false::leftBits L) (zs g ++ true::true::rightBits R)
  | aend k L =>
    let l := leftBits L
    have h := pair1 v (ps k ++ false::l) [true]
    have j := sweep v (k+1) (false::l) []
    have hj := joinO v (bcost v) (2*(k+1)) _ _ _ h j
    have f := finish v l (zs (2*(k+1)))
    simp only [List.append_nil] at hj
    have hh := joinO v _ 2 _ _ _ hj f
    intro m hm c hc
    obtain ⟨d,hd,hd'⟩ := run_sound v m hm _ _ _ c hc hh
    refine ⟨_,d,by omega,hd,hd'.1,hd'.2.1,?_⟩
    intro i
    exact (hd'.2.2 i).trans (zeros_bit (2*(k+1)+1) i)
  | dend k L =>
    cases k with
    | zero =>
      apply exact_reach (n:=7) (by decide)
      exact fourEnd v (false::leftBits L)
    | succ k =>
      let l := leftBits L
      have h := fourEnd v (ps (k+1) ++ false::l)
      have h' : runO v 7 (A (ps (k+1) ++ false::l) []) =
        some (A (true::ps k ++ false::l) [true,false,false,true,true]) := h
      have aux (n : Nat) : true::ps n = ps n ++ [true] := by
        induction n with
        | zero => rfl
        | succ n ih => exact congrArg (true::true::·) ih
      rw [aux k,List.append_assoc] at h'
      have j := sweep v k (true::false::l) [false,false,true,true]
      have hj := joinO v 7 (2*k) _ _ _ h' j
      have f := finishD v l (zs (2*k) ++ [false,false,true,true])
      have hh := joinO v (7+2*k) 2 _ _ _ hj f
      rw [zz] at hh
      apply exact_reach (n:=7+2*k+2) (by omega)
      change runO v (7+2*k+2) (A (ps (k+1) ++ false::l) []) =
        some (A l (zs (2*(k+1)+3) ++ [true,true]))
      rw [show 2*(k+1)+3=2*k+2+3 by omega]
      exact hh
  | cend k L =>
    apply exact_reach (n:=5+bcost v) (by omega)
    exact pair3 v (ps k ++ false::leftBits L) []
  | c k g L R =>
    apply exact_reach (n:=5+bcost v) (by omega)
    exact pair3 v (ps k ++ false::leftBits L) (zs (g+1) ++ true::true::rightBits R)
  | ce g R =>
    intro m hm c hc
    have h := pair3 v [] (zs (g+1) ++ true::true::rightBits R)
    obtain ⟨d,hd,hd'⟩ := run_sound v m hm (5+bcost v) _ _ c hc h
    exact ⟨_,d,by omega,hd,pad_left hd'⟩

theorem path_sound (v : V) {a b : G} (h : Path a b) : Reach v (bits a) (bits b) := by
  induction h with
  | one e => exact edge_sound v e
  | cons e _ ih => exact (edge_sound v e).trans ih

def seedCost : V → Nat | .v2 => 784

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem seed (v : V) : runO v (seedCost v) (A [] []) =
    some (A [] (rightBits (family 0 1).r)) := by
  cases v <;> rfl

theorem unpad_right {q : Fin 6} {l r : List Bool} {c : Config} (h : Match ⟨q,l,r++[false]⟩ c) :
    Match ⟨q,l,r⟩ c := ⟨h.1,h.2.1,fun i => (h.2.2 i).trans (zero_pad r i)⟩

theorem liveFamily (v : V) (m : Machine) (hm : compatible (p v) m)
    (k : Nat) : ∃ n c j i, k ≤ n ∧ run m n blank = some c ∧ Match (bits (family j i)) c := by
  induction k with
  | zero =>
    obtain ⟨c,h,h'⟩ := run_sound v m hm (seedCost v) _ _ blank ⟨rfl,FAR.rep_blank⟩ (seed v)
    exact ⟨seedCost v,c,0,1,Nat.zero_le _,h,h'⟩
  | succ k ih =>
    obtain ⟨n,c,j,i,hk,h,h'⟩ := ih
    obtain ⟨a,d,ha,hd,hd'⟩ := path_sound v (growth j i) m hm c h'
    refine ⟨n+a,d,j+2,i+1,by omega,?_,hd'⟩
    rw [run_append,h]; exact hd

theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  intro k
  obtain ⟨n,c,j,R,hk,h,_⟩ := liveFamily v m hm k
  rw [show n=k+(n-k) by omega,run_append] at h
  cases e : run m k blank with
  | none => simp [e] at h
  | some d => rfl

theorem cover (v : V) (B : Nat) : Cover (BB6.Agent13BlankDelay.WeightedBound B) (p v) :=
  Cover.leaf _ (fun m hm => BB6.Agent13BlankDelay.weighted_never B m (never v m hm))

#print axioms path_sound
#print axioms never
#print axioms cover
end BB6.Agent43Raw54Pair2Sound
