import G16TapeKernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16CountedFamily
open BB6Coverage G16TapeKernel

/-- true denotes Fam1; false denotes Fam2. -/
def pick (fam : Bool) (x y : Nat) := if fam then x else y
def cfg (f : Fin 6) (L : Side) (p r y : Nat) (R : Side) : Z :=
  ⟨f,rep true r (rep false 1 (rep true p L)),rep true 1 (rep false 2 (rep true y R))⟩
def AP (a : Fin 6) (cur : Nat) (L R : Side) : Z := ⟨a,rep true cur L,R⟩
def LS (f : Fin 6) (P : Nat) (R : Side) : Z :=
  ⟨f,zero,rep false 1 (rep true P (rep false 2 (rep true 1 R)))⟩
def RS : List Nat → Side
  | [] => zero
  | x::xs => rep false 1 (rep true x (RS xs))
def tail0 : List Nat := [6,4,2]
def Cc (a : Fin 6) (fam : Bool) (s : List Nat) : Z :=
  AP a (pick fam 1 2) (RS (4::6::s)) zero
def Stage (f : Fin 6) (fam : Bool) (ll : List Nat) (x r : Nat) (rr : List Nat) : Z :=
  cfg f (RS ll) (x+pick fam 1 0) (if fam then r-1 else r+2) (pick fam 2 1) (RS rr)
def LSf (f : Fin 6) (fam : Bool) (P : Nat) (rr : List Nat) : Z :=
  LS f (P+pick fam 0 1) (RS rr)

structure Clock where
  round : Nat
  even : Nat
  odd : Nat
  cross : Nat
  tail : Nat
  top : Nat
  ls : Nat
  ls1 : Nat
  ls2 : Nat
  ls3 : Nat
  start : Nat
  deriving Repr

def roundCost (c : Clock) (n : Nat) := n+n+c.round
def evenCost (c : Clock) (fam : Bool) (p : Nat) := pick fam (p+p) 0+c.even
def oddCost (c : Clock) (y : Nat) := y+c.odd
def crossCost (c : Clock) (e : Nat) := e+c.cross
def tailCost (c : Clock) (fam : Bool) (x : Nat) := pick fam (x+x) 0+c.tail
def topCost (c : Clock) (p : Nat) := p+c.top
def lsCost (c : Clock) (n : Nat) := n+c.ls

/-- Every field is a counted source-tape assertion. No halting/nohalting
    assumption about the arithmetic orbit is hidden in this interface. -/
structure RawRules (m : Machine) (fam : Bool) (f a : Fin 6) (c : Clock) : Prop where
  round : ∀ (p n y : Nat) (L R : Side),
    zrun m (roundCost c n) (cfg f L p (n+2) y R) =
      some (cfg f L (p+1) n (y+1) R)
  even : ∀ (q p y : Nat) (L R : Side),
    zrun m (evenCost c fam p)
      (cfg f (rep false 1 (rep true q L)) (p+pick fam 3 1) (pick fam 1 0) y R) =
      some (cfg f L (q+pick fam 1 0) p (pick fam 2 1)
        (rep false 1 (rep true (y+pick fam 1 0) R)))
  odd : ∀ (p y : Nat) (L R : Side),
    zrun m (oddCost c y) (cfg f L p (pick fam 2 1) y R) =
      some (AP a (y+3) (rep false 1 (rep true (p+pick fam 2 1) L)) R)
  cross : ∀ (cur e : Nat) (L R : Side),
    zrun m (crossCost c e) (AP a cur L (rep false 1 (rep true (e+2) R))) =
      some (AP a (e+pick fam 1 2) (rep false 1 (rep true (cur+pick fam 1 0) L)) R)
  tail : ∀ (x q : Nat) (L : Side),
    zrun m (tailCost c fam x) (AP a (pick fam 1 2)
      (rep false 1 (rep true 4 (rep false 1 (rep true 6
        (rep false 1 (rep true (x+3) (rep false 1 (rep true q L)))))))) zero) =
      some (cfg f L (q+pick fam 1 0) (x+pick fam 4 7) (pick fam 2 1) (RS tail0))
  top : ∀ (p y : Nat) (R : Side),
    zrun m (topCost c p) (cfg f zero (p+1) (pick fam 1 0) y R) =
      some (LS f (p+1) (rep false 1 (rep true (y+pick fam 1 0) R)))
  ls : ∀ (n : Nat) (R : Side),
    zrun m (lsCost c n) (LS f (n+4) R) = some (cfg f zero 1 (n+1) 2 R)
  ls1 : ∀ R : Side, zrun m c.ls1 (LS f (pick fam 1 2) R) =
    some (AP a (pick fam 3 4) (RS [1]) R)
  ls2 : ∀ R : Side, ∃ w, zrun m c.ls2 (LS f (pick fam 2 3) R) = some w ∧
    m (w.q,w.r 0) = none
  ls3 : fam = true → ∀ R : Side, zrun m c.ls3 (LS f 3 R) =
    some (AP a 4 (RS [2]) R)
  start : zrun m c.start ⟨0,zero,zero⟩ = some (Cc a fam [9,10])

def zigCost (c : Clock) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,b => roundCost c (b+2*k)+zigCost c k b

theorem zig {m fam f a c} (H : RawRules m fam f a c) (k : Nat)
    (L : Side) (p b y : Nat) (R : Side) :
    zrun m (zigCost c k b) (cfg f L p (b+2*k) y R) =
      some (cfg f L (p+k) b (y+k) R) := by
  induction k generalizing p y with
  | zero => simp [zigCost,zrun]
  | succ k ih =>
    have h₁ := H.round p (b+2*k) y L R
    have h₂ := ih (p+1) (y+1)
    have hj := join h₁ h₂
    rw [show b+2*(k+1)=b+2*k+2 by omega,
      show p+(k+1)=p+1+k by omega,
      show y+(k+1)=y+1+k by omega,zigCost]
    exact hj

def passCost (c : Clock) : List Nat → Nat
  | [] => crossCost c 4 + crossCost c 2 + crossCost c 0
  | e::rr => crossCost c (e-2)+passCost c rr
def all2 (rr : List Nat) : Prop := ∀ e ∈ rr, 2 ≤ e

theorem pass {m fam f a c} (H : RawRules m fam f a c)
    (rr : List Nat) (cur : Nat) (done : List Nat) (hr : all2 rr) :
    zrun m (passCost c rr) (AP a cur (RS done) (RS (rr++tail0))) =
      some (Cc a fam (rr.reverse ++ (cur+pick fam 1 0)::done)) := by
  induction rr generalizing cur done with
  | nil =>
    cases fam with
    | false =>
      have h₁ := H.cross cur 4 (RS done) (RS [4,2])
      have h₂ := H.cross 6 2 (RS (cur::done)) (RS [2])
      have h₃ := H.cross 4 0 (RS (6::cur::done)) zero
      exact join (join h₁ h₂) h₃
    | true =>
      have h₁ := H.cross cur 4 (RS done) (RS [4,2])
      have h₂ := H.cross 5 2 (RS ((cur+1)::done)) (RS [2])
      have h₃ := H.cross 3 0 (RS (6::(cur+1)::done)) zero
      exact join (join h₁ h₂) h₃
  | cons e rr ih =>
    have he : 2 ≤ e := hr e (by simp)
    have ht : all2 rr := fun v hv => hr v (by simp [hv])
    obtain ⟨n, rfl⟩ : ∃ n, e = n+2 := ⟨e-2,by omega⟩
    have h₁ := H.cross cur n (RS done) (RS (rr++tail0))
    have h₂ := ih (n+pick fam 1 2) ((cur+pick fam 1 0)::done) ht
    have hj := join h₁ h₂
    have hp : n+pick fam 1 2+pick fam 1 0=n+2 := by
      cases fam <;> simp [pick] <;> omega
    rw [hp] at hj
    simpa only [passCost, RS, Nat.add_sub_cancel, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append] using hj

def evenStageCost (c : Clock) (fam : Bool) (x j : Nat) :=
  zigCost c (j+pick fam 0 2) (pick fam 1 0) +
    evenCost c fam (pick fam (x+j-2) (x+j+1))
def oddStageCost (c : Clock) (fam : Bool) (j : Nat) (rr : List Nat) :=
  zigCost c (j+pick fam 0 2) (pick fam 2 1) +
    oddCost c (j+pick fam 2 3)+passCost c rr
def topStageCost (c : Clock) (fam : Bool) (x j : Nat) :=
  zigCost c (j+pick fam 0 2) (pick fam 1 0) +
    topCost c (x+j+pick fam 0 1)

theorem tailStage {m fam f a c} (H : RawRules m fam f a c)
    (x q : Nat) (ll : List Nat) (hx : 3≤x) :
    zrun m (tailCost c fam (x-3)) (Cc a fam (x::q::ll)) =
      some (Stage f fam ll q (x+2) tail0) := by
  have ht := H.tail (x-3) q (RS ll)
  rw [show x-3+3=x by omega] at ht
  cases fam with
  | false =>
    have he : x-3+7=x+2+2 := by omega
    simpa only [Cc,Stage,pick,Bool.false_eq_true,ite_false,RS,he] using ht
  | true =>
    have he : x-3+4=x+2-1 := by omega
    simpa only [Cc,Stage,pick,ite_true,RS,he] using ht

theorem evenStage {m fam f a c} (H : RawRules m fam f a c)
    (x j q : Nat) (ll rr : List Nat) (hx : 3≤x) :
    zrun m (evenStageCost c fam x j) (Stage f fam (q::ll) x (2*j+2) rr) =
      some (Stage f fam ll q (x+j-1) ((j+3)::rr)) := by
  cases fam with
  | false =>
    have h₁ := zig H (j+2) (RS (q::ll)) x 0 1 (RS rr)
    rw [show x+(j+2)=x+j+1+1 by omega] at h₁
    have h₂ := H.even q (x+j+1) (1+(j+2)) (RS ll) (RS rr)
    have hj := join h₁ h₂
    have hsrc : 0+2*(j+2)=2*j+2+2 := by omega
    have hdst : x+j+1=x+j-1+2 := by omega
    have hy : 1+(j+2)=j+3 := by omega
    simpa only [evenStageCost,Stage,pick,Bool.false_eq_true,ite_false,RS,
      Nat.add_zero,hsrc,hdst,hy] using hj
  | true =>
    have h₁ := zig H j (RS (q::ll)) (x+1) 1 2 (RS rr)
    rw [show x+1+j=x+j-2+3 by omega] at h₁
    have h₂ := H.even q (x+j-2) (2+j) (RS ll) (RS rr)
    have hj := join h₁ h₂
    have hsrc : 1+2*j=2*j+2-1 := by omega
    have hdst : x+j-2=x+j-1-1 := by omega
    have hy : 2+j+1=j+3 := by omega
    simpa only [evenStageCost,Stage,pick,ite_true,RS,Nat.add_zero,hsrc,hdst,hy] using hj

theorem oddStage {m fam f a c} (H : RawRules m fam f a c)
    (x j : Nat) (ll rr : List Nat) (hr : all2 rr) :
    zrun m (oddStageCost c fam j rr) (Stage f fam ll x (2*j+3) (rr++tail0)) =
      some (Cc a fam (rr.reverse++(j+6)::(x+j+3)::ll)) := by
  cases fam with
  | false =>
    have h₁ := zig H (j+2) (RS ll) x 1 1 (RS (rr++tail0))
    have h₂ := H.odd (x+(j+2)) (1+(j+2)) (RS ll) (RS (rr++tail0))
    have hj := join h₁ h₂
    have hp := pass H rr (1+(j+2)+3) ((x+(j+2)+1)::ll) hr
    have h := join hj hp
    have hsrc : 1+2*(j+2)=2*j+3+2 := by omega
    have hcur : 1+(j+2)+3=j+6 := by omega
    have hx : x+(j+2)+1=x+j+3 := by omega
    have hy : 1+(j+2)=j+3 := by omega
    simpa only [oddStageCost,Stage,pick,Bool.false_eq_true,ite_false,RS,
      Nat.add_zero,hsrc,hcur,hx,hy] using h
  | true =>
    have h₁ := zig H j (RS ll) (x+1) 2 2 (RS (rr++tail0))
    have h₂ := H.odd (x+1+j) (2+j) (RS ll) (RS (rr++tail0))
    have hj := join h₁ h₂
    have hp := pass H rr (2+j+3) ((x+1+j+2)::ll) hr
    have h := join hj hp
    have hsrc : 2+2*j=2*j+3-1 := by omega
    have hcur : 2+j+3+1=j+6 := by omega
    have hx : x+1+j+2=x+j+3 := by omega
    have hy : 2+j=j+2 := by omega
    simpa only [oddStageCost,Stage,pick,ite_true,RS,Nat.add_zero,hsrc,hcur,hx,hy] using h

theorem topStage {m fam f a c} (H : RawRules m fam f a c)
    (x j : Nat) (rr : List Nat) :
    zrun m (topStageCost c fam x j) (Stage f fam [] x (2*j+2) rr) =
      some (LSf f fam (x+j+1) ((j+3)::rr)) := by
  cases fam with
  | false =>
    have h₁ := zig H (j+2) zero x 0 1 (RS rr)
    rw [show x+(j+2)=x+j+1+1 by omega] at h₁
    have h₂ := H.top (x+j+1) (1+(j+2)) (RS rr)
    have h := join h₁ h₂
    have hsrc : 0+2*(j+2)=2*j+2+2 := by omega
    have hy : 1+(j+2)=j+3 := by omega
    simpa only [topStageCost,Stage,LSf,pick,Bool.false_eq_true,ite_false,
      RS,Nat.add_zero,hsrc,hy] using h
  | true =>
    have h₁ := zig H j zero (x+1) 1 2 (RS rr)
    rw [show x+1+j=x+j+1 by omega] at h₁
    have h₂ := H.top (x+j) (2+j) (RS rr)
    have h := join h₁ h₂
    have hsrc : 1+2*j=2*j+2-1 := by omega
    have hy : 2+j+1=j+3 := by omega
    simpa only [topStageCost,Stage,LSf,pick,ite_true,RS,Nat.add_zero,hsrc,hy] using h

def lsEvenCost (c : Clock) (fam : Bool) (j : Nat) :=
  lsCost c (2*j+pick fam 0 1) +
    zigCost c (j+pick fam 0 1) (pick fam 1 0)+topCost c (j+pick fam 0 1)

theorem lsEven {m fam f a c} (H : RawRules m fam f a c)
    (j : Nat) (rr : List Nat) :
    zrun m (lsEvenCost c fam j) (LSf f fam (2*j+4) rr) =
      some (LSf f fam (j+1) ((j+3)::rr)) := by
  cases fam with
  | false =>
    have h₁ := H.ls (2*j+1) (RS rr)
    have h₂ := zig H (j+1) zero 1 0 2 (RS rr)
    rw [show 0+2*(j+1)=2*j+1+1 by omega] at h₂
    rw [show 1+(j+1)=j+1+1 by omega] at h₂
    have h₃ := H.top (j+1) (2+(j+1)) (RS rr)
    have h := join (join h₁ h₂) h₃
    have hsrc : 2*j+1+4=2*j+4+1 := by omega
    have hy : 2+(j+1)=j+3 := by omega
    simpa only [lsEvenCost,LSf,pick,Bool.false_eq_true,ite_false,RS,Nat.add_zero,hsrc,hy] using h
  | true =>
    have h₁ := H.ls (2*j) (RS rr)
    have h₂ := zig H j zero 1 1 2 (RS rr)
    rw [show 1+2*j=2*j+1 by omega,show 1+j=j+1 by omega] at h₂
    have h₃ := H.top j (2+j) (RS rr)
    have h := join (join h₁ h₂) h₃
    have hy : 2+j+1=j+3 := by omega
    simpa only [lsEvenCost,LSf,pick,ite_true,RS,Nat.add_zero,hy] using h

def lsOddCost (c : Clock) (fam : Bool) (j : Nat) : Nat :=
  if fam then match j with
    | 0 => c.ls1
    | 1 => c.ls3
    | k+2 => lsCost c (2*k+1)+zigCost c k 2+oddCost c (k+2)
  else match j with
    | 0 => c.ls1
    | k+1 => lsCost c (2*k)+zigCost c k 1+oddCost c (k+2)

theorem lsOdd {m fam f a c} (H : RawRules m fam f a c)
    (j : Nat) (rr : List Nat) (hr : all2 rr) :
    zrun m (lsOddCost c fam j+passCost c rr) (LSf f fam (2*j+1) (rr++tail0)) =
      some (Cc a fam (rr.reverse++(j+4)::(j+1)::[])) := by
  cases fam with
  | false =>
    cases j with
    | zero =>
      exact join (H.ls1 (RS (rr++tail0))) (pass H rr 4 [1] hr)
    | succ k =>
      have h₁ := H.ls (2*k) (RS (rr++tail0))
      have h₂ := zig H k zero 1 1 2 (RS (rr++tail0))
      rw [show 1+2*k=2*k+1 by omega] at h₂
      have h₃ := H.odd (1+k) (2+k) zero (RS (rr++tail0))
      have h := join (join (join h₁ h₂) h₃) (pass H rr (2+k+3) [1+k+1] hr)
      have hsrc : 2*k+4=2*(k+1)+1+1 := by omega
      have hcur : 2+k+3=k+1+4 := by omega
      have hx : 1+k+1=k+1+1 := by omega
      have hy : 2+k=k+2 := by omega
      simpa only [lsOddCost,LSf,pick,Bool.false_eq_true,ite_false,RS,Nat.add_zero,
        hsrc,hcur,hx,hy] using h
  | true =>
    cases j with
    | zero =>
      exact join (H.ls1 (RS (rr++tail0))) (pass H rr 3 [1] hr)
    | succ j =>
      cases j with
      | zero =>
        exact join (H.ls3 rfl (RS (rr++tail0))) (pass H rr 4 [2] hr)
      | succ k =>
        have h₁ := H.ls (2*k+1) (RS (rr++tail0))
        have h₂ := zig H k zero 1 2 2 (RS (rr++tail0))
        rw [show 2+2*k=2*k+1+1 by omega] at h₂
        have h₃ := H.odd (1+k) (2+k) zero (RS (rr++tail0))
        have h := join (join (join h₁ h₂) h₃) (pass H rr (2+k+3) [1+k+2] hr)
        have hsrc : 2*k+1+4=2*(k+1+1)+1 := by omega
        have hcur : 2+k+3+1=k+1+1+4 := by omega
        have hx : 1+k+2=k+1+1+1 := by omega
        have hy : 2+k=k+2 := by omega
        simpa only [lsOddCost,LSf,pick,ite_true,RS,Nat.add_zero,hsrc,hcur,hx,hy] using h

theorem lsHalt {m fam f a c} (H : RawRules m fam f a c) (rr : List Nat) :
    ∃ w, zrun m c.ls2 (LSf f fam 2 rr) = some w ∧ m (w.q,w.r 0)=none := by
  cases fam <;> exact H.ls2 (RS rr)

#print axioms zig
#print axioms pass
#print axioms tailStage
#print axioms evenStage
#print axioms oddStage
#print axioms topStage
#print axioms lsEven
#print axioms lsOdd
#print axioms lsHalt
end G16CountedFamily
