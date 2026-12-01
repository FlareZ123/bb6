import Std
import Lean.Elab.Tactic.Omega
namespace NeedleLowPacket

/-- x=b-1, where b is the positive shifted counter d+2. -/
def Step (v x y : Nat) : Prop := ∃ q, x+1=2^v*(2*q+3) ∧ y=x+v+3*(q+1)

def coeff (v : Nat) : Nat := 2^(v+1)+3
/-- Shifting b down by one makes even the v=0,1 additive coefficients nonnegative. -/
def offset (v : Nat) : Nat := 2*v*2^v+3-3*2^v

theorem offset_eq (v : Nat) : offset v+3*2^v=2*v*2^v+3 := by
  cases v with
  | zero => decide
  | succ v =>
    cases v with
    | zero => decide
    | succ v =>
      have h := Nat.mul_le_mul_right (2^(v+1+1)) (show 3≤2*(v+1+1) by omega)
      unfold offset
      omega

theorem step_rel {v x y : Nat} (h : Step v x y) :
    2^(v+1)*y=coeff v*x+offset v := by
  obtain ⟨q,hx,hy⟩ := h
  have hC := offset_eq v
  let P := 2^v
  change offset v+3*P=2*v*P+3 at hC
  change x+1=P*(2*q+3) at hx
  rw [Nat.mul_add,show P*(2*q)=2*(P*q) by ac_rfl, Nat.mul_comm P 3] at hx
  unfold coeff
  rw [Nat.pow_succ]
  change P*2*y=(P*2+3)*x+offset v
  rw [Nat.add_mul,hy,Nat.mul_add,Nat.mul_add]
  rw [show P*2*v=2*v*P by ac_rfl,
      show P*2*(3*(q+1))=6*(P*(q+1)) by change P*2*(3*(q+1))=(2*3)*(P*(q+1)); ac_rfl,Nat.mul_add,Nat.mul_one,Nat.mul_add]
  omega

theorem step_grows {v x y : Nat} (h : Step v x y) : x<y := by
  obtain ⟨q,hq,hy⟩ := h
  omega

structure Packet where
  n : Nat
  S : Nat
  A : Nat
  C : Nat
  V : Nat
  deriving Repr, DecidableEq

def Packet.empty : Packet := ⟨0,0,1,0,0⟩
def Packet.single (v : Nat) : Packet := ⟨1,v+1,coeff v,offset v,v⟩
def Packet.join (a b : Packet) : Packet :=
  ⟨a.n+b.n,a.S+b.S,b.A*a.A,b.A*a.C+2^a.S*b.C,max a.V b.V⟩
def Packet.Rel (p : Packet) (x y : Nat) : Prop := 2^p.S*y=p.A*x+p.C

theorem empty_rel (x : Nat) : Packet.empty.Rel x x := by simp [Packet.Rel,Packet.empty]

theorem single_rel {v x y : Nat} (h : Step v x y) : (Packet.single v).Rel x y := step_rel h

theorem join_rel {a b : Packet} {x y z : Nat} (ha : a.Rel x y) (hb : b.Rel y z) :
    (a.join b).Rel x z := by
  unfold Packet.Rel at *
  change 2^(a.S+b.S)*z=(b.A*a.A)*x+(b.A*a.C+2^a.S*b.C)
  have h := congrArg (fun t : Nat => b.A*t) ha
  have h' := congrArg (fun t : Nat => 2^a.S*t) hb
  change b.A*(2^a.S*y)=b.A*(a.A*x+a.C) at h
  change 2^a.S*(2^b.S*z)=2^a.S*(b.A*y+b.C) at h'
  rw [Nat.mul_add,show b.A*(a.A*x)=b.A*a.A*x by ac_rfl] at h
  rw [Nat.mul_add,show 2^a.S*(b.A*y)=b.A*(2^a.S*y) by ac_rfl] at h'
  rw [Nat.pow_add,Nat.mul_assoc]
  omega

inductive Run : Nat → Packet → Nat → Prop where
  | empty (x : Nat) : Run x Packet.empty x
  | single {v x y : Nat} : Step v x y → Run x (Packet.single v) y
  | join {x y z : Nat} {a b : Packet} : Run x a y → Run y b z → Run x (a.join b) z

theorem run_rel {x y : Nat} {p : Packet} (h : Run x p y) : p.Rel x y := by
  induction h with
  | empty => exact empty_rel _
  | single h => exact single_rel h
  | join _ _ ha hb => exact join_rel ha hb

theorem run_mono {x y : Nat} {p : Packet} (h : Run x p y) : x≤y := by
  induction h with
  | empty => omega
  | single h => have := step_grows h; omega
  | join _ _ ha hb => omega

/-- An arithmetic residue cylinder, independent of the actual high word. -/
def Has (L r x : Nat) : Prop := r<2^L ∧ x%2^L=r

theorem has_split {L r x : Nat} (h : Has L r x) : x=r+2^L*(x/2^L) := by
  have h' := Nat.mod_add_div x (2^L)
  rw [h.2] at h'
  exact h'.symm

theorem residue_round {L r x d : Nat} (h : Has L r x) (hd : d≤L) : Has d (r%2^d) x := by
  have hp := Nat.two_pow_pos d
  refine ⟨Nat.mod_lt _ hp,?_⟩
  rw [←h.2,Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow _ hd

/-- If the retained low word has a known valuation, it is the true valuation.
    The high-word bound excludes a power of two, not merely an unknown low word. -/
theorem low_step {L r x v t : Nat} (h : Has L r x) (hL : v+1≤L)
    (hval : r+1=2^v*(2*t+1)) (hlarge : 2^v<x+1) :
    ∃ y, Step v x y := by
  obtain ⟨d,hd⟩ : ∃ d,L=v+1+d := ⟨L-v-1,by omega⟩
  let u := 2^d*(x/2^L)
  have hx := has_split h
  have hpow : 2^L*(x/2^L)=2^v*(2*u) := by
    dsimp [u]
    have hp : 2^L=2^v*2*2^d := by rw [hd,Nat.pow_add,Nat.pow_succ]
    calc
      2^L*(x/2^L) = (2^v*2*2^d)*(x/2^L) := congrArg (fun z : Nat => z*(x/2^L)) hp
      _ = _ := by ac_rfl
  rw [hpow] at hx
  have he : x+1=2^v*(2*(t+u)+1) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_add,Nat.mul_one] at hval
    omega
  have hp : 0<t+u := by
    by_cases hz : t+u=0
    · simp [hz] at he; omega
    · omega
  let q := t+u-1
  refine ⟨x+v+3*(q+1),q,?_,rfl⟩
  rw [show 2*q+3=2*(t+u)+1 by dsimp [q]; omega]
  exact he

/-- Exact low-word transport after a packet consuming S binary digits. -/
theorem image_has {L r x y : Nat} {p : Packet} (h : Has L r x)
    (hs : p.S≤L) (hr : p.Rel x y) :
    Has (L-p.S) (((p.A*r+p.C)/2^p.S)%2^(L-p.S)) y := by
  have hx := has_split h
  unfold Packet.Rel at hr
  have hp := Nat.two_pow_pos p.S
  have hd : L=p.S+(L-p.S) := by omega
  have hpow : 2^L=2^p.S*2^(L-p.S) := by rw [←Nat.pow_add,←hd]
  have hy : y=(p.A*r+p.C)/2^p.S+2^(L-p.S)*(p.A*(x/2^L)) := by
    calc
      y = (2^p.S*y)/2^p.S := by rw [Nat.mul_comm,Nat.mul_div_cancel _ hp]
      _ = (p.A*x+p.C)/2^p.S := by rw [hr]
      _ = (p.A*r+p.C+2^p.S*(2^(L-p.S)*(p.A*(x/2^L))))/2^p.S := by
        rw [show p.A*x=p.A*r+p.A*(2^L*(x/2^L)) by rw [←Nat.mul_add,←hx]]
        have hprod : p.A*(2^L*(x/2^L))=2^p.S*(2^(L-p.S)*(p.A*(x/2^L))) := by
          calc
            p.A*(2^L*(x/2^L))=p.A*((2^p.S*2^(L-p.S))*(x/2^L)) := congrArg (fun z : Nat => p.A*(z*(x/2^L))) hpow
            _ = _ := by ac_rfl
        rw [hprod]
        rw [Nat.add_right_comm]
      _ = _ := by rw [Nat.mul_comm (2^p.S),Nat.add_mul_div_right _ _ hp]
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
  rw [hy,Nat.mul_comm (2^(L-p.S)),Nat.add_mul_mod_self_right]

#print axioms offset_eq
#print axioms step_rel
#print axioms join_rel
#print axioms low_step
#print axioms image_has

def imageResidue (L r : Nat) (p : Packet) : Nat := ((p.A*r+p.C) >>> p.S)%2^(L-p.S)

def valCheck (L r v bound : Nat) : Bool :=
  decide (v+1≤L ∧ v<bound ∧ ((r+1) >>> v)%2=1 ∧ (((r+1) >>> v) <<< v)=r+1)

theorem valCheck_sound {L r v bound x : Nat} (h : Has L r x)
    (hb : 2^bound≤x+1) (hc : valCheck L r v bound=true) : ∃ y, Step v x y := by
  have hC := of_decide_eq_true hc
  change v+1≤L ∧ v<bound ∧ ((r+1) >>> v)%2=1 ∧ (((r+1) >>> v) <<< v)=r+1 at hC
  let m := (r+1) >>> v
  have hm := Nat.mod_add_div m 2
  have hm1 : m%2=1 := hC.2.2.1
  rw [hm1] at hm
  have hm2 : m=2*(m/2)+1 := by omega
  have he := hC.2.2.2
  change m <<< v=r+1 at he
  rw [Nat.shiftLeft_eq,hm2,Nat.mul_comm] at he
  have hpow : 2^v<2^bound := Nat.pow_lt_pow_right (by decide) hC.2.1
  exact low_step h hC.1 he.symm (by omega)

inductive Cert where
  | empty
  | step (v : Nat)
  | round (d : Nat) (child : Cert)
  | join (a b : Cert)
  deriving Repr

def Cert.check (L r bound : Nat) : Cert → Option Packet
  | .empty => some Packet.empty
  | .step v => if valCheck L r v bound then some (Packet.single v) else none
  | .round d child => if d≤L then child.check d (r%2^d) bound else none
  | .join a b => do
      let pa ← a.check L r bound
      let pb ← b.check (L-pa.S) (imageResidue L r pa) bound
      return pa.join pb

theorem Cert.check_sound {L r bound x : Nat} {c : Cert} {p : Packet}
    (h : Has L r x) (hb : 2^bound≤x+1) (hc : c.check L r bound=some p) :
    p.S≤L ∧ ∃ y, Run x p y := by
  induction c generalizing L r x p with
  | empty =>
    simp [Cert.check] at hc
    subst p
    exact ⟨Nat.zero_le _,x,.empty x⟩
  | step v =>
    simp only [Cert.check] at hc
    split at hc
    next hval =>
      simp at hc
      subst p
      have hC := of_decide_eq_true hval
      obtain ⟨y,hy⟩ := valCheck_sound h hb hval
      exact ⟨hC.1,y,.single hy⟩
    next => contradiction
  | round d child ih =>
    simp only [Cert.check] at hc
    split at hc
    next hd =>
      obtain ⟨hs,y,hy⟩ := ih (residue_round h hd) hb hc
      exact ⟨by omega,y,hy⟩
    next => contradiction
  | join a b ia ib =>
    simp only [Cert.check] at hc
    cases ha : a.check L r bound with
    | none => simp [ha] at hc
    | some pa =>
      obtain ⟨hs,y,hy⟩ := ia h hb ha
      cases hB : b.check (L-pa.S) (imageResidue L r pa) bound with
      | none => simp [ha,hB] at hc
      | some pb =>
        simp [ha,hB] at hc
        subst p
        have hi : Has (L-pa.S) (imageResidue L r pa) y := by
          unfold imageResidue
          rw [Nat.shiftRight_eq_div_pow]
          exact image_has h hs (run_rel hy)
        have hm := run_mono hy
        obtain ⟨hs',z,hz⟩ := ib hi (by omega) hB
        exact ⟨by change pa.S+pb.S≤L; omega,z,.join hy hz⟩

theorem check_image {L r bound x : Nat} {c : Cert} {p : Packet}
    (h : Has L r x) (hb : 2^bound≤x+1) (hc : c.check L r bound=some p) :
    Run x p ((p.A*x+p.C) >>> p.S) := by
  obtain ⟨_,y,hy⟩ := Cert.check_sound h hb hc
  have he := run_rel hy
  unfold Packet.Rel at he
  rw [Nat.shiftRight_eq_div_pow,←he,Nat.mul_comm,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  exact hy

#print axioms valCheck_sound
#print axioms Cert.check_sound
#print axioms check_image
end NeedleLowPacket
