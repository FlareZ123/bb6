import ClockBridge
namespace BB6.Agent2F321Clock
set_option maxHeartbeats 0

def potential (a d : Nat) := 2*(a+d+5)^3+24*d*d+6*(a+5)^2

theorem high_potential (r d : Nat) :
    potential (r+d+2) d+15*highCost d≤potential r (2*d+3) := by
  have he : potential r (2*d+3)=potential (r+d+2) d+15*highCost d+
      (12*d*r+84*d+6*r*r+66*r+20) := by
    unfold potential highCost
    simp [Nat.pow_succ]
    grind
  omega

theorem far_potential (a d : Nat) (hd : 3*a+1≤d) :
    potential a d+15*farCost a d≤potential (4*a+6) (d-3*a) := by
  let r := d-(3*a+1)
  have he : d=3*a+1+r := by dsimp [r]; omega
  have hf : d-3*a=1+r := by omega
  rw [hf,he]
  have h : potential (4*a+6) (1+r)=potential a (3*a+1+r)+
      15*farCost a (3*a+1+r)+(144*a*r+756*a+36*r*r+468*r+540) := by
    unfold potential farCost
    simp [Nat.pow_succ]
    grind
  omega

theorem equal_potential (a : Nat) :
    potential a a+15*equalCost a≤potential (2*a+4) 1 := by
  have h : potential (2*a+4) 1=potential a a+15*equalCost a+
      (24*a*a+456*a+415) := by
    unfold potential equalCost
    simp [Nat.pow_succ]
    grind
  omega

theorem potential_mono_right (a d D : Nat) (h : d≤D) :
    potential a d≤potential a D := by
  have h1 : a+d+5≤a+D+5 := by omega
  have h2 := Nat.pow_le_pow_left h1 3
  have h3 := Nat.mul_le_mul h h
  unfold potential
  simp only [Nat.mul_assoc]
  omega

theorem middle_potential (a d : Nat) (ha : a<d) (hd : d<3*a+1) :
    potential a d+15*middleCost a d≤
      potential (4*a+6) (if (d-a)%2=0 then 2 else 1) := by
  have h0 := potential_mono_right a d (3*a) (by omega)
  have h1 := potential_mono_right (4*a+6) 1 (if (d-a)%2=0 then 2 else 1) (by split <;> omega)
  have h2 : middleCost a d≤30*a*a+144*a+207 := by
    unfold middleCost
    dsimp only
    omega
  have h3 : potential (4*a+6) 1=potential a (3*a)+
      15*(30*a*a+144*a+207)+(96*a*a+1164*a+701) := by
    unfold potential
    simp [Nat.pow_succ]
    grind
  omega

theorem Edge.potential {a d k a' d'} (h : Edge a d k a' d') :
    potential a d+15*k≤potential a' d' := by
  cases h with
  | high => exact high_potential _ _
  | equal a => exact equal_potential a
  | far a d ha hd => exact far_potential a d hd
  | middle a d ha hd => exact middle_potential a d ha hd

theorem Trace.potential {a d t b e} (h : Trace a d t b e) :
    potential a d+15*t≤potential b e := by
  induction h with
  | nil => simp
  | cons he ht ih =>
    have hb := he.potential
    omega

theorem terminal_score_sharp {n D t : Nat}
    (ht : Trace 1 1 t (D+1) D) (hn : n=70+t+haltCost D) :
    15*(n+1)≤2*(2*D+6)^3+120*D*D+372*D+715 := by
  have h := ht.potential
  have h0 : potential 1 1=926 := by decide
  rw [h0] at h
  have he : potential (D+1) D+15*(haltCost D+1)+124=
      2*(2*D+6)^3+120*D*D+372*D+715 := by
    unfold potential haltCost
    simp [Nat.pow_succ]
    grind
  omega

theorem literal_terminal_sharp {n : Nat} (h : BB6Coverage.HaltsAfter literal n) :
    ∃ D t, Trace 1 1 t (D+1) D ∧ n=70+t+haltCost D ∧
      15*(n+1)≤2*(2*D+6)^3+120*D*D+372*D+715 := by
  obtain ⟨D,t,ht,hn⟩ := (literal_clock n).mp h
  exact ⟨D,t,ht,hn,terminal_score_sharp ht hn⟩
#print axioms literal_terminal_sharp
end BB6.Agent2F321Clock
