import ClockRules
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321Clock
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def H (a d : Nat) := P 1 a 4 1 d
def sweepCost (k c : Nat) := 6*k*k+(6*c+2)*k

theorem sweepCost_succ (k c : Nat) :
    sweepCost (k+1) c = 8+6*c+sweepCost k (c+2) := by
  unfold sweepCost
  grind

theorem sweepCost_join (m n c : Nat) :
    sweepCost (m+n) c = sweepCost m c+sweepCost n (c+2*m) := by
  unfold sweepCost
  grind

theorem diag1 (k a b c d : Nat) :
    Run true (sweepCost k c) (P 1 (a+k) b c (d+k)) (P 1 a b (c+2*k) d) := by
  induction k generalizing c with
  | zero => simp [sweepCost]; exact .nil _
  | succ k ih =>
    have h := (rule12 (a+k) b c (d+k)).trans (ih (2+c))
    rw [sweepCost_succ]
    have ha : a+(k+1)=1+(a+k) := by omega
    have hd : d+(k+1)=1+(d+k) := by omega
    have hc : c+2*(k+1)=c+2+2*k := by omega
    rw [ha,hd,hc]
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem diag4 (k a b c d : Nat) :
    Run true (sweepCost k c) (P 4 (a+k) b c (d+k)) (P 4 a b (c+2*k) d) := by
  induction k generalizing c with
  | zero => simp [sweepCost]; exact .nil _
  | succ k ih =>
    have h := (rule32 (a+k) b c (d+k)).trans (ih (2+c))
    rw [sweepCost_succ]
    have ha : a+(k+1)=1+(a+k) := by omega
    have hd : d+(k+1)=1+(d+k) := by omega
    have hc : c+2*(k+1)=c+2+2*k := by omega
    rw [ha,hd,hc]
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

def mode (is3 : Bool) : Nat := if is3 then 3 else 2
def extra (is3 : Bool) (k : Nat) := 2*((k+if is3 then 1 else 0)/2)
def finalMode (is3 : Bool) (k : Nat) := mode (if k%2=0 then is3 else !is3)

theorem altSweep (is3 : Bool) (k a b c : Nat) :
    Run true (sweepCost k c+extra is3 k)
      (P (mode is3) (a+k) b c 0) (P (finalMode is3 k) a b (c+2*k) 0) := by
  induction k generalizing is3 c with
  | zero => cases is3 <;> simp [mode,extra,finalMode,sweepCost] <;> exact .nil _
  | succ k ih =>
    have ha : a+(k+1)=1+(a+k) := by omega
    have hc : c+2*(k+1)=c+2+2*k := by omega
    rw [sweepCost_succ,ha,hc]
    cases is3
    · have h := (rule17 (a+k) b c 0).trans (ih true (2+c))
      have he : extra false (k+1)=extra true k := by simp [extra]
      have hf : finalMode false (k+1)=finalMode true k := by
        unfold finalMode mode
        have hp : (k+1)%2=0 ↔ ¬ k%2=0 := by omega
        by_cases h : k%2=0 <;> simp [hp,h]
      rw [he,hf]
      simpa [mode,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
    · have h := (rule22 (a+k) b c 0).trans (ih false (2+c))
      have he : extra true (k+1)=2+extra false k := by simp [extra]; omega
      have hf : finalMode true (k+1)=finalMode false k := by
        unfold finalMode mode
        have hp : (k+1)%2=0 ↔ ¬ k%2=0 := by omega
        by_cases h : k%2=0 <;> simp [hp,h]
      rw [he,hf]
      have hcost : 8+6*c+sweepCost k (c+2)+(2+extra false k) =
        10+6*c+(sweepCost k (c+2)+extra false k) := by omega
      rw [hcost]
      simpa [mode,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

-- P4 with right d=0 behaves as P2 for the first decrement, then alternates.
theorem altP4 (r a b c : Nat) :
    Run true (sweepCost (r+1) c+2*((r+1)/2))
      (P 4 (a+(r+1)) b c 0)
      (P (finalMode false (r+1)) a b (c+2*(r+1)) 0) := by
  have h := (rule27 (a+r) b c 0).trans (altSweep true r a b (2+c))
  have ha : a+(r+1)=1+(a+r) := by omega
  have hc : c+2*(r+1)=c+2+2*r := by omega
  have hf : finalMode false (r+1)=finalMode true r := by
    unfold finalMode mode
    have hp : (r+1)%2=0 ↔ ¬ r%2=0 := by omega
    by_cases h : r%2=0 <;> simp [hp,h]
  rw [sweepCost_succ,ha,hc,hf]
  simpa [mode,extra,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

def highCost (d : Nat) := 6*d*d+20*d+26
def haltCost (d : Nat) := 6*d*d+20*d+24
def equalCost (a : Nat) := 6*a*a+40*a+113
def farCost (a d : Nat) := 30*a*a+108*a+12*d+192
def middleCost (a d : Nat) :=
  let r := 3*a+1-d
  30*a*a+126*a+6*d+198+2*(r/2)+8*(r%2)

theorem high_exact (r d : Nat) :
    Run true (highCost d) (H (r+d+2) d) (H r (2*d+3)) := by
  have h := (diag1 d (2+r) 4 1 0).trans (rule7 r 4 (1+2*d) 0)
  have hc : sweepCost d 1+(20+6*(1+2*d))=highCost d := by
    simp [sweepCost,highCost,Nat.mul_add]; omega
  rw [←hc]
  have he : 2+(1+2*d)=2*d+3 := by omega
  rw [he] at h
  simpa [H,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem halt_exact (d : Nat) :
    Run true (haltCost d) (H (d+1) d) (haltCfg 1 (1+2*d)) := by
  have h := (diag1 d 1 4 1 0).trans (rule6 0 1 (1+2*d) 0)
  have hc : sweepCost d 1+(18+6*(1+2*d))=haltCost d := by
    simp [sweepCost,haltCost,Nat.mul_add]; omega
  rw [←hc]
  simpa [H,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem equal_exact (a : Nat) :
    Run true (equalCost a) (H a a) (H (2*a+4) 1) := by
  have h1 := diag1 a 0 4 1 0
  have h2 := rule1 0 2 (1+2*a) 0
  have h3 := rule14 0 0 (2*a+4) 0
  have h12 := h1.trans h2
  have he : 2+2+(1+2*a)=1+(2*a+4) := by omega
  rw [he] at h12
  have h := h12.trans h3
  have hc : sweepCost a 1+(15+2*2+6*(1+2*a))+(48+10*(2*a+4))=equalCost a := by
    simp [sweepCost,equalCost,Nat.mul_add]; omega
  rw [←hc]
  simpa [H,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem firstLow (a d : Nat) (hd : a<d) :
    Run true (sweepCost a 1+(58+14*a+6*d))
      (H a d) (P 4 (2*a+2) 4 1 (d-a+1)) := by
  have h1 := diag1 a 0 4 1 (d-a)
  have h2 := rule10 0 1 (1+2*a) (d-a-1)
  have hi : P 1 0 4 (1+2*a) (d-a)=P 1 0 4 (1+2*a) (1+(d-a-1)) := by congr 1; omega
  rw [hi] at h1
  have h := h1.trans h2
  have hc : 48+6*1+10*(1+2*a)+6*(d-a-1)=58+14*a+6*d := by omega
  have ho : P 4 (1+(1+2*a)) 4 1 (2+(d-a-1))=P 4 (2*a+2) 4 1 (d-a+1) := by
    congr 1 <;> omega
  rw [hc,ho] at h
  have he : d-a+a=d := by omega
  simpa [H,he] using h

theorem farFinish (a s : Nat) :
    Run true (sweepCost (2*a+2) 1+(100+40*a+6*s))
      (P 4 (2*a+2) 4 1 (s+(2*a+2))) (H (4*a+6) (s+1)) := by
  have h1 := diag4 (2*a+2) 0 4 1 s
  cases s with
  | zero =>
    have h2 := rule25 0 1 (1+2*(2*a+2)) 0
    have h := h1.trans h2
    have hc : 44+6*1+10*(1+2*(2*a+2))=100+40*a+6*0 := by omega
    rw [hc] at h
    have ho : 1+(1+2*(2*a+2))=4*a+6 := by omega
    rw [ho] at h
    simpa [H] using h
  | succ s =>
    have h2 := rule30 0 1 (1+2*(2*a+2)) s
    rw [Nat.add_comm s 1] at h1
    have h := h1.trans h2
    have hc : 50+6*1+10*(1+2*(2*a+2))+6*s=100+40*a+6*(s+1) := by omega
    rw [hc] at h
    have ho : 1+(1+2*(2*a+2))=4*a+6 := by omega
    rw [ho] at h
    simpa [H,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem far_exact (a d : Nat) (ha : a<d) (hd : 3*a+1≤d) :
    Run true (farCost a d) (H a d) (H (4*a+6) (d-3*a)) := by
  have h1 := firstLow a d ha
  have h2 := farFinish a (d-(3*a+1))
  have hi : d-a+1=d-(3*a+1)+(2*a+2) := by omega
  rw [hi] at h1
  have h := h1.trans h2
  have hc : sweepCost a 1+(58+14*a+6*d)+(sweepCost (2*a+2) 1+(100+40*a+6*(d-(3*a+1))))=farCost a d := by
    unfold sweepCost farCost
    have he : d-(3*a+1)+(3*a+1)=d := by omega
    grind
  rw [hc] at h
  have ho : d-(3*a+1)+1=d-3*a := by omega
  rwa [ho] at h

-- The remaining middle strip ends with a parity-controlled P2/P3 exit.
theorem middleFinish (a m r : Nat) (hr : 0<r) (hs : m+r=2*a+2) :
    Run true (sweepCost (2*a+2) 1+2*(r/2)+100+40*a+8*(r%2))
      (P 4 (2*a+2) 4 1 m)
      (H (4*a+6) (if r%2=0 then 1 else 2)) := by
  have h1 := diag4 m r 4 1 0
  have h2 := altP4 (r-1) 0 4 (1+2*m)
  have he : r-1+1=r := by omega
  rw [he] at h2
  simp only [Nat.zero_add] at h2
  have h := h1.trans h2
  have hin : r+m=2*a+2 := by omega
  rw [hin] at h
  have hc : 1+2*m+2*r=4*a+5 := by omega
  rw [hc] at h
  have hsum : sweepCost m 1+(sweepCost r (1+2*m)+2*(r/2)) =
      sweepCost (2*a+2) 1+2*(r/2) := by
    rw [←hs,sweepCost_join]; omega
  rw [hsum] at h
  by_cases hp : r%2=0
  · have hf : finalMode false r=2 := by simp [finalMode,mode,hp]
    rw [hf] at h
    have h3 := rule15 0 1 (4*a+5) 0
    have h4 := h.trans h3
    have hc3 : 44+6*1+10*(4*a+5)=100+40*a := by omega
    have ho : 1+(4*a+5)=4*a+6 := by omega
    rw [hc3,ho] at h4
    simpa [hp,H,Nat.add_assoc] using h4
  · have hf : finalMode false r=3 := by simp [finalMode,mode,hp]
    rw [hf] at h
    have h3 := rule20 0 1 (4*a+5) 0
    have h4 := h.trans h3
    have hc3 : 52+6*1+10*(4*a+5)=100+40*a+8*(r%2) := by omega
    have ho : 1+(4*a+5)=4*a+6 := by omega
    rw [hc3,ho] at h4
    simpa [hp,H,Nat.add_assoc] using h4

theorem middle_exact (a d : Nat) (ha : a<d) (hd : d<3*a+1) :
    Run true (middleCost a d) (H a d)
      (H (4*a+6) (if (d-a)%2=0 then 2 else 1)) := by
  let m := d-a+1
  let r := 3*a+1-d
  have hr : 0<r := by dsimp [r]; omega
  have hs : m+r=2*a+2 := by dsimp [m,r]; omega
  have h := (firstLow a d ha).trans (middleFinish a m r hr hs)
  have hc : sweepCost a 1+(58+14*a+6*d)+(sweepCost (2*a+2) 1+2*(r/2)+100+40*a+8*(r%2))
      =middleCost a d := by
    unfold sweepCost middleCost r
    grind
  rw [hc] at h
  have hp : r%2=0 ↔ ¬ (d-a)%2=0 := by dsimp [r]; omega
  by_cases hpar : (d-a)%2=0 <;> simpa [hp,hpar] using h

theorem blank_seed : Run true 70 ⟨0,true,[],[]⟩ (H 1 1) := by
  have h := initRule.trans (rule14 0 0 1 0)
  exact h

#print axioms high_exact
#print axioms equal_exact
#print axioms far_exact
#print axioms middle_exact
#print axioms halt_exact
#print axioms blank_seed
end BB6.Agent2F321Clock
