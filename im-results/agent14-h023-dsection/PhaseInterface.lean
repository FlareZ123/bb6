import GuardChronology
import SmallGatePhaseNext
namespace H023.Frontier

def ReachU (F p m : Nat) : Prop := ∃ t, RootAt F t (unary p m)
def ReachZ (F p m : Nat) : Prop := ∃ t, RootAt F t (cons false (cons false (unary p m)))
def ReachC (F j p m : Nat) : Prop := ∃ t, At F t (counter j p m) (2*j+1)
def ReachGate (F z k : Nat) : Prop :=
  ∃ t, At F t (E (rep false z (pair false true k zero)) (rep true 6 zero)) (2*k+z-1)
def Hist (d : Nat) (q : Q) (r : Stream) : Prop := ∃ t, FirstContact (d-1) t q r

structure PhaseOps : Prop where
  zero_block : ∀ {F p m}, ReachU F p m → ∀ i, 2*i+1≤m →
    ReachU (F+2*i) (p+2*i) (m-2*i)
  expand : ∀ {F p}, ReachU F p 1 → ReachU (F+5) 1 (2*p+6)
  even_entry : ∀ {F p h}, ReachU F p (2*h+2) → 0<p+2*h →
    ReachC (F+2*h) (p+2*h-1) 1 5
  odd_entry : ∀ {F p h}, ReachU F p (2*h+1) →
    ReachC (F+2*h+5+(2*(p+2*h)+4)) (2*(p+2*h)+4) 1 5
  C_contact : ∀ {F p m}, ReachU F p m → ∀ i, 2*i+3≤m →
    Hist (F+2*i+1) .C (cons false (unary (p+2*i+1) (m-2*i-2)))
  D_contact : ∀ {F p m}, ReachU F p m → ∀ i, 2*i+3≤m →
    Hist (F+2*i+2) .D (unary (p+2*i+2) (m-2*i-2))
  A_expand : ∀ {F p}, ReachU F p 1 →
    Hist (F+2) .A (rep true (2*p+5) zero)
  C_expand : ∀ {F p}, ReachU F p 1 →
    Hist (F+4) .C (cons false (rep true (2*p+6) zero))
  z_gate : ∀ {F q m}, ReachZ F (2*q) (m+1) → ReachGate (F+7) m (2*q+4)
  small_finish : ∀ {F n}, ReachGate F 2 (8+n) → ReachU (F+2) (n+10) 11
  gate_D : ∀ {F z k pc m}, ReachGate F z k → 6≤z → 1≤k → 0<pc →
    Hist (z-3) .D (unary pc m) → ReachU (F+2) (pc+k) m
  gate_C : ∀ {F z k pc m}, ReachGate F z k → 6≤z → 3≤k →
    Hist (z-3) .C (cons false (unary pc m)) → ReachC F (k-3) (pc+2) m
  gate_A : ∀ {F z k p}, ReachGate F z k → 6≤z → 1≤k →
    Hist (z-3) .A (rep true (2*p+5) zero) → ReachU (F+5) 1 (2*p+2*k+6)
  odd_counter_all : ∀ {F h p m}, ReachC F (2*h+1) p m → 2*h+3≤m →
    ReachU (F+1) (p+3*(h+1)) (m-2*(h+1))

theorem drainOdd {F J s j : Nat} (h : ReachC F J 1 5)
    (he : j+3^(s+1)=J+3+s) (hl : j<2*(3^(s+1)-1)) (ho : j%2=1) :
    let p := 4+3*(j/2)
    let m := 2*(3^(s+1)-1)-2*(j/2)-1
    ReachU (F+1) p m ∧ Hist (F+1) .D (unary p m) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hr,hc⟩ := ht.drain_odd_level_contact he hl ho
  exact ⟨⟨_,hr⟩,⟨_,by simpa only [Nat.add_sub_cancel] using hc⟩⟩

theorem drainEven {F J s j : Nat} (h : ReachC F J 1 5)
    (he : j+3^(s+1)=J+3+s) (hl : j<2*(3^(s+1)-1)) (ho : j%2=0) :
    ReachZ (F+1) (2+3*(j/2)) (2*(3^(s+1)-1)-2*(j/2)-1) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := ht.drain_even_level he hl ho
  exact ⟨_,hu⟩

end H023.Frontier
