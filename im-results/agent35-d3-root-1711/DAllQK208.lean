import I5D3Continuation
import PacketAZero
import DAllQK208Arith

namespace BB6.Agent35DAllQK208
open CryptidBoundary BB6.BoundaryPadding
open BB6.Agent35DAllQK208Arith
set_option maxHeartbeats 10000000

abbrev ys := BB6.Agent35I5Continuation.ys
abbrev P (a q p : Nat) := BB6.Agent31PacketSource.packet a q p ys

def ec (k q : Nat) := 12*k*k+49*k+58+6*q
def bc (k : Nat) := 12*k*k+49*k+40
def twoCost (v h : Nat) :=
  BB6.Agent31SecondSource.firstCost (t v) (h+2) +
  BB6.Agent31SecondSource.secondCost (t v)
def fourCost (v : Nat) :=
  ec (ke1 v) 2 + bc (kb1 v) + bc (kb2 v) + ec (ke2 v) 2
def sixCost (v h : Nat) := twoCost v h + fourCost v

/-- For t=208 mod 243 and q=h+5, E/E/E/B/B/E reaches the A packet
    (3*ka+3,4,2*h+1). All intermediate clocks are original-machine clocks. -/
theorem six_source (v h : Nat) :
    ObsEq (run (sixCost v h)
      (DRegularSource.sourceSection ⟨9*t v+7,h+5,1⟩))
      (P (3*ka v+3) 4 (2*h+1)) := by
  have hfirst := BB6.Agent35I5Continuation.two_return_packet (t v) (h+2)
  have hq : h+2+3=h+5 := by omega
  rw [hq] at hfirst
  have h1 : run (ec (ke1 v) 2)
      (P (64*t v+33) 2 (2*(h+2)+3)) =
      P (8*ke1 v+9) 4 (2*h+4) := by
    rw [entry v,(packet_shape h).1]
    exact BB6.Agent31PacketSource.e_packet (ke1 v) 2 (2*h+4) ys
  have h2 : run (bc (kb1 v))
      (P (8*ke1 v+9) 4 (2*h+4)) =
      P (8*kb1 v+10) 3 (2*h+4) := by
    rw [eb v]
    exact BB6.Agent31PacketSource.b_packet (kb1 v) 3 (2*h+4) ys
  have h3 : run (bc (kb2 v))
      (P (8*kb1 v+10) 3 (2*h+4)) =
      P (8*kb2 v+10) 2 (2*h+4) := by
    rw [bb v]
    exact BB6.Agent31PacketSource.b_packet (kb2 v) 2 (2*h+4) ys
  have h4 : run (ec (ke2 v) 2)
      (P (8*kb2 v+10) 2 (2*h+4)) =
      P (3*ka v+3) 4 (2*h+1) := by
    rw [be v,(packet_shape h).2,←ea v]
    exact BB6.Agent31PacketSource.e_packet (ke2 v) 2 (2*h+1) ys
  have hall : run (fourCost v) (P (64*t v+33) 2 (2*(h+2)+3)) =
      P (3*ka v+3) 4 (2*h+1) := by
    rw [fourCost,run_add,run_add,run_add,h1,h2,h3,h4]
  exact source_chain (twoCost v h) (fourCost v)
    (DRegularSource.sourceSection ⟨9*t v+7,h+5,1⟩)
    (P (64*t v+33) 2 (2*(h+2)+3))
    (P (3*ka v+3) 4 (2*h+1)) hfirst
    (by rw [hall]; exact BB6.Padding.cfgEq_refl _)

def outOne (v u : Nat) : DRegular.L := ⟨2097152*v+1799605+16*u,0,0⟩
def outZero (v u : Nat) : DRegular.L := ⟨2097152*v+1799601+16*u,0,0⟩
def outTwo (v u : Nat) : DRegular.L := ⟨2097152*v+1799595+16*u,3,2⟩
def costOne (v u : Nat) := sixCost v (3*u) +
  BB6.Agent35APacketUnary.duration (ka v) 4 (2*u)
def costZero (v u : Nat) := sixCost v (3*u+1) +
  BB6.Agent35PacketAZero.duration (ka v) 4 (2*u+1)
def costTwo (v u : Nat) := sixCost v (3*u+2) +
  BB6.Agent35APacketGeneral.duration (ka v) 4 (2*u+1)

/-- All q=3u+5: seventh return is the A unary-one branch. -/
theorem q_mod0_source (v u : Nat) :
    ObsEq (run (costOne v u)
      (DRegularSource.sourceSection ⟨9*t v+7,3*u+5,1⟩))
      (DRegularSource.sourceSection (outOne v u)) := by
  have h := six_source v (3*u)
  have hp : 2*(3*u)+1=3*(2*u)+1 := by omega
  rw [hp] at h
  have hA := BB6.Agent35I5Continuation.a_packet_unary_obs (ka v) 4 (2*u)
  rw [end_unary1 v u] at hA
  exact source_chain (sixCost v (3*u))
    (BB6.Agent35APacketUnary.duration (ka v) 4 (2*u))
    (DRegularSource.sourceSection ⟨9*t v+7,3*u+5,1⟩)
    (P (3*ka v+3) 4 (3*(2*u)+1))
    (DRegularSource.sourceSection (outOne v u)) h hA

/-- All q=3u+6: seventh return is the A unary-zero branch. -/
theorem q_mod1_source (v u : Nat) :
    ObsEq (run (costZero v u)
      (DRegularSource.sourceSection ⟨9*t v+7,3*u+6,1⟩))
      (DRegularSource.sourceSection (outZero v u)) := by
  have h := six_source v (3*u+1)
  have hp : 2*(3*u+1)+1=3*(2*u+1) := by omega
  have hq : 3*u+1+5=3*u+6 := by omega
  rw [hp,hq] at h
  have hA := BB6.Agent35PacketAZero.source_a_packet_zero (ka v) 4 (2*u+1)
  rw [end_unary0 v u] at hA
  exact source_chain (sixCost v (3*u+1))
    (BB6.Agent35PacketAZero.duration (ka v) 4 (2*u+1))
    (DRegularSource.sourceSection ⟨9*t v+7,3*u+6,1⟩)
    (P (3*ka v+3) 4 (3*(2*u+1)))
    (DRegularSource.sourceSection (outZero v u)) h
    (by
      change ObsEq (run (BB6.Agent35PacketAZero.duration (ka v) 4 (2*u+1))
        (BB6.Agent31PacketSource.packet (3*ka v+3) 4 (3*(2*u+1))
          BB6.Agent35APacketGeneral.ys))
        (DRegularSource.sourceSection (outZero v u))
      rw [hA]
      exact BB6.Padding.cfgEq_refl _)

/-- All q=3u+7: seventh return restores L(.,3,2). -/
theorem q_mod2_source (v u : Nat) :
    ObsEq (run (costTwo v u)
      (DRegularSource.sourceSection ⟨9*t v+7,3*u+7,1⟩))
      (DRegularSource.sourceSection (outTwo v u)) := by
  have h := six_source v (3*u+2)
  have hp : 2*(3*u+2)+1=3*(2*u+1)+2 := by omega
  have hq : 3*u+2+5=3*u+7 := by omega
  rw [hp,hq] at h
  have hA := BB6.Agent35I5Continuation.a_packet_regular_obs (ka v) 4 (2*u+1)
  rw [end_regular v u] at hA
  exact source_chain (sixCost v (3*u+2))
    (BB6.Agent35APacketGeneral.duration (ka v) 4 (2*u+1))
    (DRegularSource.sourceSection ⟨9*t v+7,3*u+7,1⟩)
    (P (3*ka v+3) 4 (3*(2*u+1)+2))
    (DRegularSource.sourceSection (outTwo v u)) h hA

#print axioms six_source
#print axioms q_mod0_source
#print axioms q_mod1_source
#print axioms q_mod2_source
end BB6.Agent35DAllQK208
