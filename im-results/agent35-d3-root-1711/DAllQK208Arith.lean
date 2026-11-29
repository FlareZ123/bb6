import Lean.Elab.Tactic.Omega

namespace BB6.Agent35DAllQK208Arith

def t (v : Nat) := 243*v+208
def ke1 (v : Nat) := 5184*v+4447
def kb1 (v : Nat) := 13824*v+11861
def kb2 (v : Nat) := 36864*v+31632
def ke2 (v : Nat) := 98304*v+84354
def ka (v : Nat) := 262144*v+224946

theorem entry (v : Nat) : 64*t v+33=3*ke1 v+4 := by simp [t,ke1]; omega
theorem eb (v : Nat) : 8*ke1 v+9=3*kb1 v+2 := by simp [ke1,kb1]; omega
theorem bb (v : Nat) : 8*kb1 v+10=3*kb2 v+2 := by simp [kb1,kb2]; omega
theorem be (v : Nat) : 8*kb2 v+10=3*ke2 v+4 := by simp [kb2,ke2]; omega
theorem ea (v : Nat) : 8*ke2 v+9=3*ka v+3 := by simp [ke2,ka]; omega

theorem packet_shape (h : Nat) :
    2*(h+2)+3=(2*h+4)+3 ∧ 2*h+4=(2*h+1)+3 := by omega

theorem end_unary1 (v u : Nat) : 8*ka v+29+2*4+8*(2*u)=2097152*v+1799605+16*u := by simp [ka]; omega
theorem end_unary0 (v u : Nat) : 8*ka v+17+2*4+8*(2*u+1)=2097152*v+1799601+16*u := by simp [ka]; omega
theorem end_regular (v u : Nat) : 8*ka v+11+2*4+8*(2*u+1)=2097152*v+1799595+16*u := by simp [ka]; omega

#print axioms entry
#print axioms eb
#print axioms bb
#print axioms be
#print axioms ea
#print axioms packet_shape
#print axioms end_unary1
#print axioms end_unary0
#print axioms end_regular
end BB6.Agent35DAllQK208Arith
