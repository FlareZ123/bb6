import H215ShortC0
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] run

/-- Three explicit new section cuts, in addition to the prior balanced grammar.
    Neither new cut is silently assumed closed under the next return. -/
inductive ShortDefectOutcome (mass : Nat) : Config → Prop
  | balanced {c : Config} (hc : BalancedSection mass c) : ShortDefectOutcome mass c
  | wide (k j r b tag : Nat) (hr : r≤1) (hb : 2≤b) (hB : b≤7)
      (ht : tag≤1) (hbal : 3*j≤2*k)
      (hm : mass≤2*k+j+2*b+3*tag+3*r) :
      ShortDefectOutcome mass (A0 (pre [true,true] (P k (Ones j (P b (terminalTail tag))))) (cons true (Z r blank)))
  | long (k r : Nat) (hr : r≤1) (hm : mass≤2*k+23+3*r) :
      ShortDefectOutcome mass (A0 (pre [true,true] (P k (ZZ (Ones 4 (P 7 markTail))))) (cons true (Z r blank)))
  | nested (k r : Nat) (hr : r≤1) (hm : mass≤2*k+17+3*r) :
      ShortDefectOutcome mass (A0 (pre [true,true] (P k (ZZ (Ones 4 (ZZ (Ones 4 (P 1 markTail))))))) (cons true (Z r blank)))

def shortC0Exit (b tag s z : Nat) : Config :=
  let v := shortC0Spec b tag s
  let total := v.triples+(z-2)
  A0 (pre [true,true] (P (v.lead+3*(total/2)) (pre v.tailBits blank)))
    (cons true (Z (total%2) blank))

/-- The exit table has exactly two exceptional nested rows and
    two marked-length-seven rows; all others are in the previous balanced grammar. -/
theorem short_c0_shape (mass b tag s z : Nat) (hb : 2≤b) (hB : b≤7)
    (ht : tag≤1) (hs : s≤2) (hz : 2≤z)
    (hm : mass+4≤2*b+3*tag+s+3*z) :
    ShortDefectOutcome mass (shortC0Exit b tag s z) := by
  have hb' : b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  have ht' : tag=0 ∨ tag=1 := by omega
  have hs' : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht' with rfl|rfl <;> rcases hs' with rfl|rfl|rfl
  · exact .balanced (.extended (0+3*((0+(z-2))/2)) ((0+(z-2))%2) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (6+3*((2+(z-2))/2)) 0 ((2+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .nested (0+3*((0+(z-2))/2)) ((0+(z-2))%2) (by omega) (by omega)
  · exact .balanced (.extended (0+3*((0+(z-2))/2)) ((0+(z-2))%2) 6 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (2+3*((2+(z-2))/2)) 0 ((2+(z-2))%2) 0 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((0+(z-2))/2)) ((0+(z-2))%2) 4 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .nested (0+3*((0+(z-2))/2)) ((0+(z-2))%2) (by omega) (by omega)
  · exact .balanced (.single (1+3*((4+(z-2))/2)) 0 ((4+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (1+3*((8+(z-2))/2)) 0 ((8+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((0+(z-2))/2)) ((0+(z-2))%2) 4 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (1+3*((4+(z-2))/2)) 0 ((4+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (1+3*((5+(z-2))/2)) 0 ((5+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (1+3*((8+(z-2))/2)) 0 ((8+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (2+3*((3+(z-2))/2)) 0 ((3+(z-2))%2) 0 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((5+(z-2))/2)) ((5+(z-2))%2) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (1+3*((5+(z-2))/2)) 0 ((5+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (3+3*((3+(z-2))/2)) 0 ((3+(z-2))%2) 0 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((5+(z-2))/2)) ((5+(z-2))%2) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((5+(z-2))/2)) ((5+(z-2))%2) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (1+3*((5+(z-2))/2)) 0 ((5+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((0+(z-2))/2)) ((0+(z-2))%2) 5 0 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((5+(z-2))/2)) ((5+(z-2))%2) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((4+(z-2))/2)) ((4+(z-2))%2) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((0+(z-2))/2)) ((0+(z-2))%2) 6 0 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((0+(z-2))/2)) ((0+(z-2))%2) 5 0 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (3+3*((4+(z-2))/2)) 0 ((4+(z-2))%2) 0 (by omega) (by omega) (by omega) (by omega))
  · exact .long (0+3*((0+(z-2))/2)) ((0+(z-2))%2) (by omega) (by omega)
  · exact .balanced (.extended (0+3*((0+(z-2))/2)) ((0+(z-2))%2) 6 0 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (3+3*((4+(z-2))/2)) 1 ((4+(z-2))%2) 0 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.pair (3+3*((4+(z-2))/2)) 3 ((4+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .long (0+3*((0+(z-2))/2)) ((0+(z-2))%2) (by omega) (by omega)
  · exact .balanced (.extended (0+3*((5+(z-2))/2)) ((5+(z-2))%2) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.extended (0+3*((6+(z-2))/2)) ((6+(z-2))%2) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.pair (3+3*((4+(z-2))/2)) 3 ((4+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (1+3*((7+(z-2))/2)) 0 ((7+(z-2))%2) 1 (by omega) (by omega) (by omega) (by omega))
  · exact .balanced (.single (3+3*((8+(z-2))/2)) 3 ((8+(z-2))%2) 0 (by omega) (by omega) (by omega) (by omega))

/-- Exact positive return for every bounded inner defect b=2,...,7.
    Even outer blocks produce a balanced wide section; odd outer blocks
    enter the finite C0 exit table. Nominal section mass never decreases. -/
theorem bounded_inner_return (k rho b tag : Nat) (hk : 14≤k)
    (hrho : rho≤1) (hb : 2≤b) (hB : b≤7) (ht : tag≤1) :
    ∃ n c, 0<n ∧
      run n (A0 (pre [true,true] (P k (ZZ (Ones 4 (P b (terminalTail tag)))))) (cons true (Z rho blank)))=some c ∧
      ShortDefectOutcome (2*k+6+2*b+3*tag+3*rho) c := by
  let l := P b (terminalTail tag)
  let d := k/2
  have hd : 7≤d := by dsimp [d]; omega
  have h₁ := terminal_entry_uniform rho hrho (P k (ZZ (Ones 4 l)))
  by_cases hp : k%2=0
  · have hkd : k=2*d := by dsimp [d]; omega
    let a := (d+rho)/2
    let r := (d+rho)%2
    have ha : d+0+rho=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h₂ := even_defect_uniform d 0 4 rho a r (by omega) hrho ha l
    rw [←hkd] at h₂
    have hn : 0<evenDefectClock d rho a := by unfold evenDefectClock; split <;> omega
    refine ⟨_,_,by omega,chain h₁ h₂,.wide (3*a+3) (d-3+rho+4) r b tag hr hb hB ht ?_ ?_⟩
    · omega
    · omega
  · have hkd : k=2*d+1 := by dsimp [d]; omega
    let e := (d+6+rho)/3
    let s := (d+6+rho)%3
    let z := e+d+2+rho
    have he : d+2+4+rho=3*e+s := by dsimp [e,s]; omega
    have hs : s≤2 := by dsimp [s]; omega
    have hz : 2≤z := by dsimp [z]; omega
    have hm : 2*k+6+2*b+3*tag+3*rho+4≤2*b+3*tag+s+3*z := by dsimp [z]; omega
    have h₂ := odd_defect_uniform d 0 4 rho e s hrho he l
    rw [←hkd,show e+d+0+2+rho=z by rfl] at h₂
    have hn : 0<oddDefectClock d rho e := by unfold oddDefectClock; split <;> omega
    have h₃ := short_c0_return b tag s z hb hB ht hs hz blank
    exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,short_c0_shape _ b tag s z hb hB ht hs hz hm⟩

#print axioms short_c0_shape
#print axioms bounded_inner_return
end H215
