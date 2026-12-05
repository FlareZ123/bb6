import H013MarkerRange

namespace H013Separator
open Mode

/-- This marker passes exactly one C-returning normalization of an arbitrary
farther word, with a fixed overhead. It is not a trace for a fixed width. -/
def unaryMarker (L : List Nat) : List Nat := [1,0,1,4,0,1,4,4]++L

private theorem unary_entry {k L t}
    (h : OpenRun k ⟨D,L,[1,1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ t) :
    OpenRun (k+119) ⟨D,unaryMarker L,[]⟩ t := by
  have h38 : OpenRun (k+2) ⟨D,0::L,[1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ t := by
    rw [show (k+2) = 2+(k+0) by omega]
    exact .step (s := ⟨D,0::L,[1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨D,L,[1,1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h
  have h37 : OpenRun (k+4) ⟨D,0::0::L,[1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ t := by
    rw [show (k+4) = 2+(k+2) by omega]
    exact .step (s := ⟨D,0::0::L,[1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨D,0::L,[1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h38
  have h36 : OpenRun (k+6) ⟨D,0::0::0::L,[1,1,0,1,1,1,1,0,1,1,0 ]⟩ t := by
    rw [show (k+6) = 2+(k+4) by omega]
    exact .step (s := ⟨D,0::0::0::L,[1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨D,0::0::L,[1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h37
  have h35 : OpenRun (k+8) ⟨D,0::0::0::0::L,[1,0,1,1,1,1,0,1,1,0 ]⟩ t := by
    rw [show (k+8) = 2+(k+6) by omega]
    exact .step (s := ⟨D,0::0::0::0::L,[1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨D,0::0::0::L,[1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h36
  have h34 : OpenRun (k+13) ⟨C,0::0::0::0::L,[2,1,1,1,1,0,1,1,0 ]⟩ t := by
    rw [show (k+13) = 5+(k+8) by omega]
    exact .step (s := ⟨C,0::0::0::0::L,[2,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨D,0::0::0::0::L,[1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h35
  have h33 : OpenRun (k+18) ⟨B,4::0::0::L,[2,1,1,1,1,0,1,1,0 ]⟩ t := by
    rw [show (k+18) = 5+(k+13) by omega]
    exact .step (s := ⟨B,4::0::0::L,[2,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,0::0::0::0::L,[2,1,1,1,1,0,1,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h34
  have h32 : OpenRun (k+21) ⟨D,1::4::0::0::L,[1,1,1,1,0,1,1,0 ]⟩ t := by
    rw [show (k+21) = 3+(k+18) by omega]
    exact .step (s := ⟨D,1::4::0::0::L,[1,1,1,1,0,1,1,0 ]⟩) (t := ⟨B,4::0::0::L,[2,1,1,1,1,0,1,1,0 ]⟩) (k := 3) (by simp [Frontier]) rfl h33
  have h31 : OpenRun (k+23) ⟨D,0::1::4::0::0::L,[1,1,1,0,1,1,0 ]⟩ t := by
    rw [show (k+23) = 2+(k+21) by omega]
    exact .step (s := ⟨D,0::1::4::0::0::L,[1,1,1,0,1,1,0 ]⟩) (t := ⟨D,1::4::0::0::L,[1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h32
  have h30 : OpenRun (k+25) ⟨D,0::0::1::4::0::0::L,[1,1,0,1,1,0 ]⟩ t := by
    rw [show (k+25) = 2+(k+23) by omega]
    exact .step (s := ⟨D,0::0::1::4::0::0::L,[1,1,0,1,1,0 ]⟩) (t := ⟨D,0::1::4::0::0::L,[1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h31
  have h29 : OpenRun (k+27) ⟨D,0::0::0::1::4::0::0::L,[1,0,1,1,0 ]⟩ t := by
    rw [show (k+27) = 2+(k+25) by omega]
    exact .step (s := ⟨D,0::0::0::1::4::0::0::L,[1,0,1,1,0 ]⟩) (t := ⟨D,0::0::1::4::0::0::L,[1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h30
  have h28 : OpenRun (k+32) ⟨C,0::0::0::1::4::0::0::L,[2,1,1,0 ]⟩ t := by
    rw [show (k+32) = 5+(k+27) by omega]
    exact .step (s := ⟨C,0::0::0::1::4::0::0::L,[2,1,1,0 ]⟩) (t := ⟨D,0::0::0::1::4::0::0::L,[1,0,1,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h29
  have h27 : OpenRun (k+37) ⟨B,4::0::1::4::0::0::L,[2,1,1,0 ]⟩ t := by
    rw [show (k+37) = 5+(k+32) by omega]
    exact .step (s := ⟨B,4::0::1::4::0::0::L,[2,1,1,0 ]⟩) (t := ⟨C,0::0::0::1::4::0::0::L,[2,1,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h28
  have h26 : OpenRun (k+40) ⟨D,1::4::0::1::4::0::0::L,[1,1,0 ]⟩ t := by
    rw [show (k+40) = 3+(k+37) by omega]
    exact .step (s := ⟨D,1::4::0::1::4::0::0::L,[1,1,0 ]⟩) (t := ⟨B,4::0::1::4::0::0::L,[2,1,1,0 ]⟩) (k := 3) (by simp [Frontier]) rfl h27
  have h25 : OpenRun (k+42) ⟨D,0::1::4::0::1::4::0::0::L,[1,0 ]⟩ t := by
    rw [show (k+42) = 2+(k+40) by omega]
    exact .step (s := ⟨D,0::1::4::0::1::4::0::0::L,[1,0 ]⟩) (t := ⟨D,1::4::0::1::4::0::0::L,[1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h26
  have h24 : OpenRun (k+47) ⟨C,0::1::4::0::1::4::0::0::L,[2 ]⟩ t := by
    rw [show (k+47) = 5+(k+42) by omega]
    exact .step (s := ⟨C,0::1::4::0::1::4::0::0::L,[2 ]⟩) (t := ⟨D,0::1::4::0::1::4::0::0::L,[1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h25
  have h23 : OpenRun (k+49) ⟨F,1::4::0::1::4::0::0::L,[1,2 ]⟩ t := by
    rw [show (k+49) = 2+(k+47) by omega]
    exact .step (s := ⟨F,1::4::0::1::4::0::0::L,[1,2 ]⟩) (t := ⟨C,0::1::4::0::1::4::0::0::L,[2 ]⟩) (k := 2) (by simp [Frontier]) rfl h24
  have h22 : OpenRun (k+50) ⟨E,4::0::1::4::0::0::L,[0,1,2 ]⟩ t := by
    rw [show (k+50) = 1+(k+49) by omega]
    exact .step (s := ⟨E,4::0::1::4::0::0::L,[0,1,2 ]⟩) (t := ⟨F,1::4::0::1::4::0::0::L,[1,2 ]⟩) (k := 1) (by simp [Frontier]) rfl h23
  have h21 : OpenRun (k+54) ⟨C,4::0::1::4::0::0::L,[1,0,1,2 ]⟩ t := by
    rw [show (k+54) = 4+(k+50) by omega]
    exact .step (s := ⟨C,4::0::1::4::0::0::L,[1,0,1,2 ]⟩) (t := ⟨E,4::0::1::4::0::0::L,[0,1,2 ]⟩) (k := 4) (by simp [Frontier]) rfl h22
  have h20 : OpenRun (k+56) ⟨E,0::1::4::0::0::L,[1,1,0,1,2 ]⟩ t := by
    rw [show (k+56) = 2+(k+54) by omega]
    exact .step (s := ⟨E,0::1::4::0::0::L,[1,1,0,1,2 ]⟩) (t := ⟨C,4::0::1::4::0::0::L,[1,0,1,2 ]⟩) (k := 2) (by simp [Frontier]) rfl h21
  have h19 : OpenRun (k+60) ⟨C,0::1::4::0::0::L,[1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+60) = 4+(k+56) by omega]
    exact .step (s := ⟨C,0::1::4::0::0::L,[1,1,1,0,1,2 ]⟩) (t := ⟨E,0::1::4::0::0::L,[1,1,0,1,2 ]⟩) (k := 4) (by simp [Frontier]) rfl h20
  have h18 : OpenRun (k+62) ⟨F,1::4::0::0::L,[1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+62) = 2+(k+60) by omega]
    exact .step (s := ⟨F,1::4::0::0::L,[1,1,1,1,0,1,2 ]⟩) (t := ⟨C,0::1::4::0::0::L,[1,1,1,0,1,2 ]⟩) (k := 2) (by simp [Frontier]) rfl h19
  have h17 : OpenRun (k+63) ⟨E,4::0::0::L,[0,1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+63) = 1+(k+62) by omega]
    exact .step (s := ⟨E,4::0::0::L,[0,1,1,1,1,0,1,2 ]⟩) (t := ⟨F,1::4::0::0::L,[1,1,1,1,0,1,2 ]⟩) (k := 1) (by simp [Frontier]) rfl h18
  have h16 : OpenRun (k+67) ⟨C,4::0::0::L,[1,0,1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+67) = 4+(k+63) by omega]
    exact .step (s := ⟨C,4::0::0::L,[1,0,1,1,1,1,0,1,2 ]⟩) (t := ⟨E,4::0::0::L,[0,1,1,1,1,0,1,2 ]⟩) (k := 4) (by simp [Frontier]) rfl h17
  have h15 : OpenRun (k+69) ⟨E,0::0::L,[1,1,0,1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+69) = 2+(k+67) by omega]
    exact .step (s := ⟨E,0::0::L,[1,1,0,1,1,1,1,0,1,2 ]⟩) (t := ⟨C,4::0::0::L,[1,0,1,1,1,1,0,1,2 ]⟩) (k := 2) (by simp [Frontier]) rfl h16
  have h14 : OpenRun (k+73) ⟨C,0::0::L,[1,1,1,0,1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+73) = 4+(k+69) by omega]
    exact .step (s := ⟨C,0::0::L,[1,1,1,0,1,1,1,1,0,1,2 ]⟩) (t := ⟨E,0::0::L,[1,1,0,1,1,1,1,0,1,2 ]⟩) (k := 4) (by simp [Frontier]) rfl h15
  have h13 : OpenRun (k+78) ⟨D,4::L,[1,1,1,0,1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+78) = 5+(k+73) by omega]
    exact .step (s := ⟨D,4::L,[1,1,1,0,1,1,1,1,0,1,2 ]⟩) (t := ⟨C,0::0::L,[1,1,1,0,1,1,1,1,0,1,2 ]⟩) (k := 5) (by simp [Frontier]) rfl h14
  have h12 : OpenRun (k+80) ⟨D,0::4::L,[1,1,0,1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+80) = 2+(k+78) by omega]
    exact .step (s := ⟨D,0::4::L,[1,1,0,1,1,1,1,0,1,2 ]⟩) (t := ⟨D,4::L,[1,1,1,0,1,1,1,1,0,1,2 ]⟩) (k := 2) (by simp [Frontier]) rfl h13
  have h11 : OpenRun (k+82) ⟨D,0::0::4::L,[1,0,1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+82) = 2+(k+80) by omega]
    exact .step (s := ⟨D,0::0::4::L,[1,0,1,1,1,1,0,1,2 ]⟩) (t := ⟨D,0::4::L,[1,1,0,1,1,1,1,0,1,2 ]⟩) (k := 2) (by simp [Frontier]) rfl h12
  have h10 : OpenRun (k+87) ⟨C,0::0::4::L,[2,1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+87) = 5+(k+82) by omega]
    exact .step (s := ⟨C,0::0::4::L,[2,1,1,1,1,0,1,2 ]⟩) (t := ⟨D,0::0::4::L,[1,0,1,1,1,1,0,1,2 ]⟩) (k := 5) (by simp [Frontier]) rfl h11
  have h9 : OpenRun (k+92) ⟨B,4::4::L,[2,1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+92) = 5+(k+87) by omega]
    exact .step (s := ⟨B,4::4::L,[2,1,1,1,1,0,1,2 ]⟩) (t := ⟨C,0::0::4::L,[2,1,1,1,1,0,1,2 ]⟩) (k := 5) (by simp [Frontier]) rfl h10
  have h8 : OpenRun (k+95) ⟨D,1::4::4::L,[1,1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+95) = 3+(k+92) by omega]
    exact .step (s := ⟨D,1::4::4::L,[1,1,1,1,0,1,2 ]⟩) (t := ⟨B,4::4::L,[2,1,1,1,1,0,1,2 ]⟩) (k := 3) (by simp [Frontier]) rfl h9
  have h7 : OpenRun (k+97) ⟨D,0::1::4::4::L,[1,1,1,0,1,2 ]⟩ t := by
    rw [show (k+97) = 2+(k+95) by omega]
    exact .step (s := ⟨D,0::1::4::4::L,[1,1,1,0,1,2 ]⟩) (t := ⟨D,1::4::4::L,[1,1,1,1,0,1,2 ]⟩) (k := 2) (by simp [Frontier]) rfl h8
  have h6 : OpenRun (k+99) ⟨D,0::0::1::4::4::L,[1,1,0,1,2 ]⟩ t := by
    rw [show (k+99) = 2+(k+97) by omega]
    exact .step (s := ⟨D,0::0::1::4::4::L,[1,1,0,1,2 ]⟩) (t := ⟨D,0::1::4::4::L,[1,1,1,0,1,2 ]⟩) (k := 2) (by simp [Frontier]) rfl h7
  have h5 : OpenRun (k+101) ⟨D,0::0::0::1::4::4::L,[1,0,1,2 ]⟩ t := by
    rw [show (k+101) = 2+(k+99) by omega]
    exact .step (s := ⟨D,0::0::0::1::4::4::L,[1,0,1,2 ]⟩) (t := ⟨D,0::0::1::4::4::L,[1,1,0,1,2 ]⟩) (k := 2) (by simp [Frontier]) rfl h6
  have h4 : OpenRun (k+106) ⟨C,0::0::0::1::4::4::L,[2,1,2 ]⟩ t := by
    rw [show (k+106) = 5+(k+101) by omega]
    exact .step (s := ⟨C,0::0::0::1::4::4::L,[2,1,2 ]⟩) (t := ⟨D,0::0::0::1::4::4::L,[1,0,1,2 ]⟩) (k := 5) (by simp [Frontier]) rfl h5
  have h3 : OpenRun (k+111) ⟨B,4::0::1::4::4::L,[2,1,2 ]⟩ t := by
    rw [show (k+111) = 5+(k+106) by omega]
    exact .step (s := ⟨B,4::0::1::4::4::L,[2,1,2 ]⟩) (t := ⟨C,0::0::0::1::4::4::L,[2,1,2 ]⟩) (k := 5) (by simp [Frontier]) rfl h4
  have h2 : OpenRun (k+114) ⟨D,1::4::0::1::4::4::L,[1,2 ]⟩ t := by
    rw [show (k+114) = 3+(k+111) by omega]
    exact .step (s := ⟨D,1::4::0::1::4::4::L,[1,2 ]⟩) (t := ⟨B,4::0::1::4::4::L,[2,1,2 ]⟩) (k := 3) (by simp [Frontier]) rfl h3
  have h1 : OpenRun (k+116) ⟨B,0::1::4::0::1::4::4::L,[2 ]⟩ t := by
    rw [show (k+116) = 2+(k+114) by omega]
    exact .step (s := ⟨B,0::1::4::0::1::4::4::L,[2 ]⟩) (t := ⟨D,1::4::0::1::4::4::L,[1,2 ]⟩) (k := 2) (by simp [Frontier]) rfl h2
  have h0 : OpenRun (k+119) ⟨D,1::0::1::4::0::1::4::4::L,[ ]⟩ t := by
    rw [show (k+119) = 3+(k+116) by omega]
    exact .step (s := ⟨D,1::0::1::4::0::1::4::4::L,[ ]⟩) (t := ⟨B,0::1::4::0::1::4::4::L,[2 ]⟩) (k := 3) (by simp [Frontier]) rfl h1
  exact h0

private theorem unary_after_C (M : List Nat) :
    OpenRun 37 ⟨C,M,[1,1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
  have hz : OpenRun 0 ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ :=
    .stop (Or.inl (by simp [Frontier]))
  have h13 : OpenRun 1 ⟨E,0::1::4::0::1::4::4::M,[0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨E,0::1::4::0::1::4::4::M,[0 ]⟩) (t := ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩) (k := 1) (by simp [Frontier]) rfl hz
  have h12 : OpenRun 5 ⟨C,0::1::4::0::1::4::4::M,[1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨C,0::1::4::0::1::4::4::M,[1,0 ]⟩) (t := ⟨E,0::1::4::0::1::4::4::M,[0 ]⟩) (k := 4) (by simp [Frontier]) rfl h13
  have h11 : OpenRun 7 ⟨F,1::4::0::1::4::4::M,[1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨F,1::4::0::1::4::4::M,[1,1,0 ]⟩) (t := ⟨C,0::1::4::0::1::4::4::M,[1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h12
  have h10 : OpenRun 8 ⟨E,4::0::1::4::4::M,[0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨E,4::0::1::4::4::M,[0,1,1,0 ]⟩) (t := ⟨F,1::4::0::1::4::4::M,[1,1,0 ]⟩) (k := 1) (by simp [Frontier]) rfl h11
  have h9 : OpenRun 12 ⟨C,4::0::1::4::4::M,[1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨C,4::0::1::4::4::M,[1,0,1,1,0 ]⟩) (t := ⟨E,4::0::1::4::4::M,[0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h10
  have h8 : OpenRun 14 ⟨E,0::1::4::4::M,[1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨E,0::1::4::4::M,[1,1,0,1,1,0 ]⟩) (t := ⟨C,4::0::1::4::4::M,[1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h9
  have h7 : OpenRun 18 ⟨C,0::1::4::4::M,[1,1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨C,0::1::4::4::M,[1,1,1,0,1,1,0 ]⟩) (t := ⟨E,0::1::4::4::M,[1,1,0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h8
  have h6 : OpenRun 20 ⟨F,1::4::4::M,[1,1,1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨F,1::4::4::M,[1,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,0::1::4::4::M,[1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h7
  have h5 : OpenRun 21 ⟨E,4::4::M,[0,1,1,1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨E,4::4::M,[0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨F,1::4::4::M,[1,1,1,1,0,1,1,0 ]⟩) (k := 1) (by simp [Frontier]) rfl h6
  have h4 : OpenRun 25 ⟨C,4::4::M,[1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨C,4::4::M,[1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨E,4::4::M,[0,1,1,1,1,0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h5
  have h3 : OpenRun 27 ⟨E,4::M,[1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨E,4::M,[1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,4::4::M,[1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h4
  have h2 : OpenRun 31 ⟨C,4::M,[1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨C,4::M,[1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨E,4::M,[1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h3
  have h1 : OpenRun 33 ⟨E,M,[1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨E,M,[1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,4::M,[1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h2
  have h0 : OpenRun 37 ⟨C,M,[1,1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨F,1::0::1::4::0::1::4::4::M,[ ]⟩ := by
    exact .step (s := ⟨C,M,[1,1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨E,M,[1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h1
  exact h0

/-- One successful carry preserves the marker. -/
theorem unary_lift_C {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨C,M,[]⟩)
    (hi : GoodWord L) :
    OpenRun (156+k) ⟨D,unaryMarker L,[]⟩ ⟨F,unaryMarker M,[]⟩ := by
  have H := h.then_offer (inv_D _ hi) [1,1,1,1,1,0,1,1,1,1,0,1,1,0] (unary_after_C M)
  have H' := unary_entry H
  rw [show k+37+119 = 156+k by omega] at H'
  exact H'

private theorem unary_after_E (M : List Nat) :
    OpenRun 128 ⟨E,M,[1,1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
  have hz : OpenRun 0 ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ :=
    .stop (Or.inl (by simp [Frontier]))
  have h43 : OpenRun 2 ⟨F,1::4::0::1::4::4::0::0::M,[1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨F,1::4::0::1::4::4::0::0::M,[1,0 ]⟩) (t := ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩) (k := 2) (by simp [Frontier]) rfl hz
  have h42 : OpenRun 3 ⟨E,4::0::1::4::4::0::0::M,[0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,4::0::1::4::4::0::0::M,[0,1,0 ]⟩) (t := ⟨F,1::4::0::1::4::4::0::0::M,[1,0 ]⟩) (k := 1) (by simp [Frontier]) rfl h43
  have h41 : OpenRun 7 ⟨C,4::0::1::4::4::0::0::M,[1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,4::0::1::4::4::0::0::M,[1,0,1,0 ]⟩) (t := ⟨E,4::0::1::4::4::0::0::M,[0,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h42
  have h40 : OpenRun 9 ⟨E,0::1::4::4::0::0::M,[1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,0::1::4::4::0::0::M,[1,1,0,1,0 ]⟩) (t := ⟨C,4::0::1::4::4::0::0::M,[1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h41
  have h39 : OpenRun 13 ⟨C,0::1::4::4::0::0::M,[1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,0::1::4::4::0::0::M,[1,1,1,0,1,0 ]⟩) (t := ⟨E,0::1::4::4::0::0::M,[1,1,0,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h40
  have h38 : OpenRun 15 ⟨F,1::4::4::0::0::M,[1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨F,1::4::4::0::0::M,[1,1,1,1,0,1,0 ]⟩) (t := ⟨C,0::1::4::4::0::0::M,[1,1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h39
  have h37 : OpenRun 16 ⟨E,4::4::0::0::M,[0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,4::4::0::0::M,[0,1,1,1,1,0,1,0 ]⟩) (t := ⟨F,1::4::4::0::0::M,[1,1,1,1,0,1,0 ]⟩) (k := 1) (by simp [Frontier]) rfl h38
  have h36 : OpenRun 20 ⟨C,4::4::0::0::M,[1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,4::4::0::0::M,[1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨E,4::4::0::0::M,[0,1,1,1,1,0,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h37
  have h35 : OpenRun 22 ⟨E,4::0::0::M,[1,1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,4::0::0::M,[1,1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨C,4::4::0::0::M,[1,0,1,1,1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h36
  have h34 : OpenRun 26 ⟨C,4::0::0::M,[1,1,1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,4::0::0::M,[1,1,1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨E,4::0::0::M,[1,1,0,1,1,1,1,0,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h35
  have h33 : OpenRun 28 ⟨E,0::0::M,[1,1,1,1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,0::0::M,[1,1,1,1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨C,4::0::0::M,[1,1,1,0,1,1,1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h34
  have h32 : OpenRun 32 ⟨C,0::0::M,[1,1,1,1,1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,0::0::M,[1,1,1,1,1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨E,0::0::M,[1,1,1,1,0,1,1,1,1,0,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h33
  have h31 : OpenRun 37 ⟨D,4::M,[1,1,1,1,1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,4::M,[1,1,1,1,1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨C,0::0::M,[1,1,1,1,1,0,1,1,1,1,0,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h32
  have h30 : OpenRun 39 ⟨D,0::4::M,[1,1,1,1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,0::4::M,[1,1,1,1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨D,4::M,[1,1,1,1,1,0,1,1,1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h31
  have h29 : OpenRun 41 ⟨D,0::0::4::M,[1,1,1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,0::0::4::M,[1,1,1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨D,0::4::M,[1,1,1,1,0,1,1,1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h30
  have h28 : OpenRun 43 ⟨D,0::0::0::4::M,[1,1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,0::0::0::4::M,[1,1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨D,0::0::4::M,[1,1,1,0,1,1,1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h29
  have h27 : OpenRun 45 ⟨D,0::0::0::0::4::M,[1,0,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,0::0::0::0::4::M,[1,0,1,1,1,1,0,1,0 ]⟩) (t := ⟨D,0::0::0::4::M,[1,1,0,1,1,1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h28
  have h26 : OpenRun 50 ⟨C,0::0::0::0::4::M,[2,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,0::0::0::0::4::M,[2,1,1,1,1,0,1,0 ]⟩) (t := ⟨D,0::0::0::0::4::M,[1,0,1,1,1,1,0,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h27
  have h25 : OpenRun 55 ⟨B,4::0::0::4::M,[2,1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨B,4::0::0::4::M,[2,1,1,1,1,0,1,0 ]⟩) (t := ⟨C,0::0::0::0::4::M,[2,1,1,1,1,0,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h26
  have h24 : OpenRun 58 ⟨D,1::4::0::0::4::M,[1,1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,1::4::0::0::4::M,[1,1,1,1,0,1,0 ]⟩) (t := ⟨B,4::0::0::4::M,[2,1,1,1,1,0,1,0 ]⟩) (k := 3) (by simp [Frontier]) rfl h25
  have h23 : OpenRun 60 ⟨D,0::1::4::0::0::4::M,[1,1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,0::1::4::0::0::4::M,[1,1,1,0,1,0 ]⟩) (t := ⟨D,1::4::0::0::4::M,[1,1,1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h24
  have h22 : OpenRun 62 ⟨D,0::0::1::4::0::0::4::M,[1,1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,0::0::1::4::0::0::4::M,[1,1,0,1,0 ]⟩) (t := ⟨D,0::1::4::0::0::4::M,[1,1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h23
  have h21 : OpenRun 64 ⟨D,0::0::0::1::4::0::0::4::M,[1,0,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,0::0::0::1::4::0::0::4::M,[1,0,1,0 ]⟩) (t := ⟨D,0::0::1::4::0::0::4::M,[1,1,0,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h22
  have h20 : OpenRun 69 ⟨C,0::0::0::1::4::0::0::4::M,[2,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,0::0::0::1::4::0::0::4::M,[2,1,0 ]⟩) (t := ⟨D,0::0::0::1::4::0::0::4::M,[1,0,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h21
  have h19 : OpenRun 74 ⟨D,4::0::1::4::0::0::4::M,[2,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,4::0::1::4::0::0::4::M,[2,1,0 ]⟩) (t := ⟨C,0::0::0::1::4::0::0::4::M,[2,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h20
  have h18 : OpenRun 75 ⟨C,4::0::1::4::0::0::4::M,[0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,4::0::1::4::0::0::4::M,[0,1,1,0 ]⟩) (t := ⟨D,4::0::1::4::0::0::4::M,[2,1,0 ]⟩) (k := 1) (by simp [Frontier]) rfl h19
  have h17 : OpenRun 77 ⟨E,0::1::4::0::0::4::M,[1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,0::1::4::0::0::4::M,[1,0,1,1,0 ]⟩) (t := ⟨C,4::0::1::4::0::0::4::M,[0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h18
  have h16 : OpenRun 81 ⟨C,0::1::4::0::0::4::M,[1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,0::1::4::0::0::4::M,[1,1,0,1,1,0 ]⟩) (t := ⟨E,0::1::4::0::0::4::M,[1,0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h17
  have h15 : OpenRun 83 ⟨F,1::4::0::0::4::M,[1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨F,1::4::0::0::4::M,[1,1,1,0,1,1,0 ]⟩) (t := ⟨C,0::1::4::0::0::4::M,[1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h16
  have h14 : OpenRun 84 ⟨E,4::0::0::4::M,[0,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,4::0::0::4::M,[0,1,1,1,0,1,1,0 ]⟩) (t := ⟨F,1::4::0::0::4::M,[1,1,1,0,1,1,0 ]⟩) (k := 1) (by simp [Frontier]) rfl h15
  have h13 : OpenRun 88 ⟨C,4::0::0::4::M,[1,0,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,4::0::0::4::M,[1,0,1,1,1,0,1,1,0 ]⟩) (t := ⟨E,4::0::0::4::M,[0,1,1,1,0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h14
  have h12 : OpenRun 90 ⟨E,0::0::4::M,[1,1,0,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,0::0::4::M,[1,1,0,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,4::0::0::4::M,[1,0,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h13
  have h11 : OpenRun 94 ⟨C,0::0::4::M,[1,1,1,0,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,0::0::4::M,[1,1,1,0,1,1,1,0,1,1,0 ]⟩) (t := ⟨E,0::0::4::M,[1,1,0,1,1,1,0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h12
  have h10 : OpenRun 99 ⟨D,4::4::M,[1,1,1,0,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,4::4::M,[1,1,1,0,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,0::0::4::M,[1,1,1,0,1,1,1,0,1,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h11
  have h9 : OpenRun 101 ⟨D,0::4::4::M,[1,1,0,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,0::4::4::M,[1,1,0,1,1,1,0,1,1,0 ]⟩) (t := ⟨D,4::4::M,[1,1,1,0,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h10
  have h8 : OpenRun 103 ⟨D,0::0::4::4::M,[1,0,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,0::0::4::4::M,[1,0,1,1,1,0,1,1,0 ]⟩) (t := ⟨D,0::4::4::M,[1,1,0,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h9
  have h7 : OpenRun 108 ⟨C,0::0::4::4::M,[2,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,0::0::4::4::M,[2,1,1,1,0,1,1,0 ]⟩) (t := ⟨D,0::0::4::4::M,[1,0,1,1,1,0,1,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h8
  have h6 : OpenRun 113 ⟨D,4::4::4::M,[2,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨D,4::4::4::M,[2,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,0::0::4::4::M,[2,1,1,1,0,1,1,0 ]⟩) (k := 5) (by simp [Frontier]) rfl h7
  have h5 : OpenRun 114 ⟨C,4::4::4::M,[0,1,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,4::4::4::M,[0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨D,4::4::4::M,[2,1,1,1,0,1,1,0 ]⟩) (k := 1) (by simp [Frontier]) rfl h6
  have h4 : OpenRun 116 ⟨E,4::4::M,[1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,4::4::M,[1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,4::4::4::M,[0,1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h5
  have h3 : OpenRun 120 ⟨C,4::4::M,[1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,4::4::M,[1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨E,4::4::M,[1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h4
  have h2 : OpenRun 122 ⟨E,4::M,[1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,4::M,[1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,4::4::M,[1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h3
  have h1 : OpenRun 126 ⟨C,4::M,[1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨C,4::M,[1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨E,4::M,[1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 4) (by simp [Frontier]) rfl h2
  have h0 : OpenRun 128 ⟨E,M,[1,1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
    exact .step (s := ⟨E,M,[1,1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (t := ⟨C,4::M,[1,1,1,1,0,1,1,1,1,0,1,1,0 ]⟩) (k := 2) (by simp [Frontier]) rfl h1
  exact h0

/-- A farther overflow changes the prefix and exposes the C0 boundary. -/
theorem unary_lift_E {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨E,M,[]⟩)
    (hi : GoodWord L) :
    OpenRun (247+k) ⟨D,unaryMarker L,[]⟩ ⟨C,0::1::4::0::1::4::4::0::0::M,[0 ]⟩ := by
  have H := h.then_offer (inv_D _ hi) [1,1,1,1,1,0,1,1,1,1,0,1,1,0] (unary_after_E M)
  have H' := unary_entry H
  rw [show k+128+119 = 247+k by omega] at H'
  exact H'

/-- Exact range of single increments under the new marker, for arbitrary
farther blocks. Popcount is a potential that telescopes all carry costs. -/
theorem unary_binary_range (r : Nat) (bs : List Bool) (T : List Nat)
    (hT : GoodWord T) (h : bval bs+r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+r ∧
      k+10*pop cs=171*r+10*pop bs ∧
      FIter r k (unaryMarker (bitsL bs++T)) (unaryMarker (bitsL cs++T)) := by
  induction r generalizing bs with
  | zero => exact ⟨bs,0,rfl,by omega,by omega,.nil _⟩
  | succ r ih =>
    obtain ⟨a,ds,ha⟩ := bump_exists (show bval bs+1 < 2^bs.length by omega)
    obtain ⟨hl,hv,hp⟩ := bump_spec ha
    have hr : bval ds+r < 2^ds.length := by rw [hl,hv]; omega
    obtain ⟨cs,k,hc,hcv,hcost,hiter⟩ := ih ds hr
    have H := unary_lift_C (bump_open_tail ha T hT) (good_append (bits_good bs) hT)
    exact ⟨cs,156+(5+10*a)+k,by rw [hc,hl],by omega,by omega,.cons H hiter⟩

/-- Closed A return range in the third observed normalization regime. -/
theorem A_unary_range (a r : Nat) (bs : List Bool) (T : List Nat)
    (hT : GoodWord T) (h : bval bs+baseCount a r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+baseCount a r ∧
      k+10*pop cs=220*baseCount a r+15*r+10*pop bs ∧
      Path k ⟨A,aWord (a+1) (1::unaryMarker (bitsL bs++T)),[]⟩
        ⟨A,aWord (a+r+1) (1::unaryMarker (bitsL cs++T)),[]⟩ := by
  obtain ⟨cs,k,hl,hv,hk,hi⟩ := unary_binary_range (baseCount a r) bs T hT h
  have hg : GoodWord (unaryMarker (bitsL bs++T)) := by
    apply good_append
    · simp [GoodWord,allowed]
    · exact good_append (bits_good bs) hT
  exact ⟨cs,15*r+49*baseCount a r+k,hl,hv,by omega,A_marker_range a r k hi hg⟩

#print axioms unary_lift_C
#print axioms unary_lift_E
#print axioms unary_binary_range
#print axioms A_unary_range
end H013Separator
