import Raw134LdRF39Base
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent1Raw134LdRF39
open BB6Coverage.Agent31Pump
open BB6Coverage.Agent1Raw134LdRD (W C Rch Pos M ER EL rch_trans pos_trans sweepL' sweepR' rep_rotate)
open BB6Coverage.Agent1Raw134LdLate (table)

def X (m b : Nat) := C (W "111010"++O 17++W "010"++O (m+5)++S (b+1)) []
def Y (m b : Nat) := C (W "111010"++O 8++W "0"++O (m+5)++S (b+1)) []
structure Special (p : PartialMachine) : Prop where
  xpre : ∀ L, Pos p (C (W "111010"++O 17++W "010"++L) []) (B (W "111"++L) (O 5++Z 15++O 8))
  ypre : ∀ L, Pos p (C (W "111010"++O 8++W "0"++L) []) (B (W "111"++L) (O 3++Z 6++O 8))
  onepre : M p (W "111010") (W "1") (W "1") (W "001111")

theorem xentry {p : PartialMachine} (kit : Kit p) (sp : Special p) (m b : Nat) :
    Pos p (X m b) (H 0 b (Z m++O 5++Z 15++O 8)) := by
  let R := O 5++Z 15++O 8
  have h0 := sp.xpre (O (m+5)++S (b+1))
  have h0' : Pos p (X m b) (B (W "111"++O (m+2+3)++S (b+1)) R) := by
    simpa only [X,R,List.append_assoc] using h0
  have h1 := body kit (m+2) b R
  have h2 := kit.exit.go (W "111"++S (b+1)) (Z m++R)
  have h2' : Rch p (C (W "111"++S (b+1)) (W "001"++Z (m+2+1)++R))
      (H 0 b (Z m++O 5++Z 15++O 8)) := by
    rw [show m+2+1=3+m by omega,Zadd 3 m]
    simpa only [R,H,List.append_assoc,show W ""=[] from rfl,List.nil_append,
      show W "001000"=W "001"++Z 3 from rfl,show W "111"=O (0+3) from rfl] using h2
  exact pos_trans h0' (rch_trans h1 h2')

theorem yentry {p : PartialMachine} (kit : Kit p) (sp : Special p) (m b : Nat) :
    Pos p (Y m b) (H 0 b (Z m++O 3++Z 6++O 8)) := by
  let R := O 3++Z 6++O 8
  have h0 := sp.ypre (O (m+5)++S (b+1))
  have h0' : Pos p (Y m b) (B (W "111"++O (m+2+3)++S (b+1)) R) := by
    simpa only [Y,R,List.append_assoc] using h0
  have h1 := body kit (m+2) b R
  have h2 := kit.exit.go (W "111"++S (b+1)) (Z m++R)
  have h2' : Rch p (C (W "111"++S (b+1)) (W "001"++Z (m+2+1)++R))
      (H 0 b (Z m++O 3++Z 6++O 8)) := by
    rw [show m+2+1=3+m by omega,Zadd 3 m]
    simpa only [R,H,List.append_assoc,show W ""=[] from rfl,List.nil_append,
      show W "001000"=W "001"++Z 3 from rfl,show W "111"=O (0+3) from rfl] using h2
  exact pos_trans h0' (rch_trans h1 h2')

theorem reduceAux {p : PartialMachine} (kit : Kit p) (k j s r b : Nat) (R : List Bool) :
    ∃ b', Rch p (H (7*j+5) b (Z (7*k+s)++O r++R))
      (H (7*(j+k)+5) b' (Z s++O r++R)) := by
  induction k generalizing j b with
  | zero =>
    exact ⟨b,by simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero]; exact ⟨0,rfl⟩⟩
  | succ k rec =>
    let U := Z (7*k+s)++O r++R
    have h := A4 kit (7*j+3) b (Z 3++U)
    have h' : Rch p (H (7*j+5) b (Z (7*(k+1)+s)++O r++R))
        (H 0 b (Z (7*j+3)++O 8++(Z 3++U))) := by
      rw [show 7*(k+1)+s=4+(3+(7*k+s)) by omega]
      have e : Z (4+(3+(7*k+s)))=Z 4++Z 3++Z (7*k+s) := by
        rw [Zadd 4 (3+(7*k+s)), Zadd 3 (7*k+s),List.append_assoc]
      rw [e]
      simpa only [U,List.append_assoc] using h
    obtain ⟨b1,h1⟩ := F kit j 6 b (Z 3++U) U (end3 kit U)
    have h1' : Rch p (H 0 b (Z (7*j+3)++O 8++(Z 3++U))) (H (7*(j+1)+5) b1 U) := by
      rw [show 7*(j+1)+5=7*j+6+6 by omega]
      exact h1
    obtain ⟨b2,h2⟩ := rec (j+1) b1
    refine ⟨b2,?_⟩
    rw [show 7*(j+(k+1))+5=7*((j+1)+k)+5 by omega]
    exact rch_trans h' (rch_trans h1' h2)

theorem reduceGap {p : PartialMachine} (kit : Kit p) (k s r b : Nat) (R : List Bool) :
    ∃ b', Rch p (H 0 b (Z (7*(k+1)+s)++O r++R))
      (H (7*k+5) b' (Z s++O r++R)) := by
  let U := Z (7*k+s)++O r++R
  have h := B4 kit b (Z 3++U) U (end3 kit U)
  have h' : Rch p (H 0 b (Z (7*(k+1)+s)++O r++R)) (H 5 (b+1) U) := by
    rw [show 7*(k+1)+s=4+(3+(7*k+s)) by omega]
    have e : Z (4+(3+(7*k+s)))=Z 4++Z 3++Z (7*k+s) := by
      rw [Zadd 4 (3+(7*k+s)), Zadd 3 (7*k+s),List.append_assoc]
    rw [e]
    simpa only [U,List.append_assoc] using h
  obtain ⟨b',hr⟩ := reduceAux kit k 0 s r (b+1) R
  refine ⟨b',?_⟩
  exact rch_trans h' (by simpa only [Nat.zero_add,Nat.mul_zero] using hr)

theorem onesTransfer {p : PartialMachine} (kit : Kit p) (sp : Special p) (a r b : Nat) (R : List Bool) :
    Rch p (H a b (O (r+1)++R)) (C (O (a+r+7)++S (b+1)) (W "001"++R)) := by
  let L := O (a+3)++S (b+1)
  have h := sp.onepre.go L (O r++R)
  have h' : Rch p (H a b (O (r+1)++R)) (C (W "1"++L) (W "001"++O (r+3)++R)) := by
    rw [show r+1=1+r by omega,Oadd 1 r,show r+3=3+r by omega,Oadd 3 r]
    simpa only [H,L,← List.append_assoc,show W "1"=O 1 from rfl,
      show W "001"++O 3=W "001111" from rfl] using h
  have hs := sweepR' (lp:=W "") (rp:=W "001") (I:=W "1") (O:=W "1") kit.push1 (r+3) (W "1"++L) R
  have eq : O (r+3)++W "1"++L = O (a+r+7)++S (b+1) := by
    rw [show a+r+7=(r+3)+(1+(a+3)) by omega,Oadd (r+3) (1+(a+3)),Oadd 1 (a+3)]
    simp only [L,List.append_assoc,show W "1"=O 1 from rfl]
  have hs' : Rch p (C (W "1"++L) (W "001"++O (r+3)++R))
      (C (O (a+r+7)++S (b+1)) (W "001"++R)) := by
    simpa only [show W ""=[] from rfl,List.nil_append,show ∀ n, rep (W "1") n=O n from fun _=>rfl,← List.append_assoc,eq] using hs
  exact rch_trans h' hs'

theorem ones3 {p : PartialMachine} (kit : Kit p) (sp : Special p) (a r b : Nat) (R : List Bool) :
    Rch p (H a b (O (r+1)++Z 3++R)) (H (a+r+4) b R) := by
  have h := onesTransfer kit sp a r b (Z 3++R)
  have h' : Rch p (H a b (O (r+1)++Z 3++R)) (C (O (a+r+7)++S (b+1)) (W "001"++(Z 3++R))) := by
    simpa only [List.append_assoc] using h
  exact rch_trans h' (end3 kit R _)

theorem onesY {p : PartialMachine} (kit : Kit p) (sp : Special p) (a b : Nat) :
    Rch p (H a b (O 8++Z 1++O 8)) (Y (a+9) b) := by
  let L := O (a+14)++S (b+1)
  have h := onesTransfer kit sp a 7 b (Z 1++O 8)
  have h0 : Rch p (H a b (O 8++Z 1++O 8)) (C L (W "001"++Z 1++O 8)) := by
    simpa only [L,List.append_assoc,show a+7+7=a+14 by omega] using h
  have h1 := kit.pushC.go L (O 7)
  have h1' : Rch p (C L (W "001"++Z 1++O 8)) (C (W "110"++L) (W "001"++O 6)) := by
    simpa only [show W ""=[] from rfl,List.nil_append,show W "001"++Z 1++O 8=W "00101"++O 7 from rfl,
      show W "00"++O 7=W "001"++O 6 from rfl] using h1
  have h2 := sweepR' (lp:=W "") (rp:=W "001") (I:=W "1") (O:=W "1") kit.push1 6 (W "110"++L) []
  have h2' : Rch p (C (W "110"++L) (W "001"++O 6)) (C (O 8++W "0"++L) (W "001")) := by
    simpa only [show W ""=[] from rfl,List.nil_append,List.append_nil,
      show rep (W "1") 6=O 6 from rfl,← List.append_assoc,show O 6++W "110"=O 8++W "0" from rfl] using h2
  have h3 := end0 kit (O 8++W "0"++L)
  have h3' : Rch p (C (O 8++W "0"++L) (W "001")) (Y (a+9) b) := by
    simpa only [Y,L,List.append_assoc,List.append_nil] using h3
  exact rch_trans h0 (rch_trans h1' (rch_trans h2' h3'))

theorem gapX {p : PartialMachine} (kit : Kit p) (a b : Nat) :
    Rch p (H (a+2) b (Z 2++O 15)) (X a b) := by
  let L := W "111010"++O (a+2+3)++S (b+1)
  have h := sweepR' (lp:=W "") (rp:=W "001") (I:=W "1") (O:=W "1") kit.push1 14 L []
  have h' : Rch p (H (a+2) b (Z 2++O 15)) (C (O 17++W "010"++O (a+5)++S (b+1)) (W "001")) := by
    simpa only [H,L,show W ""=[] from rfl,List.nil_append,List.append_nil,
      show W "001"++rep (W "1") 14=Z 2++O 15 from rfl,
      ← List.append_assoc,show rep (W "1") 14++W "111010"=O 17++W "010" from rfl] using h
  have he := end0 kit (O 17++W "010"++O (a+5)++S (b+1))
  exact rch_trans h' (by simpa only [X,List.append_nil,List.append_assoc] using he)

theorem phaseX {p : PartialMachine} (kit : Kit p) (sp : Special p) (n b : Nat) :
    ∃ b', Pos p (X (14*n+10) b) (Y (14*n+28) b') := by
  have h0 := xentry kit sp (14*n+10) b
  obtain ⟨b1,h1⟩ := F kit (2*n+1) 3 b (Z 15++O 8) (Z 12++O 8) (end3 kit (Z 12++O 8))
  have h1' : Rch p (H 0 b (Z (14*n+10)++O 5++Z 15++O 8)) (H (14*n+16) b1 (Z 12++O 8)) := by
    simpa only [List.append_assoc,show 7*(2*n+1)+3=14*n+10 by omega,
      show 7*(2*n+1)+3+6=14*n+16 by omega] using h1
  have h2 := A4 kit (14*n+14) b1 (Z 8++O 8)
  have h2' : Rch p (H (14*n+16) b1 (Z 12++O 8)) (H 0 b1 (Z (14*n+14)++O 8++Z 8++O 8)) := by
    simpa only [List.append_assoc,← List.append_assoc (Z 4) (Z 8),show Z 4++Z 8=Z 12 from rfl] using h2
  obtain ⟨b2,h3⟩ := reduceGap kit (2*n+1) 0 8 b1 (Z 8++O 8)
  have h3' : Rch p (H 0 b1 (Z (14*n+14)++O 8++Z 8++O 8)) (H (14*n+12) b2 (O 8++Z 8++O 8)) := by
    simpa only [List.append_assoc,show 7*(2*n+1+1)+0=14*n+14 by omega,
      show 7*(2*n+1)+5=14*n+12 by omega,show Z 0=[] from rfl,List.nil_append] using h3
  have h4 := ones3 kit sp (14*n+12) 7 b2 (Z 5++O 8)
  have h4' : Rch p (H (14*n+12) b2 (O 8++Z 8++O 8)) (H (14*n+23) b2 (Z 5++O 8)) := by
    simpa only [List.append_assoc,← List.append_assoc (Z 3) (Z 5),show Z 3++Z 5=Z 8 from rfl,
      show 14*n+12+7+4=14*n+23 by omega] using h4
  have h5 := A4 kit (14*n+21) b2 (Z 1++O 8)
  have h5' : Rch p (H (14*n+23) b2 (Z 5++O 8)) (H 0 b2 (Z (14*n+21)++O 8++Z 1++O 8)) := by
    simpa only [← List.append_assoc,show Z 4++Z 1=Z 5 from rfl] using h5
  obtain ⟨b3,h6⟩ := reduceGap kit (2*n+2) 0 8 b2 (Z 1++O 8)
  have h6' : Rch p (H 0 b2 (Z (14*n+21)++O 8++Z 1++O 8)) (H (14*n+19) b3 (O 8++Z 1++O 8)) := by
    simpa only [List.append_assoc,show 7*(2*n+2+1)+0=14*n+21 by omega,
      show 7*(2*n+2)+5=14*n+19 by omega,show Z 0=[] from rfl,List.nil_append] using h6
  have h7 := onesY kit sp (14*n+19) b3
  exact ⟨b3,pos_trans h0 (rch_trans h1' (rch_trans h2' (rch_trans h3' (rch_trans h4' (rch_trans h5' (rch_trans h6' h7))))))⟩

theorem phaseY {p : PartialMachine} (kit : Kit p) (sp : Special p) (n b : Nat) :
    ∃ b', Pos p (Y (14*n+28) b) (X (14*(n+1)+10) b') := by
  have h0 := yentry kit sp (14*n+28) b
  obtain ⟨b1,h1⟩ := reduceGap kit (2*n+3) 0 3 b (Z 6++O 8)
  have h1' : Rch p (H 0 b (Z (14*n+28)++O 3++Z 6++O 8)) (H (14*n+26) b1 (O 3++Z 6++O 8)) := by
    simpa only [List.append_assoc,show 7*(2*n+3+1)+0=14*n+28 by omega,
      show 7*(2*n+3)+5=14*n+26 by omega,show Z 0=[] from rfl,List.nil_append] using h1
  have h2 := ones3 kit sp (14*n+26) 2 b1 (Z 3++O 8)
  have h2' : Rch p (H (14*n+26) b1 (O 3++Z 6++O 8)) (H (14*n+32) b1 (Z 3++O 8)) := by
    simpa only [List.append_assoc,← List.append_assoc (Z 3) (Z 3),show Z 3++Z 3=Z 6 from rfl,
      show 14*n+26+2+4=14*n+32 by omega] using h2
  have h3 := A3 kit (14*n+30) b1 (O 6)
  have h3' : Rch p (H (14*n+32) b1 (Z 3++O 8)) (H 0 b1 (Z (14*n+30)++O 15)) := by
    have e : Z (14*n+30)++O 9++O 6=Z (14*n+30)++O 15 := by
      rw [List.append_assoc,show O 9++O 6=O 15 from rfl]
    rw [← e]
    simpa only [← List.append_assoc,show W "00011"++O 6=Z 3++O 8 from rfl] using h3
  obtain ⟨b2,h4⟩ := reduceGap kit (2*n+3) 2 15 b1 []
  have h4' : Rch p (H 0 b1 (Z (14*n+30)++O 15)) (H (14*n+26) b2 (Z 2++O 15)) := by
    simpa only [List.append_nil,show 7*(2*n+3+1)+2=14*n+30 by omega,
      show 7*(2*n+3)+5=14*n+26 by omega] using h4
  have h5 := gapX kit (14*n+24) b2
  refine ⟨b2,?_⟩
  rw [show 14*(n+1)+10=14*n+24 by omega]
  exact pos_trans h0 (rch_trans h1' (rch_trans h2' (rch_trans h3' (rch_trans h4' h5))))

theorem epoch {p : PartialMachine} (kit : Kit p) (sp : Special p) (n b : Nat) :
    ∃ b', Pos p (X (14*n+10) b) (X (14*(n+1)+10) b') := by
  obtain ⟨b1,h1⟩ := phaseX kit sp n b
  obtain ⟨b2,h2⟩ := phaseY kit sp n b1
  exact ⟨b2,pos_trans h1 h2.rch⟩

noncomputable def counter {p : PartialMachine} (kit : Kit p) (sp : Special p) : Nat → Nat
  | 0 => 6
  | n+1 => Classical.choose (epoch kit sp n (counter kit sp n))
noncomputable def family {p : PartialMachine} (kit : Kit p) (sp : Special p) (n : Nat) : Z0 :=
  X (14*n+10) (counter kit sp n)
theorem growth {p : PartialMachine} (kit : Kit p) (sp : Special p) (n : Nat) :
    Pos p (family kit sp n) (family kit sp (n+1)) :=
  Classical.choose_spec (epoch kit sp n (counter kit sp n))

end BB6Coverage.Agent1Raw134LdRF39
