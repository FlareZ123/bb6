import Raw134LdLateCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent1Raw134LdRD
open BB6Coverage.Agent31Pump
open BB6Coverage.Agent1Raw134LdLate (table cfg Sec)

def W (s : String) : List Bool := s.toList.map (fun c => c == '1')
def C (l r : List Bool) : Z0 := cfg ⟨l,r⟩
def Rch (p : PartialMachine) (a b : Z0) : Prop := ∃ k, run0 p k a = some b
def Pos (p : PartialMachine) (a b : Z0) : Prop := ∃ k, 0 < k ∧ run0 p k a = some b

theorem rch_trans {p : PartialMachine} {a b c : Z0} (ha : Rch p a b) (hb : Rch p b c) : Rch p a c := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨k+j,join0 hk hj⟩

theorem pos_trans {p : PartialMachine} {a b c : Z0} (ha : Pos p a b) (hb : Rch p b c) : Pos p a c := by
  obtain ⟨k,hp,hk⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨k+j,by omega,join0 hk hj⟩

theorem Pos.rch {p : PartialMachine} {a b : Z0} (h : Pos p a b) : Rch p a b := by
  obtain ⟨k,_,hk⟩ := h
  exact ⟨k,hk⟩

def M (p : PartialMachine) (lp rp lo ro : List Bool) : Prop :=
  ∃ k, ∀ L R, run0 p k (C (lp++L) (rp++R)) = some (C (lo++L) (ro++R))
def ER (p : PartialMachine) (lp rp lo ro : List Bool) : Prop :=
  ∃ k, 0 < k ∧ ∀ L, run0 p k (C (lp++L) rp) = some (C (lo++L) ro)
def EL (p : PartialMachine) (lp rp lo ro : List Bool) : Prop :=
  ∃ k, ∀ R, run0 p k (C lp (rp++R)) = some (C lo (ro++R))

theorem M.go {p : PartialMachine} {lp rp lo ro : List Bool} (h : M p lp rp lo ro) (L R : List Bool) :
    Rch p (C (lp++L) (rp++R)) (C (lo++L) (ro++R)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk L R⟩

theorem ER.go {p : PartialMachine} {lp rp lo ro : List Bool} (h : ER p lp rp lo ro) (L : List Bool) :
    Pos p (C (lp++L) rp) (C (lo++L) ro) := by
  obtain ⟨k,hp,hk⟩ := h
  exact ⟨k,hp,hk L⟩

theorem EL.go {p : PartialMachine} {lp rp lo ro : List Bool} (h : EL p lp rp lo ro) (R : List Bool) :
    Rch p (C lp (rp++R)) (C lo (ro++R)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk R⟩

theorem sweepL' {p : PartialMachine} {lp rp I O : List Bool}
    (h : M p (lp++I) rp lp (rp++O)) (n : Nat) (L R : List Bool) :
    Rch p (C (lp++rep I n++L) (rp++R)) (C (lp++L) (rp++rep O n++R)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*n,?_⟩
  have H := sweepL p 2 (false::lp) rp I O k (by intro L R; simpa only [C,cfg,List.cons_append,List.append_assoc] using hk L R) n L R
  simpa only [C,cfg,List.cons_append,List.append_assoc] using H

theorem sweepR' {p : PartialMachine} {lp rp I O : List Bool}
    (h : M p lp (rp++I) (lp++O) rp) (n : Nat) (L R : List Bool) :
    Rch p (C (lp++L) (rp++rep I n++R)) (C (lp++rep O n++L) (rp++R)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*n,?_⟩
  have H := sweepR p 2 (false::lp) rp I O k (by intro L R; simpa only [C,cfg,List.cons_append,List.append_assoc] using hk L R) n L R
  simpa only [C,cfg,List.cons_append,List.append_assoc] using H

theorem rep_rotate (A B : List Bool) (n : Nat) :
    rep (A++B) n ++ A = A ++ rep (B++A) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    calc
      _ = (A++B) ++ (rep (A++B) n ++ A) := by simp only [rep,List.append_assoc]
      _ = (A++B) ++ (A ++ rep (B++A) n) := by rw [ih]
      _ = _ := by simp only [rep,List.append_assoc]

structure Kit (p : PartialMachine) : Prop where
  ent6 : ER p (W "111010110111101111111010111110101100") (W "") (W "1110101111011") (W "01111000000110001101111011")
  ent8 : ER p (W "1110101101111111010110011101011111010111110101100") (W "") (W "1110101111011") (W "011110000111100001100011110111101111011")
  x : M p (W "111010111101111101011111010111110101100") (W "01") (W "1110101111011") (W "0111100001111000011000111101")
  k : M p (W "1110101111011111010") (W "01") (W "1") (W "00011000011000111101")
  d : M p (W "1110") (W "000") (W "1") (W "000011")
  edge : EL p (W "111") (W "000") (W "11") (W "001011")
  e : M p (W "") (W "00101") (W "110") (W "00")
  a : M p (W "110") (W "0011100001") (W "1") (W "000000111101")
  b : M p (W "") (W "0010001111011000111101111000") (W "1110101111001110101100111010") (W "")
  y : M p (W "111010111100") (W "01111000011000111101111000") (W "11101011110011101011001110101111101011") (W "")
  exit6 : ER p (W "111010111100") (W "000110001101111011") (W "111010110111111101011001110101111101011") (W "")
  exit8 : ER p (W "111010111100") (W "0111100001100011110111101111011") (W "1110101101111011111110101111101011001110101111101011") (W "")


theorem bounce {p : PartialMachine} (kit : Kit p) (m : Nat) (R : List Bool) :
    Rch p (C (W "1" ++ rep (W "110") m ++ W "11") (W "000" ++ R))
          (C (rep (W "110") (m+1) ++ W "11") (W "001" ++ R)) := by
  have hD := sweepL' (lp:=W "1") (rp:=W "000") (I:=W "110") (O:=W "011") kit.d m (W "11") R
  have h1 : Rch p (C (W "1" ++ rep (W "110") m ++ W "11") (W "000" ++ R))
      (C (W "111") (W "000" ++ rep (W "011") m ++ R)) := hD
  have h2 := kit.edge.go (rep (W "011") m ++ R)
  have hr : W "1" ++ rep (W "011") m = rep (W "101") m ++ W "1" :=
    (rep_rotate (W "1") (W "01") m).symm
  have hrot : W "001011" ++ rep (W "011") m ++ R =
      W "00" ++ rep (W "101") (m+1) ++ W "1" ++ R := by
    calc
      _ = W "00" ++ W "101" ++ ((W "1" ++ rep (W "011") m) ++ R) := rfl
      _ = _ := by rw [hr]; simp only [rep,List.append_assoc]
  simp only [List.append_assoc] at hrot h2
  rw [hrot] at h2
  have hE := sweepR' (lp:=W "") (rp:=W "00") (I:=W "101") (O:=W "110") kit.e (m+1) (W "11") (W "1" ++ R)
  simp only [show W "" = [] from rfl,List.nil_append,List.append_assoc] at hE
  have h001 : W "00" ++ (W "1" ++ R) = W "001" ++ R := by rfl
  rw [h001] at hE
  have h3 : Rch p (C (W "11") (W "00" ++ rep (W "101") (m+1) ++ W "1" ++ R))
      (C (rep (W "110") (m+1) ++ W "11") (W "001" ++ R)) := by simpa only [List.append_assoc] using hE
  exact rch_trans h1 (rch_trans h2 (by simpa only [List.append_assoc] using h3))


theorem middle {p : PartialMachine} (kit : Kit p) (m : Nat) (T : List Bool) :
    Rch p (C (W "1110101111011111010" ++ rep (W "110") m ++ W "11")
             (W "01111000" ++ T))
          (C (W "1110101111001110101100111010" ++ rep (W "110") (m+1) ++ W "11") T) := by
  let R1 := W "11000011000111101111000" ++ T
  let R2 := W "0001111011000111101111000" ++ T
  have hK := kit.k.go (rep (W "110") m ++ W "11") (W "111000" ++ T)
  have h1 : Rch p (C (W "1110101111011111010" ++ rep (W "110") m ++ W "11") (W "01111000" ++ T))
      (C (W "1" ++ rep (W "110") m ++ W "11") (W "000" ++ R1)) := by
    simpa only [R1,← List.append_assoc,
      show W "01" ++ W "111000" = W "01111000" from rfl,
      show W "00011000011000111101" ++ W "111000" = W "00011000011000111101111000" from rfl,
      show W "000" ++ W "11000011000111101111000" = W "00011000011000111101111000" from rfl] using hK
  have h2 := bounce kit m R1
  have hA := kit.a.go (rep (W "110") m ++ W "11") (W "1000111101111000" ++ T)
  have h3 : Rch p (C (rep (W "110") (m+1) ++ W "11") (W "001" ++ R1))
      (C (W "1" ++ rep (W "110") m ++ W "11") (W "000" ++ R2)) := by
    simpa only [R1,R2,rep,← List.append_assoc,
      show W "001" ++ W "11000011000111101111000" = W "00111000011000111101111000" from rfl,
      show W "0011100001" ++ W "1000111101111000" = W "00111000011000111101111000" from rfl,
      show W "000000111101" ++ W "1000111101111000" = W "0000001111011000111101111000" from rfl,
      show W "000" ++ W "0001111011000111101111000" = W "0000001111011000111101111000" from rfl] using hA
  have h4 := bounce kit m R2
  have hB := kit.b.go (rep (W "110") (m+1) ++ W "11") T
  have h5 : Rch p (C (rep (W "110") (m+1) ++ W "11") (W "001" ++ R2))
      (C (W "1110101111001110101100111010" ++ rep (W "110") (m+1) ++ W "11") T) := by
    simpa only [R2,← List.append_assoc,
      show W "001" ++ W "0001111011000111101111000" = W "0010001111011000111101111000" from rfl,
      show W "" = [] from rfl,List.nil_append] using hB
  exact rch_trans h1 (rch_trans h2 (rch_trans h3 (rch_trans h4 h5)))


theorem body {p : PartialMachine} (kit : Kit p) (n m : Nat) (T : List Bool) :
    Rch p (C (W "1110101111011" ++ rep (W "11101011111010111110101100") n ++ W "111010" ++ rep (W "110") m ++ W "11")
             (W "01111000" ++ T))
          (C (W "111010111100" ++ rep (W "11101011001110101111101011") n ++ W "1110101100111010" ++ rep (W "110") (m+1) ++ W "11") T) := by
  let L := rep (W "110") m ++ W "11"
  let L' := rep (W "110") (m+1) ++ W "11"
  let T' := rep (W "01111000011000111101111000") n ++ T
  have hr0 : rep (W "11100001111000011000111101") n ++ W "111000" =
      W "111000" ++ rep (W "01111000011000111101111000") n := rep_rotate (W "111000") (W "01111000011000111101") n
  have hr : rep (W "11100001111000011000111101") n ++ (W "111000" ++ T) = W "111000" ++ T' := by
    simpa only [T',List.append_assoc] using congrArg (fun x => x++T) hr0
  have hX := sweepL' (lp:=W "1110101111011") (rp:=W "01") (I:=W "11101011111010111110101100") (O:=W "11100001111000011000111101") kit.x n (W "111010" ++ L) (W "111000" ++ T)
  simp only [List.append_assoc] at hX
  rw [hr] at hX
  have h1 : Rch p (C (W "1110101111011" ++ rep (W "11101011111010111110101100") n ++ W "111010" ++ L) (W "01111000" ++ T))
      (C (W "1110101111011111010" ++ L) (W "01111000" ++ T')) := by
    simpa only [← List.append_assoc,
      show W "01" ++ W "111000" = W "01111000" from rfl,
      show W "1110101111011" ++ W "111010" = W "1110101111011111010" from rfl] using hX
  have h2 := middle kit m T'
  have hY := sweepR' (lp:=W "111010111100") (rp:=W "") (I:=W "01111000011000111101111000") (O:=W "11101011001110101111101011") kit.y n (W "1110101100111010" ++ L') T
  have h3 : Rch p (C (W "1110101111001110101100111010" ++ L') T')
      (C (W "111010111100" ++ rep (W "11101011001110101111101011") n ++ W "1110101100111010" ++ L') T) := by
    simpa only [T',← List.append_assoc,show W "" = [] from rfl,List.nil_append,
      show W "111010111100" ++ W "1110101100111010" = W "1110101111001110101100111010" from rfl] using hY
  have h := rch_trans h1 (rch_trans h2 h3)
  simpa only [L,L',List.append_assoc] using h


def family6 (n : Nat) : Z0 :=
  C (W "111010110111101111111010111110101100" ++ rep (W "11101011111010111110101100") n ++ W "111010" ++ rep (W "110") (2*n+2) ++ W "11") []
def family8 (n : Nat) : Z0 :=
  C (W "1110101101111111010110011101011111010111110101100" ++ rep (W "11101011111010111110101100") n ++ W "111010" ++ rep (W "110") (2*n+3) ++ W "11") []

theorem rotY (n : Nat) (L : List Bool) :
    rep (W "11101011001110101111101011") n ++ (W "1110101100111010" ++ L) =
      W "1110101100" ++ (rep (W "11101011111010111110101100") n ++ (W "111010" ++ L)) := by
  have hr : rep (W "11101011001110101111101011") n ++ W "1110101100" =
      W "1110101100" ++ rep (W "11101011111010111110101100") n :=
    rep_rotate (W "1110101100") (W "1110101111101011") n
  have h := congrArg (fun x => x++(W "111010"++L)) hr
  simpa only [List.append_assoc,show W "1110101100" ++ (W "111010" ++ L) = W "1110101100111010" ++ L from rfl] using h

theorem phase6 {p : PartialMachine} (kit : Kit p) (n : Nat) : Pos p (family6 n) (family8 n) := by
  let m := 2*n+2
  let L := rep (W "11101011111010111110101100") n ++ W "111010" ++ rep (W "110") m ++ W "11"
  let L' := rep (W "110") (m+1) ++ W "11"
  have h0 := kit.ent6.go L
  have h1 : Pos p (family6 n) (C (W "1110101111011" ++ rep (W "11101011111010111110101100") n ++ W "111010" ++ rep (W "110") m ++ W "11") (W "01111000" ++ W "000110001101111011")) := by
    simpa only [family6,L,m,List.append_assoc,
      show W "01111000000110001101111011" = W "01111000" ++ W "000110001101111011" from rfl,
      show W "" = [] from rfl] using h0
  have h2 := body kit n m (W "000110001101111011")
  have hE := (kit.exit6.go (rep (W "11101011001110101111101011") n ++ W "1110101100111010" ++ L')).rch
  simp only [List.append_assoc] at hE

  have hout : W "111010110111111101011001110101111101011" ++ (rep (W "11101011001110101111101011") n ++ (W "1110101100111010" ++ L')) =
      W "1110101101111111010110011101011111010111110101100" ++ rep (W "11101011111010111110101100") n ++ W "111010" ++ L' := by
    rw [rotY]
    simp only [← List.append_assoc,show W "111010110111111101011001110101111101011" ++ W "1110101100" = W "1110101101111111010110011101011111010111110101100" from rfl]
  rw [hout] at hE
  have hm : m+1 = 2*n+3 := by dsimp [m] <;> omega
  have h3 : Rch p (C (W "111010111100" ++ rep (W "11101011001110101111101011") n ++ W "1110101100111010" ++ rep (W "110") (m+1) ++ W "11") (W "000110001101111011")) (family8 n) := by
    simpa only [family8,L',hm,List.append_assoc,show W "" = [] from rfl] using hE
  exact pos_trans h1 (rch_trans h2 h3)
theorem phase8 {p : PartialMachine} (kit : Kit p) (n : Nat) : Pos p (family8 n) (family6 (n+1)) := by
  let m := 2*n+3
  let L := rep (W "11101011111010111110101100") n ++ W "111010" ++ rep (W "110") m ++ W "11"
  let L' := rep (W "110") (m+1) ++ W "11"
  have h0 := kit.ent8.go L
  have h1 : Pos p (family8 n) (C (W "1110101111011" ++ rep (W "11101011111010111110101100") n ++ W "111010" ++ rep (W "110") m ++ W "11") (W "01111000" ++ W "0111100001100011110111101111011")) := by
    simpa only [family8,L,m,List.append_assoc,
      show W "011110000111100001100011110111101111011" = W "01111000" ++ W "0111100001100011110111101111011" from rfl,
      show W "" = [] from rfl] using h0
  have h2 := body kit n m (W "0111100001100011110111101111011")
  have hE := (kit.exit8.go (rep (W "11101011001110101111101011") n ++ W "1110101100111010" ++ L')).rch
  simp only [List.append_assoc] at hE

  have hout : W "1110101101111011111110101111101011001110101111101011" ++ (rep (W "11101011001110101111101011") n ++ (W "1110101100111010" ++ L')) =
      W "111010110111101111111010111110101100" ++ rep (W "11101011111010111110101100") (n+1) ++ W "111010" ++ L' := by
    have hw : W "1110101101111011111110101111101011001110101111101011" ++ W "1110101100" = W "111010110111101111111010111110101100" ++ W "11101011111010111110101100" := by decide +kernel
    calc
      _ = (W "1110101101111011111110101111101011001110101111101011" ++ W "1110101100") ++ rep (W "11101011111010111110101100") n ++ W "111010" ++ L' := by
        rw [rotY]; simp only [List.append_assoc]
      _ = (W "111010110111101111111010111110101100" ++ W "11101011111010111110101100") ++ rep (W "11101011111010111110101100") n ++ W "111010" ++ L' := by rw [hw]
      _ = _ := by
        rw [show rep (W "11101011111010111110101100") (n+1) = W "11101011111010111110101100" ++ rep (W "11101011111010111110101100") n from rfl]
        simp only [List.append_assoc]
  rw [hout] at hE
  have hm : m+1 = 2*(n+1)+2 := by dsimp [m] <;> omega
  have h3 : Rch p (C (W "111010111100" ++ rep (W "11101011001110101111101011") n ++ W "1110101100111010" ++ rep (W "110") (m+1) ++ W "11") (W "0111100001100011110111101111011")) (family6 (n+1)) := by
    simpa only [family6,L',hm,List.append_assoc,show W "" = [] from rfl] using hE
  exact pos_trans h1 (rch_trans h2 h3)
theorem growth {p : PartialMachine} (kit : Kit p) (n : Nat) : Pos p (family6 n) (family6 (n+1)) :=
  pos_trans (phase6 kit n) (phase8 kit n).rch

end BB6Coverage.Agent1Raw134LdRD
