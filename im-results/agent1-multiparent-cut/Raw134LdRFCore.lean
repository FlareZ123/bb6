import Raw134LdRDCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent1Raw134LdRF
open BB6Coverage.Agent31Pump
open BB6Coverage.Agent1Raw134LdRD (W C Rch Pos M ER EL rch_trans pos_trans sweepL' sweepR' rep_rotate)
open BB6Coverage.Agent1Raw134LdLate (table)

def O (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n
def S (n : Nat) := rep (W "0111") n
def H (a b : Nat) (R : List Bool) := C (W "111010" ++ O (a+3) ++ S (b+1)) R
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩

theorem rep_add' (X : List Bool) (n m : Nat) : rep X (n+m) = rep X n ++ rep X m := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem Oadd (n m : Nat) : O (n+m) = O n ++ O m := rep_add' _ _ _
theorem Zadd (n m : Nat) : Z (n+m) = Z n ++ Z m := rep_add' _ _ _
theorem Sadd (n m : Nat) : S (n+m) = S n ++ S m := rep_add' _ _ _

structure Kit (p : PartialMachine) : Prop where
  pre4 : ∀ L R, Rch p (C (W "111010"++L) (W "0000"++R)) (B (W "111"++L) (O 8++R))
  pre3 : ∀ L R, Rch p (C (W "111010"++L) (W "00011"++R)) (B (W "111"++L) (O 9++R))
  pre1 : ∀ L R, Rch p (C (W "111010"++L) (W "11"++R)) (B (W "111"++L) (O 6++R))
  pre0 : ∀ L, Pos p (C (W "111010"++L) []) (B (W "111"++L) (O 8))
  bstep : ∀ L R, run0 p 1 (B ([true,true]++L) R) = some (B (true::L) (false::R))
  bexit : ∀ L R, run0 p 2 (B (W "10"++L) R) = some (C (true::L) R)
  sweep4 : M p (W "1111"++W "0111") (W "00000") (W "1111") (W "00000"++W "1110")
  edge4 : EL p (W "1111") (W "00000") (W "1") (W "000001110")
  edge1 : EL p (W "1") (W "0000") (W "1") (W "00111")
  push1 : M p (W "") (W "0011") (W "1") (W "001")
  pushS : M p (W "") (W "001"++W "0111") (W "1110") (W "001")
  pushC : M p (W "") (W "00101") (W "110") (W "00")
  exit : M p (W "") (W "001000") (W "111010") (W "")
  exit0 : ER p (W "") (W "001") (W "111010") (W "")

theorem bsweep {p : PartialMachine} (kit : Kit p) (n : Nat) (L R : List Bool) :
    Rch p (B (true::(O n ++ false::L)) R) (C (true::L) (Z n ++ R)) := by
  have hs := sweepL p 1 [true] [] [true] [false] 1 (by
    intro L R
    exact kit.bstep L R) n (false::L) R
  simp only [B,O,Z,List.cons_append,List.nil_append,Nat.one_mul] at hs
  have he := kit.bexit L (Z n++R)
  exact ⟨n+2,join0 hs he⟩

theorem pre_to_mid {p : PartialMachine} (kit : Kit p) (a b : Nat) (R : List Bool) :
    Rch p (B (W "111" ++ O (a+3) ++ S (b+1)) R)
      (C (W "1111" ++ S b) (Z (a+5) ++ R)) := by
  have h := bsweep kit (a+5) (W "111" ++ S b) R
  have e1 : W "111" ++ O (a+3) ++ S (b+1) =
      true::(O (a+5) ++ false::(W "111" ++ S b)) := by
    rw [show a+3=3+a by omega,show a+5=5+a by omega,Oadd,Oadd]
    simp only [S,rep,List.append_assoc]
    rfl
  rw [← e1] at h
  exact h

theorem body {p : PartialMachine} (kit : Kit p) (a b : Nat) (R : List Bool) :
    Rch p (B (W "111" ++ O (a+3) ++ S (b+1)) R)
      (C (W "111" ++ S (b+1)) (W "001" ++ Z (a+1) ++ R)) := by
  have h0 := pre_to_mid kit a b R
  have h1 := sweepL' (lp:=W "1111") (rp:=W "00000") (I:=W "0111") (O:=W "1110") kit.sweep4 b [] (Z a++R)
  have h1' : Rch p (C (W "1111"++S b) (Z (a+5)++R))
      (C (W "1111") (W "00000"++rep (W "1110") b++Z a++R)) := by
    rw [show a+5=5+a by omega,Zadd]
    simpa only [S,List.append_nil,List.append_assoc,show Z 5=W "00000" from rfl] using h1
  have h2 := kit.edge4.go (rep (W "1110") b++Z a++R)
  have h2' : Rch p (C (W "1111") (W "00000"++rep (W "1110") b++Z a++R))
      (C (W "1") (W "000001110"++rep (W "1110") b++Z a++R)) := by
    simpa only [List.append_assoc] using h2
  have h3 := kit.edge1.go (W "01110"++rep (W "1110") b++Z a++R)
  have eq3 : W "00111" ++ (W "01110" ++ rep (W "1110") b ++ Z a ++ R) =
      W "00111" ++ S (b+1) ++ Z (a+1) ++ R := by
    have hr := rep_rotate (W "0") (W "111") (b+1)
    have e : W "01110" ++ rep (W "1110") b = S (b+1) ++ W "0" := by
      calc
        _ = W "0" ++ rep (W "1110") (b+1) := rfl
        _ = S (b+1) ++ W "0" := hr.symm
    rw [e,show a+1=1+a by omega,Zadd]
    simp only [List.append_assoc]
    rfl
  rw [eq3] at h3
  have h3' : Rch p (C (W "1") (W "000001110"++rep (W "1110") b++Z a++R))
      (C (W "1") (W "00111"++S (b+1)++Z (a+1)++R)) := by
    simpa only [← List.append_assoc,show W "0000"++W "01110"=W "000001110" from rfl] using h3
  have h4 := kit.push1.go (W "1") (W "1"++S (b+1)++Z (a+1)++R)
  have h4' : Rch p (C (W "1") (W "00111"++S (b+1)++Z (a+1)++R))
      (C (W "11") (W "0011"++S (b+1)++Z (a+1)++R)) := by
    simpa only [← List.append_assoc,show W ""++W "1"=W "1" from rfl,show W "1"++W "1"=W "11" from rfl,
      show W "0011"++W "1"=W "00111" from rfl,show W "001"++W "1"=W "0011" from rfl] using h4
  have h5 := kit.push1.go (W "11") (S (b+1)++Z (a+1)++R)
  have h5' : Rch p (C (W "11") (W "0011"++S (b+1)++Z (a+1)++R))
      (C (W "111") (W "001"++S (b+1)++Z (a+1)++R)) := by
    simpa only [List.append_assoc,show W ""++W "11"=W "11" from rfl,show W "1"++W "11"=W "111" from rfl] using h5
  have h6 := sweepR' (lp:=W "") (rp:=W "001") (I:=W "0111") (O:=W "1110") kit.pushS (b+1) (W "111") (Z (a+1)++R)
  have e6 : rep (W "1110") (b+1) ++ W "111" = W "111" ++ S (b+1) :=
    rep_rotate (W "111") (W "0") (b+1)
  have h6' : Rch p (C (W "111") (W "001"++S (b+1)++Z (a+1)++R))
      (C (W "111"++S (b+1)) (W "001"++Z (a+1)++R)) := by
    simpa only [show W ""=[] from rfl,List.nil_append,← List.append_assoc,e6,S] using h6
  exact rch_trans h0 (rch_trans h1' (rch_trans h2' (rch_trans h3' (rch_trans h4' (rch_trans h5' h6')))))


def Front (p : PartialMachine) (a b : Nat) (R : List Bool) (h : Nat) (T : List Bool) : Prop :=
  Rch p (H a b R) (C (W "111"++S (b+1)) (W "001"++Z (a+1)++O h++T))

theorem front4 {p : PartialMachine} (kit : Kit p) (a b : Nat) (T : List Bool) :
    Front p a b (Z 4++T) 8 T := by
  unfold Front
  refine rch_trans (b:=B (W "111"++(O (a+3)++S (b+1))) (O 8++T)) ?_ ?_
  · simpa only [H,List.append_assoc,show Z 4=W "0000" from rfl] using kit.pre4 (O (a+3)++S (b+1)) T
  · simpa only [List.append_assoc] using body kit a b (O 8++T)

theorem front3 {p : PartialMachine} (kit : Kit p) (a b : Nat) (T : List Bool) :
    Front p a b (W "00011"++T) 9 T := by
  unfold Front
  refine rch_trans (b:=B (W "111"++(O (a+3)++S (b+1))) (O 9++T)) ?_ ?_
  · simpa only [H,List.append_assoc] using kit.pre3 (O (a+3)++S (b+1)) T
  · simpa only [List.append_assoc] using body kit a b (O 9++T)

theorem front1 {p : PartialMachine} (kit : Kit p) (a b : Nat) (T : List Bool) :
    Front p a b (W "11"++T) 6 T := by
  unfold Front
  refine rch_trans (b:=B (W "111"++(O (a+3)++S (b+1))) (O 6++T)) ?_ ?_
  · simpa only [H,List.append_assoc] using kit.pre1 (O (a+3)++S (b+1)) T
  · simpa only [List.append_assoc] using body kit a b (O 6++T)

theorem A {p : PartialMachine} (kit : Kit p) (a b h : Nat) (R T : List Bool)
    (fr : Front p (a+2) b R h T) :
    Rch p (H (a+2) b R) (H 0 b (Z a++O h++T)) := by
  have he := kit.exit.go (W "111"++S (b+1)) (Z a++O h++T)
  have e : Z (a+2+1) = Z 3 ++ Z a := by
    rw [show a+2+1=3+a by omega,Zadd]
  have he' : Rch p (C (W "111"++S (b+1)) (W "001"++Z (a+2+1)++O h++T))
      (H 0 b (Z a++O h++T)) := by
    rw [e]
    simpa only [H,List.append_assoc,show W ""=[] from rfl,List.nil_append,
      show W "001000"=W "001"++Z 3 from rfl,show W "111"=O (0+3) from rfl] using he
  exact rch_trans fr he'

theorem A4 {p : PartialMachine} (kit : Kit p) (a b : Nat) (T : List Bool) :
    Rch p (H (a+2) b (Z 4++T)) (H 0 b (Z a++O 8++T)) :=
  A kit a b 8 _ _ (front4 kit _ _ _)

theorem A3 {p : PartialMachine} (kit : Kit p) (a b : Nat) (T : List Bool) :
    Rch p (H (a+2) b (W "00011"++T)) (H 0 b (Z a++O 9++T)) :=
  A kit a b 9 _ _ (front3 kit _ _ _)

theorem A1 {p : PartialMachine} (kit : Kit p) (a b : Nat) (T : List Bool) :
    Rch p (H (a+2) b (W "11"++T)) (H 0 b (Z a++O 6++T)) :=
  A kit a b 6 _ _ (front1 kit _ _ _)

theorem A0 {p : PartialMachine} (kit : Kit p) (a b : Nat) :
    Pos p (H (a+2) b []) (H 0 b (Z a++O 8)) := by
  have h0 := kit.pre0 (O (a+2+3)++S (b+1))
  have h1 := body kit (a+2) b (O 8)
  have he := kit.exit.go (W "111"++S (b+1)) (Z a++O 8)
  have e : Z (a+2+1) = Z 3 ++ Z a := by
    rw [show a+2+1=3+a by omega,Zadd]
  have he' : Rch p (C (W "111"++S (b+1)) (W "001"++Z (a+2+1)++O 8))
      (H 0 b (Z a++O 8)) := by
    rw [e]
    simpa only [H,List.append_assoc,show W ""=[] from rfl,List.nil_append,
      show W "001000"=W "001"++Z 3 from rfl,show W "111"=O (0+3) from rfl] using he
  exact pos_trans h0 (rch_trans h1 he')

def End (p : PartialMachine) (R T : List Bool) : Prop :=
  ∀ L, Rch p (C L (W "001"++R)) (C (W "111010"++L) T)

theorem end3 {p : PartialMachine} (kit : Kit p) (T : List Bool) : End p (Z 3++T) T := by
  intro L
  simpa only [List.append_assoc,show W ""=[] from rfl,List.nil_append,
    show W "001000"=W "001"++Z 3 from rfl] using kit.exit.go L T

theorem end0 {p : PartialMachine} (kit : Kit p) : End p [] [] := by
  intro L
  simpa only [List.append_nil,show W ""=[] from rfl,List.nil_append] using (kit.exit0.go L).rch

theorem Bclose {p : PartialMachine} (kit : Kit p) (k b : Nat) (R T U : List Bool)
    (fr : Front p 0 b R (k+5) T) (en : End p T U) :
    Rch p (H 0 b R) (H (k+2) (b+1) U) := by
  have h1 := kit.pushC.go (W "111"++S (b+1)) (O (k+4)++T)
  have h1' : Rch p (C (W "111"++S (b+1)) (W "001"++Z (0+1)++O (k+5)++T))
      (C (W "110111"++S (b+1)) (W "001"++O (k+3)++T)) := by
    rw [show k+5=1+(k+4) by omega,Oadd]
    rw [show k+4=1+(k+3) by omega,Oadd] at h1 ⊢
    simpa only [← List.append_assoc,show W ""=[] from rfl,List.nil_append,
      show W "110"++W "111"=W "110111" from rfl,
      show W "001"++Z (0+1)++O 1=W "00101" from rfl,
      show W "00"++O 1=W "001" from rfl] using h1
  have h2 := sweepR' (lp:=W "") (rp:=W "001") (I:=W "1") (O:=W "1") kit.push1 (k+3) (W "110111"++S (b+1)) T
  have e2 : O (k+3) ++ W "110111" ++ S (b+1) = O (k+5) ++ S (b+2) := by
    have h := Oadd (k+3) 2
    rw [show k+3+2=k+5 by omega] at h
    rw [h,show S (b+2)=W "0111"++S (b+1) from rfl]
    simp only [List.append_assoc,← List.append_assoc (O 2) (W "0111"),show O 2++W "0111"=W "110111" from rfl]
  have h2' : Rch p (C (W "110111"++S (b+1)) (W "001"++O (k+3)++T))
      (C (O (k+5)++S (b+2)) (W "001"++T)) := by
    simpa only [show W ""=[] from rfl,List.nil_append,show W "1"=[true] from rfl,show ∀ n, rep [true] n=O n from fun _=>rfl,← List.append_assoc,e2] using h2
  have h3 := en (O (k+5)++S (b+2))
  exact rch_trans fr (rch_trans h1' (rch_trans h2' h3))

theorem B4 {p : PartialMachine} (kit : Kit p) (b : Nat) (T U : List Bool) (en : End p T U) :
    Rch p (H 0 b (Z 4++T)) (H 5 (b+1) U) :=
  Bclose kit 3 b _ T U (front4 kit 0 b T) en

theorem B3 {p : PartialMachine} (kit : Kit p) (r b : Nat) (T U : List Bool) (en : End p T U) :
    Rch p (H 0 b (Z 3++O (r+2)++T)) (H (r+6) (b+1) U) := by
  have h := front3 kit 0 b (O r++T)
  have h' : Front p 0 b (Z 3++O (r+2)++T) (r+4+5) T := by
    unfold Front at h ⊢
    rw [show r+2=2+r by omega,Oadd,show r+4+5=9+r by omega,Oadd]
    simpa only [← List.append_assoc,show Z 3++O 2=W "00011" from rfl] using h
  exact Bclose kit (r+4) b _ T U h' en


def FResult (p : PartialMachine) (n : Nat) : Prop :=
  ∀ r b R T, End p R T →
    ∃ b', Rch p (H 0 b (Z (7*n+3)++O (r+2)++R)) (H (7*n+r+6) b' T)

/-- A finite recursive carry using already established F results at smaller ranks. -/
theorem G {p : PartialMachine} (kit : Kit p) (n : Nat)
    (ih : ∀ i, i ≤ n → FResult p i) (k j r b : Nat) (R T : List Bool)
    (hj : j+k ≤ n) (en : End p R T) :
    ∃ b', Rch p (H (7*j+5) b (Z (7*k+3)++O (r+2)++R))
      (H (7*(j+k)+r+13) b' T) := by
  induction k generalizing j b with
  | zero =>
    have h := A3 kit (7*j+3) b (O r++R)
    have h' : Rch p (H (7*j+5) b (Z (7*0+3)++O (r+2)++R))
        (H 0 b (Z (7*j+3)++O ((r+7)+2)++R)) := by
      rw [show (r+7)+2=9+r by omega,Oadd 9 r,show r+2=2+r by omega,Oadd 2 r]
      simpa only [← List.append_assoc,show Z (7*0+3)++O 2=W "00011" from rfl] using h
    obtain ⟨b',hr⟩ := ih j (by omega) (r+7) b R T en
    refine ⟨b',?_⟩
    rw [show 7*(j+0)+r+13=7*j+(r+7)+6 by omega]
    exact rch_trans h' hr
  | succ k rec =>
    let U := Z (7*k+3)++O (r+2)++R
    have h := A4 kit (7*j+3) b (Z 3++U)
    have h' : Rch p (H (7*j+5) b (Z (7*(k+1)+3)++O (r+2)++R))
        (H 0 b (Z (7*j+3)++O 8++(Z 3++U))) := by
      rw [show 7*(k+1)+3=4+(3+(7*k+3)) by omega]
      have e : Z (4+(3+(7*k+3)))=Z 4++Z 3++Z (7*k+3) := by
        rw [Zadd 4 (3+(7*k+3)), Zadd 3 (7*k+3),List.append_assoc]
      rw [e]
      simpa only [U,List.append_assoc] using h
    obtain ⟨b1,h1⟩ := ih j (by omega) 6 b (Z 3++U) U (end3 kit U)
    have h1' : Rch p (H 0 b (Z (7*j+3)++O 8++(Z 3++U))) (H (7*(j+1)+5) b1 U) := by
      rw [show 7*(j+1)+5=7*j+6+6 by omega]
      exact h1
    obtain ⟨b2,h2⟩ := rec (j+1) b1 (by omega)
    refine ⟨b2,?_⟩
    rw [show 7*(j+(k+1))+r+13=7*((j+1)+k)+r+13 by omega]
    exact rch_trans h' (rch_trans h1' h2)

theorem F_all {p : PartialMachine} (kit : Kit p) (n : Nat) :
    ∀ i, i ≤ n → FResult p i := by
  induction n with
  | zero =>
    intro i hi
    have e : i=0 := by omega
    subst i
    intro r b R T en
    exact ⟨b+1,by simpa only [Nat.mul_zero,Nat.zero_add] using B3 kit r b R T en⟩
  | succ n ih =>
    intro i hi
    by_cases h : i ≤ n
    · exact ih i h
    · have e : i=n+1 := by omega
      subst i
      intro r b R T en
      let U := Z (7*n+3)++O (r+2)++R
      have h0 := B4 kit b (Z 3++U) U (end3 kit U)
      have h0' : Rch p (H 0 b (Z (7*(n+1)+3)++O (r+2)++R)) (H 5 (b+1) U) := by
        rw [show 7*(n+1)+3=4+(3+(7*n+3)) by omega]
        have e : Z (4+(3+(7*n+3)))=Z 4++Z 3++Z (7*n+3) := by
          rw [Zadd 4 (3+(7*n+3)), Zadd 3 (7*n+3),List.append_assoc]
        rw [e]
        simpa only [U,List.append_assoc] using h0
      obtain ⟨b',h1⟩ := G kit n ih n 0 r (b+1) R T (by omega) en
      refine ⟨b',?_⟩
      rw [show 7*(n+1)+r+6=7*(0+n)+r+13 by omega]
      exact rch_trans h0' h1

theorem F {p : PartialMachine} (kit : Kit p) (n : Nat) : FResult p n :=
  F_all kit n n (by omega)

theorem E {p : PartialMachine} (kit : Kit p) (k j r b : Nat) :
    ∃ b', Rch p (H (7*j+5) b (Z (7*k)++O (r+2)))
      (H (7*(j+k)+r+10) b' []) := by
  induction k generalizing j b with
  | zero =>
    have h := A1 kit (7*j+3) b (O r)
    have h' : Rch p (H (7*j+5) b (Z (7*0)++O (r+2)))
        (H 0 b (Z (7*j+3)++O ((r+4)+2)++[])) := by
      rw [show r+2=2+r by omega,Oadd 2 r,show (r+4)+2=6+r by omega,Oadd 6 r]
      simpa only [show Z (7*0)=[] from rfl,List.nil_append,List.append_nil,
        List.append_assoc,show W "11"=O 2 from rfl] using h
    obtain ⟨b',h1⟩ := F kit j (r+4) b [] [] (end0 kit)
    refine ⟨b',?_⟩
    rw [show 7*(j+0)+r+10=7*j+(r+4)+6 by omega]
    exact rch_trans h' h1
  | succ k rec =>
    let U := Z (7*k)++O (r+2)
    have h := A4 kit (7*j+3) b (Z 3++U)
    have h' : Rch p (H (7*j+5) b (Z (7*(k+1))++O (r+2)))
        (H 0 b (Z (7*j+3)++O 8++(Z 3++U))) := by
      rw [show 7*(k+1)=4+(3+7*k) by omega]
      have e : Z (4+(3+7*k))=Z 4++Z 3++Z (7*k) := by
        rw [Zadd 4 (3+7*k), Zadd 3 (7*k),List.append_assoc]
      rw [e]
      simpa only [U,List.append_assoc] using h
    obtain ⟨b1,h1⟩ := F kit j 6 b (Z 3++U) U (end3 kit U)
    have h1' : Rch p (H 0 b (Z (7*j+3)++O 8++(Z 3++U))) (H (7*(j+1)+5) b1 U) := by
      rw [show 7*(j+1)+5=7*j+6+6 by omega]
      exact h1
    obtain ⟨b2,h2⟩ := rec (j+1) b1
    refine ⟨b2,?_⟩
    rw [show 7*(j+(k+1))+r+10=7*((j+1)+k)+r+10 by omega]
    exact rch_trans h' (rch_trans h1' h2)

theorem epoch {p : PartialMachine} (kit : Kit p) (n b : Nat) :
    ∃ b', Pos p (H (7*(n+1)+2) b []) (H (7*(n+2)+2) b' []) := by
  have h0 := A0 kit (7*(n+1)) b
  let U := Z (7*n)++O 8
  have h1 := B4 kit b (Z 3++U) U (end3 kit U)
  have h1' : Rch p (H 0 b (Z (7*(n+1))++O 8)) (H 5 (b+1) U) := by
    rw [show 7*(n+1)=4+(3+7*n) by omega]
    have e : Z (4+(3+7*n))=Z 4++Z 3++Z (7*n) := by
      rw [Zadd 4 (3+7*n), Zadd 3 (7*n),List.append_assoc]
    rw [e]
    simpa only [U,List.append_assoc] using h1
  obtain ⟨b',h2⟩ := E kit n 0 6 (b+1)
  refine ⟨b',?_⟩
  rw [show 7*(n+2)+2=7*(0+n)+6+10 by omega]
  exact pos_trans h0 (rch_trans h1' h2)


noncomputable def counter {p : PartialMachine} (kit : Kit p) : Nat → Nat
  | 0 => 0
  | n+1 => Classical.choose (epoch kit n (counter kit n))
noncomputable def family {p : PartialMachine} (kit : Kit p) (n : Nat) : Z0 :=
  H (7*(n+1)+2) (counter kit n) []
theorem growth {p : PartialMachine} (kit : Kit p) (n : Nat) :
    Pos p (family kit n) (family kit (n+1)) :=
  Classical.choose_spec (epoch kit n (counter kit n))

end BB6Coverage.Agent1Raw134LdRF
