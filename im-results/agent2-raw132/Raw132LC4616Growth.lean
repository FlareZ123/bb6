import FARCheck
import SweepPumping
import Agent46CanonicalCut
namespace BB6.Agent2Raw132LC4616
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def table := FAR.fromCodes [7,24,11,18,13,2,17,23,10,4,8,17]
def X : List Bool := [true,false]
def Y : List Bool := [true,true,true,false]
def P : List Bool → Nat → List Bool
| _, 0 => []
| w, n+1 => w ++ P w n
theorem P_add (w : List Bool) (a b : Nat) : P w (a+b) = P w a ++ P w b := by
  induction a with
  | zero => simp [P]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp [P,ih,List.append_assoc]
theorem P_snoc (w : List Bool) (n : Nat) : P w n ++ w = P w (n+1) := by
  rw [P_add]; simp [P]
abbrev A (l r : List Bool) : Z0 := ⟨0,l,r⟩
abbrev D (l r : List Bool) : Z0 := ⟨3,l,r⟩
def Live (a b : Z0) : Prop := ∃ t, run0 table t a = some b
theorem Live.trans {a b c : Z0} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨t,ht⟩ := h; obtain ⟨s,hs⟩ := g; exact ⟨t+s,join0 ht hs⟩
theorem init (R : List Bool) : run0 table 6 (A [false,true] (true::R)) = some (D X (X++true::R)) := by rfl
theorem dstep (L R : List Bool) : run0 table 4 (D (X++L) (X++R)) = some (D (X++X++L) R) := by rfl
theorem dturn (L R : List Bool) : run0 table 8 (D (X++L) (Y++true::R)) = some (A ([false,true,true,false]++L) (X++true::R)) := by rfl
theorem astep (L R : List Bool) : run0 table 10 (A ([false,true,true,false]++X++L) (true::R)) = some (A ([false,true,true,false]++L) (X++true::R)) := by rfl
theorem aend (R : List Bool) : run0 table 10 (A [false,true,true,false] (true::R)) = some (A [false,true] (X++true::R)) := by rfl
theorem dblank (L : List Bool) : run0 table 3 (D (X++L) []) = some (A (false::L) X) := by rfl
theorem compress (L R : List Bool) : run0 table 6 (A (false::(X++X++L)) (true::R)) = some (A (false::L) (Y++true::R)) := by rfl
theorem special (R : List Bool) : run0 table 18 (A [false,true,false] (Y++true::R)) = some (A [false,true,true,false,true,false] (X++true::R)) := by rfl
theorem zinit (R : List Bool) : run0 table 10 (A [] (Y++R)) = some (D [false,false,true,true,false,true] R) := by rfl
theorem zinit0 (R : List Bool) : run0 table 10 (A [false] (Y++R)) = some (D [false,false,true,true,false,true] R) := by rfl
theorem zdstep (L R : List Bool) : run0 table 4 (D ([false,false]++L) (X++R)) = some (D ([false,false]++X++L) R) := by rfl
theorem zdturn (L R : List Bool) : run0 table 16 (D ([false,false]++L) (Y++Y++true::R)) = some (A ([false,true,true,false]++X++X++L) (X++true::R)) := by rfl
theorem za1 (R : List Bool) : run0 table 10 (A [false,true,true,false,true,true,false,true] (true::R)) = some (A [false,true,true,true,false,true] (X++true::R)) := by rfl
theorem za2 (R : List Bool) : run0 table 8 (A [false,true,true,true,false,true] (true::R)) = some (A [] (Y++X++true::R)) := by rfl
theorem zdblank (L : List Bool) : run0 table 6 (D ([false,false]++X++L) []) = some (A ([false,false]++X++L) X) := by rfl
theorem za0 (L : List Bool) : run0 table 8 (A ([false,false]++X++L) X) = some (A ([false,true,true,false]++L) X) := by rfl
def W : List Bool := [false,true,true,false]
def V : List Bool := [true,true,false,true]

theorem dSweep (n : Nat) (L R : List Bool) :
    run0 table (4*n) (D (X++L) (P X n++R)) = some (D (X++P X n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (dstep L (P X n++R)) (ih (X++L))
    rw [show 4*(n+1)=4+4*n by omega]
    have e : P X n ++ X ++ L = X ++ P X n ++ L := by rw [P_snoc]; rfl
    simp only [List.append_assoc] at h
    rw [← List.append_assoc (P X n) X L,e] at h
    simpa only [P, List.append_assoc] using h

theorem zdSweep (n : Nat) (L R : List Bool) :
    run0 table (4*n) (D ([false,false]++L) (P X n++R)) = some (D ([false,false]++P X n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (zdstep L (P X n++R)) (ih (X++L))
    rw [show 4*(n+1)=4+4*n by omega]
    have e : P X n ++ X ++ L = X ++ P X n ++ L := by rw [P_snoc]; rfl
    simp only [List.append_assoc] at h
    rw [← List.append_assoc (P X n) X L,e] at h
    simpa only [P, List.append_assoc] using h

theorem aSweep (n : Nat) (L R : List Bool) :
    run0 table (10*n) (A (W++P X n++L) (true::R)) = some (A (W++L) (P X n++true::R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (astep (P X n++L) R) (ih (false::true::R))
    rw [show 10*(n+1)=10+10*n by omega]
    have e : P X n ++ X ++ true::R = X ++ P X n ++ true::R := by rw [P_snoc]; rfl
    change run0 table (10+10*n) (A (W++X++(P X n++L)) (true::R)) = some (A (W++L) (P X n++(X++true::R))) at h
    simpa only [P, ← List.append_assoc, e] using h

theorem cSweep (n : Nat) (L R : List Bool) :
    run0 table (6*n) (A (false::(P X (2*n)++L)) (true::R)) = some (A (false::L) (P Y n++true::R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (compress (P X (2*n)++L) R) (ih (true::true::false::true::R))
    rw [show 6*(n+1)=6+6*n by omega, show 2*(n+1)=2+2*n by omega, P_add]
    have e : P Y n ++ Y ++ true::R = Y ++ P Y n ++ true::R := by rw [P_snoc]; rfl
    change run0 table (6+6*n) (A (false::(X++X++(P X (2*n)++L))) (true::R)) = some (A (false::L) (P Y n++(Y++true::R))) at h
    simpa only [P, ← List.append_assoc, List.append_nil, e] using h

def H (m b : Nat) := A [false,true] (P X m ++ P Y b ++ X)
def allX (m : Nat) := A [false,true] (P X m)
def Z (j b : Nat) := A [] (Y ++ P X j ++ P Y b ++ X)

theorem hInit (j : Nat) (R : List Bool) :
    run0 table 6 (A [false,true] (P X j++Y++true::R)) = some (D X (P X (j+1)++Y++true::R)) := by
  cases j <;> rfl

theorem hConvert (j : Nat) (R : List Bool) :
    run0 table (14*j+38) (A [false,true] (P X j++Y++true::R)) =
      some (A [false,true] (P X (j+3)++true::R)) := by
  have h2 := dSweep (j+1) [] (Y++true::R)
  simp only [List.append_nil] at h2
  have h := join0 (by simpa only [List.append_assoc] using hInit j R) h2
  have h := join0 h (dturn (P X (j+1)) R)
  have h4 := aSweep (j+1) [] (false::true::R)
  simp only [List.append_nil] at h4
  have h := join0 h h4
  have e : P X (j+1)++true::false::true::R = true::(false::(P X (j+1)++true::R)) := by
    change P X (j+1)++(X++true::R)=X++(P X (j+1)++true::R)
    rw [← List.append_assoc,P_snoc]; rfl
  rw [e] at h
  have h := join0 h (aend (false::(P X (j+1)++true::R)))
  rw [show 6+4*(j+1)+8+10*(j+1)+10=14*j+38 by omega] at h
  simp only [P, List.append_assoc] at h ⊢
  exact h

theorem hOne (j b : Nat) : run0 table (14*j+38) (H j (b+1)) = some (H (j+3) b) := by
  cases b with
  | zero =>
    have h := hConvert j [false]
    simp only [H,P,List.nil_append,List.append_assoc] at h ⊢
    exact h
  | succ b =>
    have h := hConvert j (true::true::false::(P Y b++X))
    simp only [H,P,List.append_assoc] at h ⊢
    exact h

theorem hAll (j b : Nat) : Live (H j b) (allX (j+3*b+1)) := by
  induction b generalizing j with
  | zero =>
    refine ⟨0, ?_⟩
    change some (A [false,true] (P X j ++ [] ++ X)) = some (A [false,true] (P X (j+1)))
    rw [List.append_nil,P_snoc]
  | succ b ih =>
    have h := Live.trans (show Live (H j (b+1)) (H (j+3) b) from ⟨_, hOne j b⟩) (ih (j+3))
    rw [show j+3+3*b+1 = j+3*(b+1)+1 by omega] at h
    exact h

theorem xInit (j : Nat) : run0 table 6 (allX (j+1)) = some (D X (P X (j+2))) := by
  rfl

theorem xCompress (j : Nat) : run0 table (6+4*(j+2)+3) (allX (j+1)) = some (A (false::P X (j+2)) X) := by
  have h2 := dSweep (j+2) [] []
  simp only [List.append_nil] at h2
  exact join0 (join0 (xInit j) h2) (dblank (P X (j+2)))

theorem xOdd (k : Nat) : Live (allX (2*k+1)) (A [false] (P Y (k+1)++X)) := by
  have h := xCompress (2*k)
  rw [show 2*k+2=2*(k+1) by omega] at h
  have g := cSweep (k+1) [] [false]
  simp only [List.append_nil] at g
  exact ⟨_,join0 h g⟩

theorem xEven (k : Nat) : Live (allX (2*k+2)) (H 3 k) := by
  have h := xCompress (2*k+1)
  rw [show 2*k+1+2=2*(k+1)+1 by omega,← P_snoc] at h
  have g := cSweep (k+1) X [false]
  have h := join0 h g
  cases k with
  | zero =>
    have h := join0 h (special [false])
    have h := join0 h (astep [] [false,true,false])
    have h := join0 h (aend [false,true,false,true,false])
    exact ⟨_,h⟩
  | succ k =>
    have h := join0 h (special (true::true::false::(P Y k++X)))
    have h := join0 h (astep [] (false::true::true::true::false::(P Y k++X)))
    have h := join0 h (aend (false::true::false::true::true::true::false::(P Y k++X)))
    exact ⟨_,h⟩

theorem zTail (j : Nat) (R : List Bool) :
    run0 table (14*j+54) (D ([false,false]++V) (P X j++Y++Y++true::R)) =
      some (A [] (Y++P X (j+5)++true::R)) := by
  have h := zdSweep j V (Y++Y++true::R)
  simp only [← List.append_assoc] at h
  have h := join0 h (zdturn (P X j++V) R)
  have g := aSweep (j+2) V (false::true::R)
  have e : W++X++X++(P X j++V) = W++P X (j+2)++V := by simp only [P,List.append_assoc]
  change run0 table _ _ = some (A (W++X++X++(P X j++V)) (true::false::true::R)) at h
  rw [e] at h
  have h := join0 h g
  have e : P X (j+2)++true::false::true::R = true::(false::(P X (j+2)++true::R)) := by
    change P X (j+2)++(X++true::R)=X++(P X (j+2)++true::R)
    rw [← List.append_assoc,P_snoc]; rfl
  rw [e] at h
  have h := join0 h (za1 (false::(P X (j+2)++true::R)))
  have h := join0 h (za2 (false::true::false::(P X (j+2)++true::R)))
  rw [show 4*j+16+10*(j+2)+10+8=14*j+54 by omega] at h
  simp only [P,List.append_assoc] at h ⊢
  exact h

theorem zTwo (j : Nat) (R : List Bool) :
    run0 table (14*j+64) (A [] (Y++P X j++Y++Y++true::R)) =
      some (A [] (Y++P X (j+5)++true::R)) := by
  have h := join0 (zinit (P X j++Y++Y++true::R)) (zTail j R)
  rw [show 10+(14*j+54)=14*j+64 by omega] at h
  simpa only [List.append_assoc] using h

theorem zTwo0 (j : Nat) (R : List Bool) :
    run0 table (14*j+64) (A [false] (Y++P X j++Y++Y++true::R)) =
      some (A [] (Y++P X (j+5)++true::R)) := by
  have h := join0 (zinit0 (P X j++Y++Y++true::R)) (zTail j R)
  rw [show 10+(14*j+54)=14*j+64 by omega] at h
  simpa only [List.append_assoc] using h

theorem zConsume (j b : Nat) : run0 table (14*j+64) (Z j (b+2)) = some (Z (j+5) b) := by
  cases b with
  | zero =>
    have h := zTwo j [false]
    simp only [Z,P,List.append_assoc,List.nil_append] at h ⊢
    exact h
  | succ b =>
    have h := zTwo j (true::true::false::(P Y b++X))
    simp only [Z,P,List.append_assoc] at h ⊢
    exact h

theorem zAll (j b : Nat) : Live (Z j (2*b)) (Z (j+5*b) 0) := by
  induction b generalizing j with
  | zero => exact ⟨0,by rfl⟩
  | succ b ih =>
    have h := Live.trans (show Live (Z j (2*b+2)) (Z (j+5) (2*b)) from ⟨_,zConsume j (2*b)⟩) (ih (j+5))
    rw [show 2*b+2=2*(b+1) by omega,show j+5+5*b=j+5*(b+1) by omega] at h
    exact h

theorem zGrow (j : Nat) : run0 table (14*j+46) (Z j 0) = some (Z (j+2) 0) := by
  have h1 := zinit (P X (j+1))
  have h2 := zdSweep (j+1) V []
  simp only [List.append_nil] at h2
  have h := join0 h1 h2
  have h3 := zdblank (P X j++V)
  have h4 := za0 (P X j++V)
  have e : [false,false]++P X (j+1)++V = [false,false]++X++(P X j++V) := by simp only [P,List.append_assoc]
  rw [e] at h
  have h := join0 (join0 h h3) h4
  have g := aSweep j V [false]
  have h := join0 h g
  have h5 : P X j++[true,false] = true::false::P X j := by
    change P X j++X=X++P X j
    rw [P_snoc]; rfl
  rw [h5] at h
  have h := join0 h (za1 (false::P X j))
  have h := join0 h (za2 (false::true::false::P X j))
  rw [show 10+4*(j+1)+6+8+10*j+10+8=14*j+46 by omega] at h
  simp only [Z,P,List.append_assoc,List.nil_append] at h ⊢
  rw [P_snoc]
  exact h

theorem evenAll (k : Nat) : Live (allX (2*k+2)) (allX (3*k+4)) := by
  have h := Live.trans (xEven k) (hAll 3 k)
  rw [show 3+3*k+1=3*k+4 by omega] at h
  exact h

theorem blankFirst : run0 table 3765 (A [] []) = some (allX 30) := by rfl

theorem finiteEntry : Live (A [] []) (Z 300 0) := by
  have h : Live (A [] []) (allX 30) := ⟨_,blankFirst⟩
  have h : Live (A [] []) (allX 46) := h.trans (evenAll 14)
  have h : Live (A [] []) (allX 70) := h.trans (evenAll 22)
  have h : Live (A [] []) (allX 106) := h.trans (evenAll 34)
  have h : Live (A [] []) (allX 160) := h.trans (evenAll 52)
  have h : Live (A [] []) (allX 241) := h.trans (evenAll 79)
  have h : Live (A [] []) (A [false] (P Y 121++X)) := h.trans (xOdd 120)
  have g : run0 table 64 (A [false] (P Y 121++X)) = some (Z 5 118) := by
    have g := zTwo0 0 (true::true::false::(P Y 117++X))
    exact g
  have h := h.trans (show Live (A [false] (P Y 121++X)) (Z 5 118) from ⟨64,g⟩)
  exact h.trans (zAll 5 59)

def family (n : Nat) := Z (300+2*n) 0
def cost (n : Nat) := 14*(300+2*n)+46
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  unfold cost family
  rw [show 300+2*(n+1)=300+2*n+2 by omega]
  exact zGrow (300+2*n)

theorem start : ∃ t, run0 table t (A [] []) = some (family 0) := finiteEntry

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  obtain ⟨t,ht⟩ := start
  exact weighted_of_never B m (never_of_growth table family t cost ht (by intro n; unfold cost; omega) growth m hm)

#print axioms start
#print axioms growth
#print axioms cover
end BB6.Agent2Raw132LC4616
