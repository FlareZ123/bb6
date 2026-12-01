import F421PairedProjection

namespace F421PhysicalCredit
open F421TertiaryGuard (Cell)
open F421PairedProjection (pDrain pShift pStep pIter zeroHead)

/-- Per-pass physical budgets. bad is a lower bound for q+2 when
q+1 is not divisible by four; last is the stronger final-row p bound. -/
structure Spec where
  p : Nat
  last : Nat
  q : Nat
  old : Nat
  bad : Nat

def A : Spec := ⟨2,5,16,24,72⟩
def B : Spec := ⟨1,3,24,32,80⟩
def C : Spec := ⟨1,1,32,40,88⟩

def inputSpec (first : Bool) : Spec := if first then A else B
def outputSpec (first : Bool) : Spec := if first then B else C
def carryMin (first : Bool) : Nat := if first then 32 else 36

def rowGood (sp : Spec) (i : Nat) (x : Cell) : Prop :=
  2^i ∣ x.p ∧ sp.p*2^i≤x.p ∧ sp.q*2^i≤x.q+1 ∧
    ((x.q+1)%4=0 ∨ sp.bad*2^i≤x.q+2)

def good (sp : Spec) (i : Nat) : List Cell → Prop
  | [] => True
  | x::xs => rowGood sp i x ∧
      (if xs=[] then sp.last*2^i≤x.p else sp.old*2^i≤x.q+1) ∧ good sp (i+1) xs

def drainCarry (first : Bool) (i j r : Nat) : Prop :=
  r=0 ∨ (2*2^j≤2^i ∧ carryMin first*2^j≤r+1)

set_option maxHeartbeats 0

/-- Both physical drains preserve the stated scale, credit and final-row
invariants. The first drain has the exact clock 2*2^i; the second may be
underfull. The terminal carry is zero on every nonempty valid input. -/
theorem drainBounds (first : Bool) (i j H r : Nat) (xs : List Cell)
    (hji : j≤i) (hdiv : 2^j ∣ H) (hlo : 2*2^j≤H) (hhi : H≤2*2^i)
    (hA : first=true → H=2*2^i) (hr : drainCarry first i j r)
    (hg : good (inputSpec first) i xs) :
    let (ys,K,R) := pDrain H r xs
    good (outputSpec first) j ys ∧ ys.length≤xs.length ∧
    (xs≠[] → ys≠[] ∧ R=0) ∧
    2*2^(j+ys.length)≤K ∧ 2^(j+ys.length) ∣ K := by
  induction xs generalizing i j H r with
  | nil =>
    simp only [pDrain,List.length_nil,Nat.add_zero,good]
    exact ⟨trivial,by omega,fun h => False.elim (h rfl),hlo,hdiv⟩
  | cons x xs ih =>
    rcases hg with ⟨⟨hpdiv,hp,hq,hbad⟩,hlast,htail⟩
    have hpow : 2^j≤2^i := Nat.pow_le_pow_right (n:=2) (by decide) hji
    have hpowpos : 0<2^j := Nat.pow_pos (by decide)
    have hpx : 2^j ∣ x.p := Nat.dvd_trans (Nat.pow_dvd_pow 2 hji) hpdiv
    by_cases hd : x.p≤H
    · have hne : xs≠[] := by
        intro he
        rw [he] at hlast
        simp only [if_pos rfl] at hlast
        cases first <;> simp [inputSpec,A,B] at hlast <;> omega
      have hold : (inputSpec first).old*2^i≤x.q+1 := by simpa [hne] using hlast
      have hr' : drainCarry first (i+1) j (r+x.q+4*x.p) := by
        right
        refine ⟨?_,?_⟩
        · rw [Nat.pow_succ]; omega
        · cases first <;> simp [inputSpec,A,B,carryMin] at hold hp ⊢ <;> omega
      have hA' : first=true → H+x.p=2*2^(i+1) := by
        intro he
        have hclock := hA he
        rw [he] at hp
        simp [inputSpec,A] at hp
        rw [Nat.pow_succ]
        omega
      have hrec := ih (i+1) j (H+x.p) (r+x.q+4*x.p) (by omega)
        (Nat.dvd_add hdiv hpx) (by omega) (by rw [Nat.pow_succ]; omega) hA' hr' htail
      rcases he : pDrain (H+x.p) (r+x.q+4*x.p) xs with ⟨ys,K,R⟩
      rw [he] at hrec
      have hn := hrec.2.2.1 hne
      simp only [pDrain,ite_eq_left hd,he,List.length_cons]
      exact ⟨hrec.1,by omega,fun _ => hn,hrec.2.2.2.1,hrec.2.2.2.2⟩
    · have hpd : 2^j ∣ x.p-H := Nat.dvd_sub hpx hdiv
      have hplow : 2^j≤x.p-H := Nat.le_of_dvd (by omega) hpd
      have hdiv' : 2^(j+1) ∣ 2*H := by
        rw [Nat.pow_succ,Nat.mul_comm (2^j) 2]
        exact Nat.mul_dvd_mul_left 2 hdiv
      have hrec := ih (i+1) (j+1) (2*H) 0 (by omega) hdiv'
        (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega)
        (by intro h; rw [hA h,Nat.pow_succ]; omega) (Or.inl rfl) htail
      rcases he : pDrain (2*H) 0 xs with ⟨ys,K,R⟩
      rw [he] at hrec
      have hqout : (outputSpec first).q*2^j≤x.q+4*H+r+1 := by
        cases first <;> simp [inputSpec,outputSpec,A,B,C] at hq ⊢ <;> omega
      have hbout : (x.q+4*H+r+1)%4=0 ∨ (outputSpec first).bad*2^j≤x.q+4*H+r+2 := by
        rcases hr with hzero|⟨hscale,hcarry⟩
        · subst r
          rcases hbad with hv|hv
          · left; omega
          · right
            cases first <;> simp [inputSpec,outputSpec,A,B,C] at hv ⊢ <;> omega
        · right
          cases first
          · simp [inputSpec,outputSpec,B,C,carryMin] at hq hcarry ⊢
            omega
          · have hclock := hA rfl
            simp [inputSpec,outputSpec,A,B,carryMin] at hq hcarry ⊢
            omega
      have hrow : rowGood (outputSpec first) j ⟨x.p-H,x.q+4*H+r⟩ := by
        refine ⟨hpd,?_,hqout,hbout⟩
        cases first <;> simpa [outputSpec,B,C] using hplow
      have hlastout : if ys=[] then (outputSpec first).last*2^j≤x.p-H
          else (outputSpec first).old*2^j≤x.q+4*H+r+1 := by
        by_cases ht : xs=[]
        · subst xs
          simp [pDrain] at he
          rcases he with ⟨rfl,_,_⟩
          simp only [if_pos rfl] at hlast ⊢
          cases first <;> simp [inputSpec,outputSpec,A,B,C] at hlast ⊢ <;> omega
        · have hyn := (hrec.2.2.1 ht).1
          simp only [if_neg ht] at hlast
          simp only [if_neg hyn]
          cases first <;> simp [inputSpec,outputSpec,A,B,C] at hlast ⊢ <;> omega
      have hcarryout : R=0 := by
        by_cases ht : xs=[]
        · subst xs
          simp [pDrain] at he
          omega
        · exact (hrec.2.2.1 ht).2
      have hidx : j+(ys.length+1)=j+1+ys.length := by omega
      simp only [pDrain,ite_eq_right hd,he,List.length_cons]
      refine ⟨⟨hrow,hlastout,hrec.1⟩,by omega,fun _ => ⟨by simp,hcarryout⟩,?_,?_⟩
      · rw [hidx]; exact hrec.2.2.2.1
      · rw [hidx]; exact hrec.2.2.2.2

/-- All rows after the two-pass shift will be nonlast because a new row
is appended. This is the requisite stronger old-row credit budget. -/
def oldGood (i : Nat) : List Cell → Prop
  | [] => True
  | x::xs => 2^i ∣ x.p ∧ 2*2^i≤x.p ∧ 24*2^i≤x.q+1 ∧
      ((x.q+1)%4=0 ∨ 72*2^i≤x.q+2) ∧ oldGood (i+1) xs

theorem shiftOld (i : Nat) (xs : List Cell) (hg : good C i xs) :
    oldGood i (pShift (2^i) xs) := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    rcases hg with ⟨⟨hd,hp,hq,hbad⟩,_,ht⟩
    change 1*2^i≤x.p at hp
    change 32*2^i≤x.q+1 at hq
    change (x.q+1)%4=0 ∨ 88*2^i≤x.q+2 at hbad
    have hpow : 0<2^i := Nat.pow_pos (by decide)
    simp only [pShift,oldGood]
    have htail := ih (i+1) ht
    rw [Nat.pow_succ,Nat.mul_comm (2^i) 2] at htail
    refine ⟨Nat.dvd_add hd (Nat.dvd_refl _),by omega,by omega,?_,htail⟩
    rcases hbad with hb|hb
    · left; omega
    · right; omega

theorem oldAppend (i : Nat) (xs : List Cell) (x : Cell)
    (hg : oldGood i xs) (hx : rowGood A (i+xs.length) x)
    (hl : 5*2^(i+xs.length)≤x.p) :
    good A i (xs++[x]) := by
  induction xs generalizing i with
  | nil =>
    simpa [good] using (show rowGood A i x ∧ 5*2^i≤x.p from
      ⟨by simpa using hx,by simpa using hl⟩)
  | cons y ys ih =>
    rcases hg with ⟨hd,hp,hq,hbad,ht⟩
    have he : i+(ys.length+1)=i+1+ys.length := by omega
    simp only [List.length_cons,he] at hx hl
    have htail := ih (i+1) ht hx hl
    have hr : rowGood A i y := by
      exact ⟨hd,hp,by change 16*2^i≤y.q+1; omega,hbad⟩
    simp only [List.cons_append,good]
    refine ⟨hr,?_,htail⟩
    simpa [A] using hq

theorem headStepGood (xs : List Cell) (hne : xs≠[]) (hg : good A 0 xs) :
    good A 0 (pStep (8*2^xs.length-1) xs) := by
  rcases hA : pDrain 2 0 xs with ⟨as,HA,rA⟩
  have ha := drainBounds true 0 0 2 0 xs (by decide) (by decide) (by decide)
    (by decide) (by decide) (Or.inl rfl) hg
  rw [hA] at ha
  have hane := ha.2.2.1 hne
  rcases hB : pDrain 2 0 as with ⟨bs,HB,rB⟩
  have hb := drainBounds false 0 0 2 0 as (by decide) (by decide) (by decide)
    (by decide) (by decide) (Or.inl rfl) ha.1
  rw [hB] at hb
  have hbne := hb.2.2.1 hane.1
  let N := 2^bs.length
  have hN : 0<N := Nat.pow_pos (by decide)
  have hpowAB : N≤2^as.length := Nat.pow_le_pow_right (n:=2) (by decide) hb.2.1
  have hpowAX : N≤2^xs.length := Nat.pow_le_pow_right (n:=2) (by decide)
    (Nat.le_trans hb.2.1 ha.2.1)
  have hAlow : 2*2^as.length≤HA := by simpa using ha.2.2.2.1
  have hBlow : 2*N≤HB := by simpa [N] using hb.2.2.2.1
  have hAd : 2^as.length ∣ HA := by simpa using ha.2.2.2.2
  have hBd : N ∣ HB := by simpa [N] using hb.2.2.2.2
  have hAd' : N ∣ HA := Nat.dvd_trans (Nat.pow_dvd_pow 2 hb.2.1) hAd
  let birth : Cell := ⟨N+HA+HB,8*2^xs.length-1+4*(HA+HB)+rA+rB-8*N⟩
  have hq : 16*N≤birth.q+1 := by
    dsimp [birth]
    rw [hane.2,hbne.2]
    omega
  have hqmod : (birth.q+1)%4=0 := by
    dsimp [birth]
    rw [hane.2,hbne.2]
    omega
  have hbp : 5*N≤birth.p := by dsimp [birth]; omega
  have hbd : N ∣ birth.p := Nat.dvd_add (Nat.dvd_add (Nat.dvd_refl N) hAd') hBd
  have hrow : rowGood A (0+(pShift 1 bs).length) birth := by
    rw [F421PairedProjection.shiftLength,Nat.zero_add]
    exact ⟨hbd,by change 2*N≤birth.p; omega,hq,Or.inl hqmod⟩
  have hlast : 5*2^(0+(pShift 1 bs).length)≤birth.p := by
    rw [F421PairedProjection.shiftLength,Nat.zero_add]
    exact hbp
  have h := oldAppend 0 (pShift 1 bs) birth (shiftOld 0 bs hb.1) hrow hlast
  simpa [pStep,hA,hB,birth,N] using h

theorem headStepNonempty (a : Nat) (xs : List Cell) : pStep a xs≠[] := by
  unfold pStep
  rcases hA : pDrain 2 0 xs with ⟨as,HA,rA⟩
  rcases hB : pDrain 2 0 as with ⟨bs,HB,rB⟩
  simp [hA,hB]

theorem headIterGood (k : Nat) (xs : List Cell) (hne : xs≠[]) (hg : good A 0 xs) :
    (pIter k (8*2^xs.length-1) xs)≠[] ∧ good A 0 (pIter k (8*2^xs.length-1) xs) := by
  induction k generalizing xs with
  | zero => exact ⟨hne,hg⟩
  | succ k ih =>
    exact ih _ (headStepNonempty _ _) (headStepGood xs hne hg)

theorem initialHeadGood : good A 0 [⟨5,15⟩] := by decide

theorem epochGood (S : Nat) :
    (pIter S 15 [⟨5,15⟩])≠[] ∧ good A 0 (pIter S 15 [⟨5,15⟩]) :=
  headIterGood S [⟨5,15⟩] (by simp) initialHeadGood

#print axioms drainBounds
#print axioms epochGood
end F421PhysicalCredit
