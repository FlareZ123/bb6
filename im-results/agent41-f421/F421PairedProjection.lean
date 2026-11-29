import F421HeadProjection

namespace F421PairedProjection
open F421TertiaryGuard (Cell drain)

/-- Here a Cell stores normalized first coordinate u and unscaled second
coordinate q. This retains the previous physical P-run minus one. -/
def mark (xs : List Cell) : List Cell := xs.map fun c => ⟨8*c.p-1,c.q⟩
def unmark (xs : List Cell) : List Cell := xs.map fun c => ⟨8*c.p,c.q⟩

def pDrain (H r : Nat) : List Cell → List Cell × Nat × Nat
  | [] => ([],H,r)
  | c::cs => if c.p≤H then
      pDrain (H+c.p) (r+c.q+4*c.p) cs
    else
      let (ds,K,s) := pDrain (2*H) 0 cs
      (⟨c.p-H,c.q+4*H+r⟩::ds,K,s)

theorem drainExact (xs : List Cell) (h H r : Nat) (hh : h+1=4*H) :
    drain h r (mark xs) =
      let (ds,K,s) := pDrain H r xs
      (unmark ds,4*K-1,s) := by
  induction xs generalizing h H r with
  | nil => simp [mark,unmark,drain,pDrain]; omega
  | cons c cs ih =>
    by_cases hd : c.p≤H
    · have hd' : 8*c.p-1≤2*h+1 := by omega
      have ht : (8*c.p-1+1)/2=4*c.p := by omega
      have hh' : h+4*c.p+1=4*(H+c.p) := by omega
      simp only [mark,List.map_cons,drain,pDrain,ite_eq_left hd,ite_eq_left hd',ht]
      exact ih (h+4*c.p) (H+c.p) (r+c.q+4*c.p) hh'
    · have hd' : ¬8*c.p-1≤2*h+1 := by omega
      have hh' : 2*h+1+1=4*(2*H) := by omega
      have he := ih (2*h+1) (2*H) 0 hh'
      rcases hk : pDrain (2*H) 0 cs with ⟨ds,K,s⟩
      rw [hk] at he
      simp only [mark,List.map_cons,drain,pDrain,ite_eq_right hd,ite_eq_right hd',hk]
      rw [show List.map (fun c : Cell => ⟨8*c.p-1,c.q⟩) cs=mark cs from rfl,he]
      simp only [unmark,List.map_cons]
      simp only [List.cons.injEq,Cell.mk.injEq,Prod.mk.injEq]
      exact ⟨⟨⟨by omega,by omega⟩,trivial⟩,trivial⟩

theorem terminalLower (xs : List Cell) (H r : Nat) : H≤(pDrain H r xs).2.1 := by
  induction xs generalizing H r with
  | nil => exact Nat.le_refl H
  | cons c cs ih =>
    by_cases hd : c.p≤H
    · simpa [pDrain,hd] using Nat.le_trans (Nat.le_add_right H c.p) (ih (H+c.p) (r+c.q+4*c.p))
    · rcases he : pDrain (2*H) 0 cs with ⟨ds,K,s⟩
      have hi := ih (2*H) 0
      rw [he] at hi
      change 2*H≤K at hi
      simp [pDrain,hd,he]
      omega

theorem drainPositive (xs : List Cell) (H r : Nat) : ∀ c∈(pDrain H r xs).1, 0<c.p := by
  induction xs generalizing H r with
  | nil => simp [pDrain]
  | cons c cs ih =>
    by_cases hd : c.p≤H
    · simpa [pDrain,hd] using ih (H+c.p) (r+c.q+4*c.p)
    · rcases he : pDrain (2*H) 0 cs with ⟨ds,K,s⟩
      have hi := ih (2*H) 0
      rw [he] at hi
      intro d hm
      simp only [pDrain,ite_eq_right hd,he,List.mem_cons] at hm
      rcases hm with rfl|hm
      · change 0<c.p-H; omega
      · exact hi d hm

theorem remarkExact (xs : List Cell) : F421PrimaryEvents.remark (unmark xs)=mark xs := by
  simp [F421PrimaryEvents.remark,unmark,mark,List.map_map,Function.comp_def]

def pShift (s : Nat) : List Cell → List Cell
  | [] => []
  | c::cs => ⟨c.p+s,c.q-8*s⟩::pShift (2*s) cs

theorem shiftExact (xs : List Cell) (s : Nat) (hp : ∀ c∈xs, 0<c.p) :
    F421PrimaryEvents.shift (8*s) (unmark xs)=mark (pShift s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have hc := hp c (by simp)
    have ht := ih (2*s) (fun d hd => hp d (by simp [hd]))
    simp only [pShift,unmark,mark,List.map_cons,F421PrimaryEvents.shift]
    rw [show 2*(8*s)=8*(2*s) by omega]
    change (⟨8*c.p-1+8*s,c.q-8*s⟩ : Cell) :: F421PrimaryEvents.shift (8*(2*s)) (unmark cs) = _
    rw [ht]
    congr 2 <;> omega

theorem shiftLength (xs : List Cell) (s : Nat) : (pShift s xs).length=xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [pShift,ih]

def pStep (a : Nat) (xs : List Cell) : List Cell :=
  let (as,A,rA) := pDrain 2 0 xs
  let (bs,B,rB) := pDrain 2 0 as
  let N := 8*2^bs.length
  pShift 1 bs ++ [⟨2^bs.length+A+B,a+4*(A+B)+rA+rB-N⟩]

/-- The complete paired event recurrence; fixed rows survive both drains,
while the head may have any deletion pattern. -/
theorem stepExact (a : Nat) (c0 c1 c2 : Cell) (xs : List Cell)
    (h0 : 4≤c0.p) (h1 : 8≤c1.p) (h2 : 16≤c2.p) :
    F421PrimaryEvents.step a (c0::c1::c2::mark xs) =
      (8*2^(pStep a xs).length-1,
       ⟨c0.p-3,3⟩::⟨c1.p-6,c1.q+2⟩::⟨c2.p-12,c2.q+4⟩::mark (pStep a xs)) := by
  rcases hA : pDrain 2 0 xs with ⟨as,A,rA⟩
  rcases hB : pDrain 2 0 as with ⟨bs,B,rB⟩
  have hAl := terminalLower xs 2 0
  have hBl := terminalLower as 2 0
  rw [hA] at hAl; rw [hB] at hBl
  change 2≤A at hAl; change 2≤B at hBl
  have pa := drainExact xs 7 2 0 (by decide)
  have pb := drainExact as 7 2 0 (by decide)
  rw [hA] at pa; rw [hB] at pb
  have hpos : ∀ c∈bs, 0<c.p := by simpa [hB] using drainPositive as 2 0
  have eA := F421HeadProjection.drainThree c0 c1 c2 (mark xs) (by omega) (by omega) (by omega)
  rw [pa] at eA
  have eB := F421HeadProjection.drainThree (⟨c0.p-1-1,c0.q+1⟩ : Cell)
    ⟨c1.p-3-1,c1.q+2⟩ ⟨c2.p-7-1,c2.q+4⟩ (mark as)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  rw [pb] at eB
  simp only [F421PrimaryEvents.step,eA,F421PrimaryEvents.remark,List.map_cons]
  have er : (List.map (fun c : Cell => ⟨c.p-1,c.q⟩) (unmark as)) = mark as := remarkExact as
  rw [er,eB]
  simp only [F421PrimaryEvents.resetFar,F421PrimaryEvents.shift,List.length_cons,pStep,hA,hB]
  rw [show 2*(2*(2*1))=8*1 by decide,shiftExact bs 1 hpos]
  simp only [unmark,List.length_map,List.length_append,List.length_cons,List.length_nil,
    shiftLength,mark,List.map_append,List.map_cons,List.map_nil,List.cons_append]
  simp only [Nat.pow_succ]
  simp only [List.cons.injEq,Cell.mk.injEq,Prod.mk.injEq]
  refine ⟨by omega,⟨by omega,trivial⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_⟩
  congr 1
  simp only [List.cons.injEq,Cell.mk.injEq]
  exact ⟨⟨by omega,by omega⟩,trivial⟩

def pIter : Nat → Nat → List Cell → List Cell
  | 0, _, xs => xs
  | k+1, a, xs =>
    let ys := pStep a xs
    pIter k (8*2^ys.length-1) ys

/-- Exact first and second coordinates at any finite positive-epoch endpoint.
The retained three rows are tracked separately; the leading-b ghost is part
of the paired recurrence, so no unknown terminal merge is discarded. -/
theorem iterateExact (k a : Nat) (c0 c1 c2 : Cell) (xs : List Cell)
    (h0 : 3*k+1≤c0.p) (h1 : 6*k+2≤c1.p) (h2 : 12*k+4≤c2.p) (hd : c0.q=3) :
    F421PrimaryEvents.birthIterate k a (c0::c1::c2::mark xs) =
      ⟨c0.p-3*k,3⟩::⟨c1.p-6*k,c1.q+2*k⟩::⟨c2.p-12*k,c2.q+4*k⟩::mark (pIter k a xs) := by
  induction k generalizing a c0 c1 c2 xs with
  | zero =>
    cases c0
    simp_all [F421PrimaryEvents.birthIterate,pIter]
  | succ k ih =>
    have hs := stepExact a c0 c1 c2 xs (by omega) (by omega) (by omega)
    simp only [F421PrimaryEvents.birthIterate,hs,pIter]
    rw [ih _ _ _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) rfl]
    simp only [List.cons.injEq,Cell.mk.injEq,Nat.mul_succ]
    exact ⟨⟨by omega,trivial⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,trivial⟩

/-- Exact zero-boundary event transform, matching zeroEventStep in the
source bridge. This definition needs only the event arithmetic. -/
def zeroStep (a : Nat) (xs : List Cell) : Nat × List Cell :=
  let (as,A,rA) := drain 0 0 xs
  let N := 2^as.length
  (2*N-1,F421PrimaryEvents.resetFar (F421PrimaryEvents.shift 1 as) ++
    [⟨N+2*A+1,a+1+A+rA-N⟩])

def zeroHead (a : Nat) (xs : List Cell) : List Cell :=
  let (as,A,rA) := pDrain 2 0 xs
  let N := 8*2^as.length
  pShift 1 as ++ [⟨2^as.length+A,a+4*A+rA-N⟩]

/-- The zero step needs only one drain, with a different ghost birth formula. -/
theorem zeroExact (a : Nat) (c0 c1 c2 : Cell) (xs : List Cell)
    (h0 : 1<c0.p) (h1 : 3<c1.p) (h2 : 7<c2.p) :
    let (as,A,rA) := pDrain 2 0 xs
    let N := 8*2^as.length
    zeroStep a (c0::c1::c2::mark xs) =
      (2*N-1,⟨c0.p-1,3⟩::⟨c1.p-2,c1.q⟩::⟨c2.p-4,c2.q⟩::
      mark (pShift 1 as)++[⟨N+8*A-1,a+4*A+rA-N⟩]) := by
  rcases hA : pDrain 2 0 xs with ⟨as,A,rA⟩
  have hAl := terminalLower xs 2 0
  rw [hA] at hAl
  change 2≤A at hAl
  have pa := drainExact xs 7 2 0 (by decide)
  rw [hA] at pa
  have hpos : ∀ c∈as, 0<c.p := by simpa [hA] using drainPositive xs 2 0
  have eA := F421HeadProjection.drainThree c0 c1 c2 (mark xs) h0 h1 h2
  rw [pa] at eA
  simp only [zeroStep,eA,F421PrimaryEvents.resetFar,F421PrimaryEvents.shift,List.length_cons]
  rw [show 2*(2*(2*1))=8*1 by decide,shiftExact as 1 hpos]
  simp only [unmark,List.length_map,List.cons_append,Nat.pow_succ,List.cons.injEq,Cell.mk.injEq,Prod.mk.injEq]
  refine ⟨by omega,⟨by omega,trivial⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_⟩
  congr 1
  simp only [List.cons.injEq,Cell.mk.injEq]
  exact ⟨⟨by omega,by omega⟩,trivial⟩

/-- The next secondary physical P runs come from the SECOND event coordinate,
with a one-row offset: event row i+1 stores previous physical P minus one. -/
def nextPRuns (xs : List Cell) : List Nat := xs.tail.map fun c => c.q+1

#print axioms drainExact
#print axioms stepExact
#print axioms iterateExact
#print axioms zeroExact
end F421PairedProjection
