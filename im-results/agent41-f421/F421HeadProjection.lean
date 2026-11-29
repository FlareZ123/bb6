import F421PrimaryEvents
import TertiaryHead

namespace F421HeadProjection
open F421TertiaryGuard (Cell drain)

def marked (us : List Nat) : List Nat := us.map (fun u => 8*u-1)
def unmarked (us : List Nat) : List Nat := us.map (fun u => 8*u)

/-- Both the survivor first coordinates and the terminal accumulator of a
mod-eight physical drain are exactly the normalized drain, independent of
all second coordinates and the initial merging carry. -/
theorem drainProjection (xs : List Cell) (us : List Nat) (h H r : Nat)
    (hx : xs.map Cell.p = marked us) (hh : h+1=4*H) :
    let (ys,h',_) := drain h r xs
    let (vs,H') := F421TertiaryHead.drain H us
    ys.map Cell.p = unmarked vs ∧ h'+1=4*H' := by
  induction xs generalizing us h H r with
  | nil =>
    cases us with
    | nil => simpa [drain,F421TertiaryHead.drain,unmarked] using hh
    | cons u us => simp [marked] at hx
  | cons c cs ih =>
    cases us with
    | nil => simp [marked] at hx
    | cons u us =>
      simp only [List.map_cons,marked,List.cons.injEq] at hx
      have htest : c.p ≤ 2*h+1 ↔ u≤H := by omega
      by_cases hd : u≤H
      · have hd' := htest.mpr hd
        have ht : (c.p+1)/2=4*u := by omega
        have hh' : h+(c.p+1)/2+1=4*(H+u) := by omega
        simpa only [drain,F421TertiaryHead.drain,ite_eq_left hd,ite_eq_left hd'] using
          ih us (h+(c.p+1)/2) (H+u) (r+c.q+(c.p+1)/2) hx.2 hh'
      · have hd' : ¬c.p≤2*h+1 := fun hc => hd (htest.mp hc)
        have hh' : (2*h+1)+1=4*(2*H) := by omega
        have hi := ih us (2*h+1) (2*H) 0 hx.2 hh'
        rcases he : drain (2*h+1) 0 cs with ⟨ys,h',r'⟩
        rcases hf : F421TertiaryHead.drain (2*H) us with ⟨vs,H'⟩
        rw [he,hf] at hi
        simp only [drain,F421TertiaryHead.drain,ite_eq_right hd,ite_eq_right hd',he,hf,
          unmarked,List.map_cons,List.cons.injEq]
        exact ⟨⟨by omega,hi.1⟩,hi.2⟩

theorem remarkProjection (xs : List Cell) (us : List Nat)
    (hx : xs.map Cell.p=unmarked us) :
    (F421PrimaryEvents.remark xs).map Cell.p=marked us := by
  induction xs generalizing us with
  | nil => cases us <;> simp [unmarked,marked,F421PrimaryEvents.remark] at *
  | cons c cs ih =>
    cases us with
    | nil => simp [unmarked] at hx
    | cons u us =>
      simp only [unmarked,List.map_cons,List.cons.injEq] at hx
      have ht := ih us hx.2
      simp only [F421PrimaryEvents.remark,List.map_cons,marked,List.cons.injEq]
      exact ⟨by omega,ht⟩

theorem shiftProjection (xs : List Cell) (us : List Nat) (s : Nat)
    (hx : xs.map Cell.p=unmarked us) (hp : ∀ u ∈ us, 0<u) :
    (F421PrimaryEvents.shift (8*s) xs).map Cell.p = marked (F421TertiaryHead.boost s us) := by
  induction xs generalizing us s with
  | nil => cases us <;> simp [unmarked,marked,F421PrimaryEvents.shift,F421TertiaryHead.boost] at *
  | cons c cs ih =>
    cases us with
    | nil => simp [unmarked] at hx
    | cons u us =>
      simp only [unmarked,List.map_cons,List.cons.injEq] at hx
      have hu := hp u (by simp)
      have ht := ih us (2*s) hx.2 (fun v hv => hp v (by simp [hv]))
      simp only [F421PrimaryEvents.shift,F421TertiaryHead.boost,marked,List.map_cons,List.cons.injEq]
      refine ⟨?_,?_⟩
      · omega
      · simpa only [marked,show 2*(8*s)=8*(2*s) by omega] using ht

theorem drainPositive (us : List Nat) (H : Nat) :
    ∀ u ∈ (F421TertiaryHead.drain H us).1, 0<u := by
  induction us generalizing H with
  | nil => simp [F421TertiaryHead.drain]
  | cons u us ih =>
    by_cases hd : u≤H
    · simpa [F421TertiaryHead.drain,hd] using ih (H+u)
    · intro v hv
      simp only [F421TertiaryHead.drain,ite_eq_right hd,List.mem_cons] at hv
      rcases hv with rfl|hv
      · omega
      · exact ih (2*H) v hv

/-- The three fixed far rows survive one drain and the head begins with
terminal accumulator 7, independently of all nearer rows. -/
theorem drainThree (c0 c1 c2 : Cell) (cs : List Cell)
    (h0 : 1<c0.p) (h1 : 3<c1.p) (h2 : 7<c2.p) :
    drain 0 0 (c0::c1::c2::cs) =
      let (ds,H,r) := drain 7 0 cs
      (⟨c0.p-1,c0.q+1⟩::⟨c1.p-3,c1.q+2⟩::⟨c2.p-7,c2.q+4⟩::ds,H,r) := by
  simp only [drain,show ¬c0.p≤2*0+1 by omega,ite_false]
  simp only [show 2*0+1=1 by decide,show ¬c1.p≤2*1+1 by omega,show 2*1+1=3 by decide,show ¬c2.p≤2*3+1 by omega,show 2*3+1=7 by decide,ite_false]

theorem lengthProjection (xs : List Cell) (us : List Nat)
    (hx : xs.map Cell.p=unmarked us) : xs.length=us.length := by
  have h := congrArg List.length hx
  simpa [unmarked] using h

/-- A complete positive event step, including the three retained far cells
and the newly born leading-b ghost.  The normalized list encodes event
first coordinates, i.e. the old Q-runs, not the physical P-runs. -/
theorem stepProjection (a : Nat) (c0 c1 c2 : Cell) (cs : List Cell) (us : List Nat)
    (h0 : 4≤c0.p) (h1 : 8≤c1.p) (h2 : 16≤c2.p)
    (hx : cs.map Cell.p=marked us) :
    (F421PrimaryEvents.step a (c0::c1::c2::cs)).2.map Cell.p =
      [c0.p-3,c1.p-6,c2.p-12]++marked (F421TertiaryHead.step us) := by
  rcases hA : drain 7 0 cs with ⟨as,A,rA⟩
  rcases hNA : F421TertiaryHead.drain 2 us with ⟨vs,NA⟩
  have pa := drainProjection cs us 7 2 0 hx (by decide)
  rw [hA,hNA] at pa
  have hma := remarkProjection as vs pa.1
  rcases hB : drain 7 0 (F421PrimaryEvents.remark as) with ⟨bs,B,rB⟩
  rcases hNB : F421TertiaryHead.drain 2 vs with ⟨ws,NB⟩
  have pb := drainProjection (F421PrimaryEvents.remark as) vs 7 2 0 hma (by decide)
  rw [hB,hNB] at pb
  have hpos : ∀ u∈ws, 0<u := by simpa [hNB] using drainPositive vs 2
  have hshift := shiftProjection bs ws 1 pb.1 hpos
  have hlen := lengthProjection bs ws pb.1
  have eA := drainThree c0 c1 c2 cs (by omega) (by omega) (by omega)
  rw [hA] at eA
  have eB := drainThree (⟨c0.p-1-1,c0.q+1⟩ : Cell)
    ⟨c1.p-3-1,c1.q+2⟩ ⟨c2.p-7-1,c2.q+4⟩
    (F421PrimaryEvents.remark as) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  rw [hB] at eB
  simp only [F421PrimaryEvents.step,eA,F421PrimaryEvents.remark,List.map_cons] at ⊢
  have er : (List.map (fun c : Cell => ⟨c.p-1,c.q⟩) as) = F421PrimaryEvents.remark as := rfl
  rw [er,eB]
  simp only [F421PrimaryEvents.resetFar,F421PrimaryEvents.shift,List.map_append,List.map_cons,
    List.map_nil,List.length_cons,F421TertiaryHead.step,hNA,hNB,marked]
  simp only [show 2*(2*(2*1))=8*1 by decide,show 2^((bs.length+1)+1+1)=8*2^bs.length by
    simp only [Nat.pow_succ]; omega]
  rw [hshift,hlen]
  simp only [marked,List.cons_append,List.nil_append,List.cons.injEq]
  have ha : A+1=4*NA := pa.2
  have hb : B+1=4*NB := pb.2
  refine ⟨by omega,by omega,by omega,?_⟩
  congr 1
  simp only [List.cons.injEq]
  exact ⟨by omega,trivial⟩

def iterateHead : Nat → List Nat → List Nat
  | 0, us => us
  | k+1, us => iterateHead k (F421TertiaryHead.step us)

/-- Whole-epoch projection, with no enumeration of the normalized head or
bound on its length.  The far-row hypotheses are only the budgets needed
to retain them during all k steps. -/
theorem iterateProjection (k a p0 p1 p2 : Nat) (xs : List Cell) (us : List Nat)
    (hx : xs.map Cell.p = [p0,p1,p2] ++ marked us)
    (h0 : 3*k+1≤p0) (h1 : 6*k+2≤p1) (h2 : 12*k+4≤p2) :
    (F421PrimaryEvents.birthIterate k a xs).map Cell.p =
      [p0-3*k,p1-6*k,p2-12*k] ++ marked (iterateHead k us) := by
  induction k generalizing a p0 p1 p2 xs us with
  | zero => simpa [F421PrimaryEvents.birthIterate,iterateHead] using hx
  | succ k ih =>
    change xs.map Cell.p = p0::p1::p2::marked us at hx
    obtain ⟨c0,xs,rfl,hp0,hx⟩ := List.map_eq_cons_iff.mp hx
    obtain ⟨c1,xs,rfl,hp1,hx⟩ := List.map_eq_cons_iff.mp hx
    obtain ⟨c2,cs,rfl,hp2,hx⟩ := List.map_eq_cons_iff.mp hx
    have hs := stepProjection a c0 c1 c2 cs us (by omega) (by omega) (by omega) hx
    rw [hp0,hp1,hp2] at hs
    rcases he : F421PrimaryEvents.step a (c0::c1::c2::cs) with ⟨a',xs'⟩
    rw [he] at hs
    have hn := ih a' (p0-3) (p1-6) (p2-12) xs' (F421TertiaryHead.step us) hs
      (by omega) (by omega) (by omega)
    simp only [F421PrimaryEvents.birthIterate,he,iterateHead]
    rw [hn]
    simp only [Nat.mul_succ]
    simp only [List.cons_append,List.nil_append,List.cons.injEq]
    exact ⟨by omega,by omega,by omega,trivial⟩

#print axioms drainProjection
#print axioms stepProjection
#print axioms iterateProjection
end F421HeadProjection
