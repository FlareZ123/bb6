import F421TertiaryBlankZero

namespace BB6Coverage.Agent41F421.EpochWords

/-- The physical zero endpoint of each tertiary bit, independent of the
    primary recurrence. The initial suffix counter is the number of borrows. -/
def tTailFinal : List TC → List TC
  | [] => []
  | c::cs => ⟨c.z-counter (c::cs),c.r+counter cs+bit c.f,false⟩::tTailFinal cs

theorem tTailFinalDecrement (lo hi : List TC) (c : TC) (hc : c.f=true) (hl : clear lo)
    (hg : tailGood (lo++c::hi)) (hcount : counter (touch lo++target c::hi)+1=counter (lo++c::hi)) :
    tTailFinal (touch lo++target c::hi)=tTailFinal (lo++c::hi) := by
  induction lo with
  | nil =>
    simp only [List.nil_append,touch,List.map_nil,tTailFinal,target,bit,hc,ite_true,ite_false,counter]
    simp only [Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero]
    congr 2 <;> omega
  | cons d ds ih =>
    have hd := hl d (by simp)
    have hh : clear ds := fun t ht => hl t (by simp [ht])
    have hh' : tailGood (ds++c::hi) := hg.2.2
    have he : counter (touch ds++target c::hi)+1=counter (ds++c::hi) := by
      change 1+2*counter (touch ds++target c::hi)+1=bit d.f+2*counter (ds++c::hi) at hcount
      simp only [hd,bit,Bool.false_eq_true,ite_false,Nat.zero_add] at hcount
      omega
    have hz : counter (d::(ds++c::hi))+2≤d.z := hg.1
    simp only [touch,List.map_cons,List.cons_append,tTailFinal,counter,hd,bit,ite_false,ite_true,Nat.zero_add,Nat.add_zero]
    change ⟨d.z-1-(1+2*counter (touch ds++target c::hi)),d.r+counter (touch ds++target c::hi)+1,false⟩::tTailFinal (touch ds++target c::hi) = _
    rw [ih hh hh' he]
    simp only [Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero]
    congr 2 <;> omega

theorem tTailFinalZero (xs : List TC) (hc : counter xs=0) : tTailFinal xs=xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have hf := zeroClear (c::cs) hc c (by simp)
    have hc' : counter cs=0 := by simp [counter,bit,hf] at hc; omega
    cases c
    simp_all [tTailFinal,bit,counter]

theorem tTailFinalLength (xs : List TC) : (tTailFinal xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp [tTailFinal,ih]

theorem tertiaryEpochTailExact (n slack a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool)
    (hp : primary (n+slack) a b cs) (hx : 3≤x) (hy : n+2≤y) (hc : counter xs=n) (hg : tailGood xs) :
    ∃ a' b' ds, primary slack a' b' ds ∧ clear (tTailFinal xs) ∧ tailGood (tTailFinal xs) ∧
      reaches n (body a b x y cs xs U) (body a' b' (x+n) (y-n) ds (tTailFinal xs) U) := by
  induction n generalizing a b x y cs xs with
  | zero =>
    rw [tTailFinalZero xs hc]
    refine ⟨a,b,cs,by simpa using hp,zeroClear xs hc,hg,?_⟩
    simp only [Nat.add_zero,Nat.sub_zero]; exact ⟨0,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨lo,c,hi,he,hclear,hvalid,hf,hz,hg',hc'⟩ := tailDecrease xs hg (by omega)
    rw [he] at hc hc' hg ⊢
    rw [show n+1+slack=n+slack+1 by omega] at hp
    obtain ⟨a1,b1,cs1,hp1,hs⟩ := primaryCycle (n+slack) a b x y cs lo hi c U hp hx (by omega) hvalid hclear hf hz
    have hcount : counter (touch lo++target c::hi)=n := by omega
    obtain ⟨a2,b2,ds,hp2,hcl,hg2,ht⟩ := ih a1 b1 (x+1) (y-1) cs1 (touch lo++target c::hi) hp1 (by omega) (by omega) hcount hg'
    rw [tTailFinalDecrement lo hi c hf hclear hg hc'] at hcl hg2 ht
    refine ⟨a2,b2,ds,hp2,hcl,hg2,?_⟩
    have h := reachesTrans hs ht
    simpa only [show 1+n=n+1 by omega,show x+1+n=x+(n+1) by omega,show y-1-n=y-(n+1) by omega] using h

#print axioms tTailFinalDecrement
#print axioms tertiaryEpochTailExact
end BB6Coverage.Agent41F421.EpochWords
