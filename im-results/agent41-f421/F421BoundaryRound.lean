import F421BulkProfileSeed

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard F421BulkProfile

/-- Exact marked input of an odd D/E round trip, before the E drain. -/
def roundInput (B : Nat) : List PC → List PC
  | [] => []
  | c::cs => ⟨c.p+B-1,c.q-B⟩::roundInput (2*B) cs

theorem roundInputLength (B : Nat) (cs : List PC) : (roundInput B cs).length=cs.length := by
  induction cs generalizing B with
  | nil => rfl
  | cons c cs ih => simp [roundInput,ih]

theorem roundInputAppend (B : Nat) (xs ys : List PC) :
    roundInput B (xs++ys)=roundInput B xs++roundInput (B*2^xs.length) ys := by
  induction xs generalizing B with
  | nil => simp [roundInput]
  | cons c cs ih =>
    simp only [List.cons_append,roundInput,List.length_cons,Nat.pow_succ,ih]
    rw [show B*(2^cs.length*2)=2*B*2^cs.length by ac_rfl]

theorem roundCross (b A B : Nat) (c : PC) (cs : List PC) (hB : 1≤B)
    (hp : pLower 1 (c::cs)) (hq : QBudget 1 B (c::cs)) :
    crossDirect A (c.q-B+1) (strictFinish B (crossDirect b c.p cs))=
      roundInput B (c::cs)++[⟨A,b-(B*2^(c::cs).length)⟩] := by
  induction cs generalizing B c with
  | nil =>
    have hc := hp c (by simp)
    simp only [crossDirect,strictFinish,roundInput,List.length_cons,List.length_nil,Nat.pow_zero,Nat.pow_succ,Nat.one_mul,List.nil_append,List.cons_append,List.cons.injEq,Cell.mk.injEq,and_true]
    exact ⟨⟨by omega,by omega⟩,trivial,by omega⟩
  | cons d ds ih =>
    have hc := hp c (by simp)
    have hq' := hq.2.1
    have ht : pLower 1 (d::ds) := fun t ht => hp t (by simp [ht])
    have hh := ih (2*B) d (by omega) ht hq.2
    simp only [crossDirect,strictFinish,roundInput,List.cons_append,List.cons.injEq,Cell.mk.injEq]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    change crossDirect A (d.q-(2*B-1)) (strictFinish (2*B) (crossDirect b d.p ds))=_
    rw [show d.q-(2*B-1)=d.q-2*B+1 by omega,hh]
    simp only [List.length_cons,Nat.pow_succ]
    rw [show B*((2^ds.length*2)*2)=2*B*(2^ds.length*2) by ac_rfl]
    rfl

/-- Strict prefixes can be paid independently of the terminal deletion tail. -/
theorem strictPrefix (B : Nat) (xs ys : List PC) (hB : 1≤B) (hg : strictBudget B xs) :
    drain (B-1) 0 (xs++ys)=
      let (ds,H,r) := drain (B*2^xs.length-1) 0 ys
      (strictFinish B xs++ds,H,r) := by
  induction xs generalizing B with
  | nil => simp [strictFinish]
  | cons c cs ih =>
    obtain ⟨hp,hq,ht⟩ := hg
    have hn : 2*(B-1)+1=2*B-1 := by omega
    simp only [List.cons_append,drain,hn,show ¬c.p≤2*B-1 by omega,ite_false,strictFinish,List.length_cons,Nat.pow_succ]
    rw [ih (2*B) (by omega) ht,show B*(2^cs.length*2)=2*B*2^cs.length by ac_rfl]
    rcases drain (2*B*2^cs.length-1) 0 ys with ⟨ds,H,r⟩
    simp only [List.cons_append,Nat.add_zero]
    rw [show c.q+(B-1)+1=c.q+B by omega]

theorem guardPrefix (B : Nat) (xs ys : List PC) (hB : 1≤B) (hg : strictBudget B xs)
    (hy : guarded (B*2^xs.length-1) ys) : guarded (B-1) (xs++ys) := by
  induction xs generalizing B with
  | nil => simpa using hy
  | cons c cs ih =>
    obtain ⟨hp,hq,ht⟩ := hg
    have hm : min c.p (2*(B-1)+1)=2*B-1 := by omega
    have hn : B-1+(2*B-1+1)/2=2*B-1 := by omega
    simp only [List.cons_append,MergedDrain.guarded,hm,hn]
    refine ⟨hq,by omega,by omega,ih (2*B) (by omega) ht ?_⟩
    simpa only [List.length_cons,Nat.pow_succ,show B*(2^cs.length*2)=2*B*2^cs.length by ac_rfl] using hy

theorem finishAppend (B : Nat) (xs ys : List PC) : strictFinish B (xs++ys)=strictFinish B xs++strictFinish (B*2^xs.length) ys := by
  induction xs generalizing B with
  | nil => simp [strictFinish]
  | cons c cs ih =>
    simp only [List.cons_append,strictFinish,ih,List.length_cons,Nat.pow_succ]
    rw [show B*(2^cs.length*2)=2*B*2^cs.length by ac_rfl]

theorem decAppend (xs ys : List PC) : dec (xs++ys)=dec xs++dec ys := by simp [dec]
theorem decLength (cs : List PC) : (dec cs).length=cs.length := by simp [dec]

theorem bulkMark (p q B : Nat) (xs : List PC) (hp : 5≤p) (hB : 1≤B) (hg : bulk p q B xs) :
    strictBudget B (dec xs) ∧ bulk (p-2) (q+1) B (strictFinish B (dec xs)) := by
  induction xs generalizing B with
  | nil => exact ⟨trivial,trivial⟩
  | cons c cs ih =>
    obtain ⟨hc,hq,ht⟩ := hg
    obtain ⟨h1,h2⟩ := ih (2*B) (by omega) ht
    have hmul := Nat.mul_le_mul_right B hp
    have hmul' : (p-2)*B+2*B=p*B := by rw [←Nat.add_mul,show p-2+2=p by omega]
    exact ⟨⟨by change 2*B+2≤c.p-1; omega,by change 2≤c.q; omega,h1⟩,
      ⟨by change (p-2)*B≤c.p-1-(2*B-1); omega,by change (q+1)*B+2≤c.q+B; rw [Nat.add_mul]; omega,h2⟩⟩

theorem bulkRound (p q B : Nat) (xs : List PC) (hp : 4≤p) (hq : 1≤q) (hB : 1≤B) (hg : bulk p q B xs) :
    strictBudget B (roundInput B xs) ∧ bulk (p-1) q B (strictFinish B (roundInput B xs)) := by
  induction xs generalizing B with
  | nil => exact ⟨trivial,trivial⟩
  | cons c cs ih =>
    obtain ⟨hc,hq',ht⟩ := hg
    obtain ⟨h1,h2⟩ := ih (2*B) (by omega) ht
    have hmul := Nat.mul_le_mul_right B hp
    have hmulQ := Nat.mul_le_mul_right B hq
    have hmul' : (p-1)*B+B=p*B := by
      calc
        _ = (p-1+1)*B := by rw [Nat.add_mul,Nat.one_mul]
        _ = _ := by rw [show p-1+1=p by omega]
    exact ⟨⟨by change 2*B+2≤c.p+B-1; omega,by change 2≤c.q-B; omega,h1⟩,
      ⟨by change (p-1)*B≤c.p+B-1-(2*B-1); omega,by change q*B+2≤c.q-B+B; omega,h2⟩⟩

#print axioms roundCross
#print axioms strictPrefix
#print axioms bulkRound
end BB6Coverage.Agent41F421.EpochWords
