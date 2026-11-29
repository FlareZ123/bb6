import F421BulkOSeed

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z R E)
open F421DrainPlan (Row)
open F421BulkProfile

/-- Positional budgets on the reversed, once-decremented bulk. -/
def reverseBudget (B : Nat) : List PC → Prop
  | [] => True
  | c::cs => 14*(B*2^cs.length)≤c.p+1 ∧ 7*(B*2^cs.length)+2≤c.q ∧ reverseBudget B cs

theorem reverseBudgetSnoc (B : Nat) (cs : List PC) (c : PC)
    (hg : reverseBudget (2*B) cs) (hp : 14*B≤c.p+1) (hq : 7*B+2≤c.q) :
    reverseBudget B (cs++[c]) := by
  induction cs with
  | nil => exact ⟨by simpa using hp,by simpa using hq,trivial⟩
  | cons d ds ih =>
    have hpow : B*2^(ds++[c]).length=2*B*2^ds.length := by
      simp only [List.length_append,List.length_singleton,Nat.pow_succ]
      ac_rfl
    refine ⟨?_,?_,ih hg.2.2⟩
    · change 14*(B*2^(ds++[c]).length)≤d.p+1
      rw [hpow]; exact hg.1
    · change 7*(B*2^(ds++[c]).length)+2≤d.q
      rw [hpow]; exact hg.2.1

theorem reverseBudgetOf (B : Nat) (xs : List PC) (hB : 1≤B) (hg : bulk 14 7 B xs) :
    reverseBudget B (dec xs).reverse := by
  induction xs generalizing B with
  | nil => trivial
  | cons c cs ih =>
    simp only [dec,List.map_cons,List.reverse_cons]
    apply reverseBudgetSnoc B _ ⟨c.p-1,c.q⟩ (ih (2*B) (by omega) hg.2.2)
    · have hp := hg.1; change 14*B≤c.p-1+1; omega
    · exact hg.2.1

/-- Convert the marked shifted rows after edge 57 back to physical tertiary
    cells. One extra P was consumed by the final carry and the half shift
    consumes one more P and one Q. -/
def tertiaryCell (c : PC) : TC := ⟨c.p-2,c.q-1,true⟩
def tertiaryTail (cs : List PC) : List TC := cs.map tertiaryCell

theorem tertiaryCounter (cs : List PC) : counter (tertiaryTail cs)+1=2^cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change 1+2*counter (tertiaryTail cs)+1=2^cs.length.succ
    rw [Nat.pow_succ]
    omega

/-- Q-run budgets sufficient to finance the next secondary phase, even
    after adding one more bit to the tail. -/
def rWide : List TC → Prop
  | [] => True
  | c::cs => 2^(cs.length+1)≤c.r ∧ rWide cs

/-- The maximal all-but-last strict carry, at any width, preserves enough
    positional credit for the *entire* next tertiary countdown. The final
    untouched marked row has an independent positive zero-boundary budget. -/
theorem finishAllButLastWide (cs : List PC) (hn : cs≠[]) (hg : reverseBudget 1 cs) :
    ∃ ys d, F421StrictCarryPlan.finish (2^(cs.length-1)-1) (MergedDrain.rows true cs)=
      MergedDrain.rows false ys++[MergedDrain.toRow true d] ∧
      (∀ x∈ys, 2≤x.p ∧ 2≤x.q) ∧ 13≤d.p ∧ 9≤d.q ∧ ys.length+1=cs.length ∧
      tailGood (tertiaryTail ys) ∧ rWide (tertiaryTail ys) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases cs with
    | nil =>
      have hp : 14≤c.p+1 := by simpa [reverseBudget] using hg.1
      have hq : 9≤c.q := by simpa [reverseBudget] using hg.2.1
      refine ⟨[],c,?_,by simp,by omega,hq,by simp,trivial,trivial⟩
      simp [F421StrictCarryPlan.finish_zero,MergedDrain.rows]
    | cons d ds =>
      let B := 2^ds.length
      have hB : 1≤B := Nat.pow_pos (by decide)
      have hpow : 2^((c::d::ds).length-1)=2*B := by
        simp only [List.length_cons,Nat.add_sub_cancel,Nat.pow_succ,B,Nat.mul_comm]
      have hpow' : 2^((d::ds).length-1)=B := by simp [B]
      have hp : 14*(2*B)≤c.p+1 := by simpa only [List.length_cons,Nat.pow_succ,Nat.one_mul,show 2^ds.length*2=2*B by simp [B,Nat.mul_comm]] using hg.1
      have hq : 7*(2*B)+2≤c.q := by simpa only [List.length_cons,Nat.pow_succ,Nat.one_mul,show 2^ds.length*2=2*B by simp [B,Nat.mul_comm]] using hg.2.1
      obtain ⟨ys,z,hf,hv,hp',hq',hl,ht,hw⟩ := ih (by simp) hg.2.2
      rw [hpow'] at hf
      let x : PC := ⟨c.p-(2*B-1),c.q+B⟩
      refine ⟨x::ys,z,?_,?_,hp',hq',?_,?_,?_⟩
      · rw [hpow]
        change ⟨c.p-(2*B-1),c.q+((2*B-1+1)/2),decide ((2*B-1+1)%2=1)⟩::
            F421StrictCarryPlan.finish (2*B-1-(2*B-1+1)/2) (MergedDrain.rows true (d::ds)) = _
        rw [show (2*B-1+1)/2=B by omega,show (2*B-1+1)%2=0 by omega,show 2*B-1-B=B-1 by omega,hf]
        rfl
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨by dsimp [x]; omega,by dsimp [x]; omega⟩
        · exact hv y hy
      · simp only [List.length_cons] at hl ⊢; omega
      · have hcount := tertiaryCounter (x::ys)
        have he : (x::ys).length=ds.length+1 := by simp only [List.length_cons] at hl ⊢; omega
        rw [he,Nat.pow_succ,←show B=2^ds.length from rfl] at hcount
        change counter (tertiaryTail (x::ys))+2≤x.p-2 ∧ 2≤x.q-1 ∧ tailGood (tertiaryTail ys)
        have hx : 2*B+1≤x.p-2 := by dsimp [x]; omega
        exact ⟨by omega,by dsimp [x]; omega,ht⟩

      · change 2^((tertiaryTail ys).length+1)≤x.q-1 ∧ rWide (tertiaryTail ys)
        have he : (tertiaryTail ys).length=ds.length := by simp only [tertiaryTail,List.length_map,List.length_cons] at hl ⊢; omega
        rw [he,Nat.pow_succ,←show B=2^ds.length from rfl]
        exact ⟨by dsimp [x]; omega,hw⟩

theorem finishAllButLastBudget (cs : List PC) (hn : cs≠[]) (hg : reverseBudget 1 cs) :
    ∃ ys d, F421StrictCarryPlan.finish (2^(cs.length-1)-1) (MergedDrain.rows true cs)=
      MergedDrain.rows false ys++[MergedDrain.toRow true d] ∧
      (∀ x∈ys, 2≤x.p ∧ 2≤x.q) ∧ 13≤d.p ∧ 9≤d.q ∧ ys.length+1=cs.length ∧
      tailGood (tertiaryTail ys) := by
  obtain ⟨ys,d,hf,hv,hp,hq,hl,ht,_⟩ := finishAllButLastWide cs hn hg
  exact ⟨ys,d,hf,hv,hp,hq,hl,ht⟩

#print axioms reverseBudgetOf
#print axioms tertiaryCounter
#print axioms finishAllButLastBudget
end BB6Coverage.Agent41F421.EpochWords
