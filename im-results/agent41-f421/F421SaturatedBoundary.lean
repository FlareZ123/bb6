import F421SaturatedCarry
import F421SaturatedCompose

namespace BB6Coverage.Agent41F421.SaturatedCarry
open BB6Coverage Agent31Pump Regular F421DrainPlan GeneralDrain

def weakLowGood (cs : List Row) : Prop := ∀ c∈cs, c.mark=false ∧ 2≤c.q

theorem weakCarryInput (b : Nat) (cs : List Row) (p : Nat) (hb : 2≤b) (hp : 1≤p) (hg : weakLowGood cs) :
    inputs (carrySegs b cs p)=rep Q b++GeneralDrain.nearWord cs++rep P p := by
  induction cs generalizing b with
  | nil => simp [carrySegs,inputs,segInput,GeneralDrain.nearWord,show b-2+2=b by omega,show p-1+1=p by omega]
  | cons c cs ih =>
    obtain ⟨hm,hq⟩ := hg c (by simp)
    have ht : weakLowGood cs := by intro x hx; exact hg x (by simp [hx])
    by_cases h0 : c.p=0
    · rw [carrySegs,ite_eq_left h0,ih (b+c.q) (by omega) ht,repAdd]
      simp [GeneralDrain.nearWord,rowWord,hm,h0,rep,List.append_assoc]
    · have h := ih c.q hq ht
      rw [carrySegs,ite_eq_right h0]
      change segInput (b-2,c.p-1)++inputs (carrySegs c.q cs p)=_
      rw [h]
      simp [segInput,GeneralDrain.nearWord,rowWord,hm,show b-2+2=b by omega,show c.p-1+1=c.p by omega,List.append_assoc]

theorem weakCarryOutput (b : Nat) (cs : List Row) (p : Nat) (hb : 2≤b) (hg : weakLowGood cs) :
    outputs (carrySegs b cs p)=Z++rep Q b++GeneralDrain.nearWord (cs.map lowStep)++rep P (p-1) := by
  induction cs generalizing b with
  | nil => simp [carrySegs,outputs,segOutput,GeneralDrain.nearWord,show b-2+2=b by omega,List.append_assoc]
  | cons c cs ih =>
    obtain ⟨hm,hq⟩ := hg c (by simp)
    have ht : weakLowGood cs := by intro x hx; exact hg x (by simp [hx])
    by_cases h0 : c.p=0
    · rw [carrySegs,ite_eq_left h0,ih (b+c.q) (by omega) ht,repAdd]
      simp [GeneralDrain.nearWord,rowWord,lowStep,hm,h0,rep,List.append_assoc]
    · rw [carrySegs,ite_eq_right h0]
      change segOutput (b-2,c.p-1)++outputs (carrySegs c.q cs p)=_
      rw [ih c.q hq ht]
      simp [segOutput,GeneralDrain.nearWord,rowWord,lowStep,h0,show b-2+2=b by omega,List.append_assoc]

/-- A carry through unit P rows produces literal zero-P marked barriers.
    Unmarked Q-only ghosts remain transparent. -/
theorem weakCarryGhosts (a b : Nat) (cs : List Row) (c : Row) (U : List Bool)
    (hb : 2≤b) (hp : 1≤c.p) (hm : c.mark=true) (hg : weakLowGood cs) :
    ∃ n, 1≤n ∧ run0 table n
      (frontier (rep P a++rep Q b++GeneralDrain.nearWord cs++rowWord c++U)) =
      some (frontier (rep P (a+2)++rep Q (b+1)++GeneralDrain.nearWord (cs.map lowStep)++rowWord (termStep c)++U)) := by
  let ss := carrySegs b cs c.p
  let V := rep Q c.q++U
  let W := rep Q b++GeneralDrain.nearWord (cs.map lowStep)++rep P (c.p-1)++Q++V
  have h1 := evenReturn a ss V
  rw [show inputs ss=rep Q b++GeneralDrain.nearWord cs++rep P c.p from weakCarryInput b cs c.p hb hp hg,
      show outputs ss=Z++rep Q b++GeneralDrain.nearWord (cs.map lowStep)++rep P (c.p-1) from weakCarryOutput b cs c.p hb hg] at h1
  have h1' : run0 table (4*a+costs ss+6)
      (frontier (rep P a++rep Q b++GeneralDrain.nearWord cs++rowWord c++U)) =
      some (frontier (rep P (a+1)++Z++W)) := by
    simpa [W,V,rowWord,hm,List.append_assoc] using h1
  have h2 := evenReturn (a+1) [] W
  have h2' : run0 table (4*(a+1)+6) (frontier (rep P (a+1)++Z++W)) =
      some (frontier (rep P (a+2)++rep Q (b+1)++GeneralDrain.nearWord (cs.map lowStep)++rowWord (termStep c)++U)) := by
    simpa [W,V,inputs,outputs,costs,rep,termStep,rowWord,List.append_assoc] using h2
  exact ⟨_,by omega,join0 h1' h2'⟩

open F421SaturatedCarryPlan (well wellRow safe safeRow borrows maxSafe maximal_endpoint)

theorem nearestMarked (cs : List Row) :
    (∀ c∈cs,c.mark=false) ∨ ∃ ls c us, cs=ls++c::us ∧ c.mark=true ∧ ∀ x∈ls,x.mark=false := by
  induction cs with
  | nil => left; simp
  | cons c cs ih =>
    cases hm : c.mark
    · rcases ih with h|⟨ls,d,us,he,hd,hls⟩
      · left; intro x hx; rcases List.mem_cons.mp hx with rfl|hx
        · exact hm
        · exact h x hx
      · right; refine ⟨c::ls,d,us,by simp [he],hd,?_⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl|hx
        · exact hm
        · exact hls x hx
    · right; exact ⟨[],c,cs,rfl,hm,by simp⟩

/-- If no next regular decrement is admissible, either every mark is clear
    or the next terminal carry passes through an unmarked unit P-run. -/
theorem obstruction (cs : List Row) (hw : well cs) (hn : ¬safe 1 cs) :
    (∀ c∈cs, c.mark=false) ∨
      ∃ ls c us, cs=ls++c::us ∧ c.mark=true ∧ 1≤c.p ∧ weakLowGood ls ∧
        ∃ x∈ls, x.p=1 := by
  induction cs with
  | nil => exact Or.inl (by simp)
  | cons c cs ih =>
    have hc := hw c (by simp)
    have ht : well cs := fun x hx => hw x (by simp [hx])
    by_cases hm : c.mark=true
    · have hs : safeRow 1 c := by
        refine ⟨hc.1,hc.2,?_⟩
        intro hp
        have h := hc.2 hm
        simp [bit,hm,show c.p=1 by omega]
      have hb : borrows 1 c=0 := by
        have h := hc.2 hm
        simp [F421SaturatedCarryPlan.borrows,F421SaturatedCarryPlan.hits,
          F421SaturatedCarryPlan.visits,bit,hm,Nat.min_eq_left h]
      exfalso
      apply hn
      exact ⟨hs,hb ▸ (F421SaturatedCarryPlan.safe_zero_iff cs).2 ht⟩
    · have hm' : c.mark=false := by cases h : c.mark <;> simp_all
      have hb : borrows 1 c=1 := by
        unfold F421SaturatedCarryPlan.borrows F421SaturatedCarryPlan.hits F421SaturatedCarryPlan.visits
        simp [bit,hm']; omega
      by_cases hunit : c.p=1
      · rcases nearestMarked cs with hall|⟨ls,d,us,he',hd,hls⟩
        · left; intro x hx; rcases List.mem_cons.mp hx with rfl|hx
          · exact hm'
          · exact hall x hx
        · have hp := (ht d (by rw [he']; simp)).2 hd
          right
          refine ⟨c::ls,d,us,by simp [he'],hd,hp,?_,c,by simp,hunit⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ⟨hm',hc.1⟩
          · exact ⟨hls x hx,(ht x (by rw [he']; simp [hx])).1⟩
      · have hs : safeRow 1 c := by
          refine ⟨hc.1,hc.2,?_⟩
          intro hp
          simp [bit,hm',show c.p=0 by omega]
        have hnt : ¬safe 1 cs := fun h => hn ⟨hs,by simpa [hb] using h⟩
        rcases ih ht hnt with h|⟨ls,d,us,he,hd,hp,hls,x,hx,hpx⟩
        · left; intro x hx; rcases List.mem_cons.mp hx with rfl|hx
          · exact hm'
          · exact h x hx
        · right; refine ⟨c::ls,d,us,by simp [he],hd,hp,?_,x,by simp [hx],hpx⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ⟨hm',hc.1⟩
          · exact hls x hx

/-- Execute the maximal regular carry block, then either reach a clear list
    or execute the exceptional carry that creates the first zero-marked run.
    This theorem is independent of the untouched farther tape. -/
theorem maximalCarryBoundary (a b : Nat) (cs : List Row) (U : List Bool)
    (hb : 2≤b) (hw : well cs) :
    let k := maxSafe cs
    let ds := F421SaturatedCarryPlan.finish k cs
    ( (∀ c∈ds,c.mark=false) ∧
      ∃ n,k≤n ∧ run0 table n
        (frontier (rep P a++rep Q b++GeneralDrain.nearWord cs++U)) =
        some (frontier (rep P (a+2*k)++rep Q (b+k)++GeneralDrain.nearWord ds++U)) ) ∨
    ( ∃ es n,k+1≤n ∧ (∃ c∈es,c.p=0 ∧ c.mark=true) ∧
      run0 table n (frontier (rep P a++rep Q b++GeneralDrain.nearWord cs++U)) =
        some (frontier (rep P (a+2*k+2)++rep Q (b+k+1)++GeneralDrain.nearWord es++U)) ) := by
  dsimp only
  let k := maxSafe cs
  let ds := F421SaturatedCarryPlan.finish k cs
  obtain ⟨n,hn,hr⟩ := saturatedCarry k a b cs U hb (F421SaturatedCarryPlan.safe_max cs hw)
  obtain ⟨hwell,hstop⟩ := maximal_endpoint cs hw
  rcases obstruction ds hwell hstop with h|⟨ls,c,us,he,hm,hp,hls,x,hx,hpx⟩
  · exact Or.inl ⟨h,n,hn,hr⟩
  · obtain ⟨m,hm',hr'⟩ := weakCarryGhosts (a+2*k) (b+k) ls c
      (GeneralDrain.nearWord us++U) (by omega) hp hm hls
    let es := ls.map lowStep++termStep c::us
    have hzero : ∃ z∈es,z.p=0 ∧ z.mark=true := by
      refine ⟨lowStep x,?_,?_⟩
      · simp [es,List.mem_map_of_mem hx]
      · simp [lowStep,hpx]
    have hre : run0 table m (frontier (rep P (a+2*k)++rep Q (b+k)++GeneralDrain.nearWord ds++U)) =
        some (frontier (rep P (a+2*k+2)++rep Q (b+k+1)++GeneralDrain.nearWord es++U)) := by
      rw [he]
      simpa only [es,GeneralDrain.nearAppend,GeneralDrain.nearWord,List.flatMap_append,
        List.flatMap_cons,List.append_assoc] using hr'
    exact Or.inr ⟨es,n+m,by omega,hzero,join0 hr hre⟩

#print axioms weakCarryGhosts
#print axioms maximalCarryBoundary
end BB6Coverage.Agent41F421.SaturatedCarry
