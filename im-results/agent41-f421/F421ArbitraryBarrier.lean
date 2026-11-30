import F421SaturatedBoundary
import F421Odd

namespace BB6Coverage.Agent41F421.SaturatedCarry
open BB6Coverage Agent31Pump Regular F421DrainPlan GeneralDrain

/-- Parse an arbitrary unmarked prefix, merging Q-only ghost rows. The final
Q run is the input of the odd-D bridge, not a fictitious regular segment. -/
def clearPlan (b : Nat) : List Row → List Seg × Nat
  | [] => ([],b)
  | c::cs => if c.p=0 then clearPlan (b+c.q) cs
      else let (ss,q) := clearPlan c.q cs
           ((b-2,c.p-1)::ss,q)

theorem clearPlan_word (b : Nat) (cs : List Row) (hb : 2≤b) (hg : weakLowGood cs) :
    2≤(clearPlan b cs).2 ∧
    inputs (clearPlan b cs).1++rep Q (clearPlan b cs).2=rep Q b++GeneralDrain.nearWord cs := by
  induction cs generalizing b with
  | nil => simp [clearPlan,inputs,GeneralDrain.nearWord,hb]
  | cons c cs ih =>
    obtain ⟨hm,hq⟩ := hg c (by simp)
    have ht : weakLowGood cs := fun x hx => hg x (by simp [hx])
    by_cases hp : c.p=0
    · have h := ih (b+c.q) (by omega) ht
      rw [clearPlan,ite_eq_left hp]
      refine ⟨h.1,?_⟩
      rw [h.2,repAdd]
      simp [GeneralDrain.nearWord,rowWord,hm,hp,rep,List.append_assoc]
    · have h := ih c.q hq ht
      rcases he : clearPlan c.q cs with ⟨ss,q⟩
      rw [he] at h
      rw [clearPlan,ite_eq_right hp,he]
      refine ⟨h.1,?_⟩
      change (segInput (b-2,c.p-1)++inputs ss)++rep Q q=_
      rw [List.append_assoc,h.2]
      simp [segInput,GeneralDrain.nearWord,rowWord,hm,show b-2+2=b by omega,show c.p-1+1=c.p by omega,List.append_assoc]

/-- Exact arbitrary-width odd crossing, with no assumptions on the suffix.
This generalizes the earlier two- and three-row zeroBarrierReturn lemmas. -/
theorem zeroBarrierSegments (a q r : Nat) (ss : List Seg) (U : List Bool)
    (hq : 1≤q) (hr : 1≤r) :
    run0 table (8*a+oddCosts ss+4*q+13)
      (frontier (rep P a++inputs ss++rep Q q++Z++rep Q r++U)) =
      some (frontier (P++rep Q (a+1)++oddOutputs ss++rep P q++E++rep Q (r-1)++U)) := by
  have h := principalOddD a ss (q-1) [] ([true]++rep Q (r-1)++U)
  have hZ : [false]++Z++[true]=Z++Q := rfl
  have hQ : Q++rep Q (r-1)=rep Q r := by
    change rep Q 1++rep Q (r-1)=rep Q r
    rw [←repAdd,show 1+(r-1)=r by omega]
  have hE : Q++[true]=E := rfl
  have hin : [false]++Z++([true]++rep Q (r-1)++U)=Z++rep Q r++U := by
    calc
      _ = ([false]++Z++[true])++rep Q (r-1)++U := by simp only [List.append_assoc]
      _ = Z++rep Q r++U := by rw [hZ,List.append_assoc Z Q,hQ]
  have hout : Q++([true]++rep Q (r-1)++U)=E++rep Q (r-1)++U := by
    calc
      _ = (Q++[true])++rep Q (r-1)++U := by simp only [List.append_assoc]
      _ = _ := by rw [hE]
  rw [show q-1+1=q by omega] at h
  simp only [twistInputs,outputs,costs,List.flatMap_nil,List.map_nil,List.sum_nil,
    List.append_nil,Nat.add_zero,List.append_assoc] at h
  simp only [List.append_assoc] at hin hout ⊢
  rw [hin,hout] at h
  exact h

/-- The exact odd frame following a clear-prefix barrier crossing. -/
def crossedWord (a b r : Nat) (cs : List Row) (U : List Bool) : List Bool :=
  let (ss,q) := clearPlan b cs
  P++rep Q (a+1)++oddOutputs ss++rep P q++E++rep Q (r-1)++U

theorem zeroBarrierClear (a b r : Nat) (cs : List Row) (U : List Bool)
    (hb : 2≤b) (hr : 1≤r) (hg : weakLowGood cs) :
    run0 table (8*a+oddCosts (clearPlan b cs).1+4*(clearPlan b cs).2+13)
      (frontier (rep P a++rep Q b++GeneralDrain.nearWord cs++Z++rep Q r++U)) =
      some (frontier (crossedWord a b r cs U)) := by
  have hw := clearPlan_word b cs hb hg
  rcases he : clearPlan b cs with ⟨ss,q⟩
  rw [he] at hw
  have hin : rep P a++inputs ss++rep Q q++Z++rep Q r++U =
      rep P a++rep Q b++GeneralDrain.nearWord cs++Z++rep Q r++U := by
    simpa only [List.append_assoc] using
      congrArg (fun w => rep P a++w++Z++rep Q r++U) hw.2
  have h := zeroBarrierSegments a q r ss U (by have := hw.1; omega) hr
  rw [hin] at h
  simpa [crossedWord,he] using h

open F421SaturatedCarryPlan (well wellRow maxSafe maximal_endpoint)

theorem saturatedFinishLength (k : Nat) (cs : List Row) :
    (F421SaturatedCarryPlan.finish k cs).length=cs.length := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => simp [F421SaturatedCarryPlan.finish,ih]

theorem splitFirstZero (es : List Row)
    (hq : ∀ c∈es,2≤c.q) (hz : ∃ c∈es,c.p=0 ∧ c.mark=true) :
    ∃ ls z us, es=ls++z::us ∧ z.p=0 ∧ z.mark=true ∧ well ls ∧ 2≤z.q := by
  induction es with
  | nil => simp at hz
  | cons c cs ih =>
    by_cases hc : c.p=0 ∧ c.mark=true
    · exact ⟨[],c,cs,rfl,hc.1,hc.2,by simp [well],hq c (by simp)⟩
    · have hzt : ∃ z∈cs,z.p=0 ∧ z.mark=true := by
        obtain ⟨z,hz,hp,hm⟩ := hz
        rcases List.mem_cons.mp hz with rfl|ht
        · exact (hc ⟨hp,hm⟩).elim
        · exact ⟨z,ht,hp,hm⟩
      obtain ⟨ls,z,us,he,hp,hm,hwell,hqz⟩ := ih
        (fun x hx => hq x (by simp [hx])) hzt
      refine ⟨c::ls,z,us,by simp [he],hp,hm,?_,hqz⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · refine ⟨hq c (by simp),?_⟩
        intro hm'
        by_contra h
        exact hc ⟨by omega,hm'⟩
      · exact hwell x ht

/-- A zero-P barrier at any finite distance is eventually crossed. The
opaque suffix after the original barrier is retained verbatim. The output
has the exact odd-frame form of crossedWord, possibly with additional
untouched rows between the newly crossed barrier and the original suffix. -/
theorem reachZeroBarrierAt (N : Nat) (cs : List Row) (a b r : Nat) (U : List Bool)
    (hlen : cs.length=N) (hb : 2≤b) (hr : 2≤r) (hw : well cs) :
    ∃ a' b' r' ds V n, 2≤b' ∧ 2≤r' ∧ weakLowGood ds ∧ ds.length≤N ∧ 1≤n ∧
      run0 table n
        (frontier (rep P a++rep Q b++GeneralDrain.nearWord cs++Z++rep Q r++U)) =
      some (frontier (crossedWord a' b' r' ds (V++U))) := by
  induction N using Nat.strongRecOn generalizing cs a b r U with
  | ind N ih =>
    let k := maxSafe cs
    let ds := F421SaturatedCarryPlan.finish k cs
    let T := Z++rep Q r++U
    obtain ⟨n,hn,hreach⟩ := saturatedCarry k a b cs T hb
      (F421SaturatedCarryPlan.safe_max cs hw)
    obtain ⟨hwell,hstop⟩ := maximal_endpoint cs hw
    change well ds at hwell
    change ¬ F421SaturatedCarryPlan.safe 1 ds at hstop
    have hlenD : ds.length=N := by rw [show ds=F421SaturatedCarryPlan.finish k cs from rfl,saturatedFinishLength,hlen]
    rcases obstruction ds hwell hstop with hall|⟨ls,c,us,he,hm,hp,hls,x,hx,hpx⟩
    · have hg : weakLowGood ds := fun z hz => ⟨hall z hz,(hwell z hz).1⟩
      have hz := zeroBarrierClear (a+2*k) (b+k) r ds U (by omega) (by omega) hg
      have hreach' : run0 table n
          (frontier (rep P a++rep Q b++GeneralDrain.nearWord cs++Z++rep Q r++U)) =
          some (frontier (rep P (a+2*k)++rep Q (b+k)++GeneralDrain.nearWord ds++Z++rep Q r++U)) := by
        simpa [T,ds,List.append_assoc] using hreach
      refine ⟨a+2*k,b+k,r,ds,[],_,by omega,hr,hg,by omega,by omega,?_⟩
      simpa only [List.nil_append] using join0 hreach' hz
    · obtain ⟨m,hmn,hmreach⟩ := weakCarryGhosts (a+2*k) (b+k) ls c
        (GeneralDrain.nearWord us++T) (by omega) hp hm hls
      let es := ls.map lowStep++termStep c::us
      have hreach2 : run0 table m
          (frontier (rep P (a+2*k)++rep Q (b+k)++GeneralDrain.nearWord ds++T)) =
          some (frontier (rep P (a+2*k+2)++rep Q (b+k+1)++GeneralDrain.nearWord es++T)) := by
        rw [he]
        simpa only [es,GeneralDrain.nearAppend,GeneralDrain.nearWord,List.flatMap_append,
          List.flatMap_cons,List.append_assoc] using hmreach
      have hzero : ∃ z∈es,z.p=0 ∧ z.mark=true := by
        refine ⟨lowStep x,?_,?_⟩
        · simp [es,List.mem_map_of_mem hx]
        · simp [lowStep,hpx]
      have hq : ∀ z∈es,2≤z.q := by
        intro z hz
        simp only [es,List.mem_append,List.mem_map,List.mem_cons] at hz
        rcases hz with ⟨y,hy,rfl⟩|rfl|hy
        · have hh := (hls y hy).2
          by_cases h0 : y.p=0 <;> simp [lowStep,h0,hh]
        · have hh := (hwell c (by rw [he]; simp)).1
          change 2≤c.q+1
          omega
        · exact (hwell z (by rw [he]; simp [hy])).1
      have hlenE : es.length=N := by
        rw [he] at hlenD
        simpa [es] using hlenD
      obtain ⟨pre,z,post,hE,hzp,hzm,hpre,hzq⟩ := splitFirstZero es hq hzero
      have hlt : pre.length<N := by
        rw [hE] at hlenE
        simp only [List.length_append,List.length_cons] at hlenE
        omega
      obtain ⟨a',b',r',out,V,t,hb',hr',hg',hlen',ht,hR⟩ :=
        ih pre.length hlt pre (a+2*k+2) (b+k+1) z.q
          (GeneralDrain.nearWord post++T) rfl (by omega) hzq hpre
      have hR' : run0 table t
          (frontier (rep P (a+2*k+2)++rep Q (b+k+1)++GeneralDrain.nearWord es++T)) =
          some (frontier (crossedWord a' b' r' out (V++GeneralDrain.nearWord post++T))) := by
        rw [hE]
        simpa [GeneralDrain.nearAppend,GeneralDrain.nearWord,rowWord,hzp,hzm,rep,List.append_assoc] using hR
      have htotal := join0 (join0 hreach hreach2) hR'
      refine ⟨a',b',r',out,V++GeneralDrain.nearWord post++Z++rep Q r,_,hb',hr',hg',by omega,by omega,?_⟩
      simpa [T,ds,List.append_assoc] using htotal

theorem reachZeroBarrier (cs : List Row) (a b r : Nat) (U : List Bool)
    (hb : 2≤b) (hr : 2≤r) (hw : well cs) :
    ∃ a' b' r' ds V n, 2≤b' ∧ 2≤r' ∧ weakLowGood ds ∧ ds.length≤cs.length ∧ 1≤n ∧
      run0 table n
        (frontier (rep P a++rep Q b++GeneralDrain.nearWord cs++Z++rep Q r++U)) =
      some (frontier (crossedWord a' b' r' ds (V++U))) :=
  reachZeroBarrierAt cs.length cs a b r U rfl hb hr hw

#print axioms zeroBarrierClear
#print axioms reachZeroBarrier

#print axioms clearPlan_word
#print axioms zeroBarrierSegments
end BB6Coverage.Agent41F421.SaturatedCarry
