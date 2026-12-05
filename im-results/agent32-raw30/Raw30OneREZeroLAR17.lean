import Raw30OneREZeroLECounter
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneREZeroLAR17
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent32Raw30OneREZeroLE (PE ZE pe_refl pe_cons pe_append pe_zeros ze_refl run_equiv)

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,2⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none

abbrev P : List Bool := [false,true]
abbrev Q : List Bool := [true,false]
abbrev O : List Bool := [false,false]

theorem enter (L R : List Bool) :
    run0 table 6 ⟨5,false::L,false::true::R⟩ =
      some ⟨2,false::true::true::L,R⟩ := rfl
theorem c1 (L R : List Bool) :
    run0 table 2 ⟨2,false::L,true::false::R⟩ =
      some ⟨2,false::true::false::L,R⟩ := rfl
theorem c0 (L R : List Bool) :
    run0 table 5 ⟨2,false::L,false::false::R⟩ =
      some ⟨0,true::true::L,false::R⟩ := rfl
theorem a1 (L R : List Bool) :
    run0 table 1 ⟨0,true::L,R⟩ = some ⟨0,L,true::R⟩ := rfl
theorem a6 (L R : List Bool) :
    run0 table 6 ⟨0,true::true::false::L,R⟩ =
      some ⟨0,true::L,false::false::R⟩ := rfl
theorem a7 (L R : List Bool) :
    run0 table 7 ⟨0,true::true::true::false::L,R⟩ =
      some ⟨0,true::L,false::false::true::R⟩ := rfl
theorem exitCarry (L R : List Bool) :
    run0 table 3 ⟨0,true::false::L,false::R⟩ =
      some ⟨5,false::false::true::L,R⟩ := rfl
theorem f2 (L R : List Bool) :
    run0 table 2 ⟨5,false::L,false::false::R⟩ =
      some ⟨5,false::false::false::L,R⟩ := rfl

theorem cSweep (k : Nat) (L R : List Bool) :
    run0 table (2*k) ⟨2,false::L,rep Q k ++ R⟩ =
      some ⟨2,false::(rep Q k ++ L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have H := join0 (c1 L (rep Q k ++ R)) (ih (Q ++ L))
    rw [← List.append_assoc,rep_snoc] at H
    simpa [rep,show 2*(k+1)=2+2*k by omega] using H

theorem aSweep (k : Nat) (L R : List Bool) :
    run0 table (6*k) ⟨0,true::(rep Q k ++ L),R⟩ =
      some ⟨0,true::L,rep O k ++ R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have H := join0 (a6 (rep Q k ++ L) R) (ih (O ++ R))
    rw [← List.append_assoc,rep_snoc] at H
    simpa [rep,show 6*(k+1)=6+6*k by omega] using H

theorem fSweep (k : Nat) (L R : List Bool) :
    run0 table (2*k) ⟨5,false::L,rep O k ++ R⟩ =
      some ⟨5,false::(rep O k ++ L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have H := join0 (f2 L (rep O k ++ R)) (ih (O ++ L))
    rw [← List.append_assoc,rep_snoc] at H
    simpa [rep,show 2*(k+1)=2+2*k by omega] using H

theorem rotate (k : Nat) (U : List Bool) :
    rep P k ++ false::false::U = false::(rep Q k ++ false::U) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,List.append_assoc]
    rw [ih]
    rfl

theorem epoch (k : Nat) (U V : List Bool) :
    run0 table (22+16*k)
      ⟨5,false::(rep P k ++ false::false::U),false::true::(rep Q k ++ false::false::V)⟩ =
    some ⟨5,false::(rep O k ++ false::true::U),false::true::(rep O k ++ true::false::V)⟩ := by
  let L := rep P k ++ false::false::U
  have H1 := enter L (rep Q k ++ false::false::V)
  have H2 := cSweep k (true::true::L) (false::false::V)
  have H3 := c0 (rep Q k ++ true::true::L) V
  have H4 := a1 (true::(rep Q k ++ true::true::L)) (false::V)
  have H5 := aSweep k (true::true::L) (true::false::V)
  have H6 := a7 (rep Q k ++ false::U) (rep O k ++ true::false::V)
  have H7 := aSweep k (false::U) (false::false::true::(rep O k ++ true::false::V))
  have H56 : true::true::true::L = true::true::true::false::(rep Q k ++ false::U) := by
    dsimp [L]
    rw [rotate]
  have H := join0 (join0 (join0 (join0 H1 H2) H3) H4) H5
  rw [H56] at H
  have H := join0 (join0 H H6) H7
  have HE : rep O k ++ false::false::true::(rep O k ++ true::false::V) =
      false::(rep O k ++ false::true::(rep O k ++ true::false::V)) := by
    have zcomm (j : Nat) (T : List Bool) :
        rep O j ++ false::T = false::(rep O j ++ T) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        simp only [rep,List.append_assoc]
        rw [ih]
        rfl
    exact zcomm k _
  rw [HE] at H
  have H8 := exitCarry U (rep O k ++ false::true::(rep O k ++ true::false::V))
  have H9 := fSweep k (false::true::U) (false::true::(rep O k ++ true::false::V))
  have HH := join0 (join0 H H8) H9
  rw [show 22+16*k = 6+2*k+5+1+6*k+7+6*k+3+2*k by omega]
  exact HH

def encL : List Bool → List Bool
  | [] => []
  | b::bs => false::b::encL bs
def encR : List Bool → List Bool
  | [] => []
  | b::bs => b::false::encR bs

def counter (bs : List Bool) : Z0 :=
  ⟨5,false::encL bs,false::true::encR bs⟩

theorem encL_app (a b : List Bool) : encL (a++b) = encL a ++ encL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [encL,ih]
theorem encR_app (a b : List Bool) : encR (a++b) = encR a ++ encR b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [encR,ih]
theorem encL_rep (b : Bool) (k : Nat) :
    encL (List.replicate k b) = rep [false,b] k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [encL,rep,ih]
theorem encR_rep (b : Bool) (k : Nat) :
    encR (List.replicate k b) = rep [b,false] k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [encR,rep,ih]

theorem splitFirstZero (bs : List Bool) :
    ∃ k tail, bs ++ [false] = List.replicate k true ++ false::tail := by
  induction bs with
  | nil => exact ⟨0,[],rfl⟩
  | cons b bs ih =>
    cases b with
    | false => exact ⟨0,bs++[false],rfl⟩
    | true =>
      obtain ⟨k,tail,h⟩ := ih
      exact ⟨k+1,tail,by simp [List.replicate_succ,h]⟩

theorem padded (bs : List Bool) : ZE (counter (bs++[false])) (counter bs) := by
  refine ⟨rfl,?_,?_⟩
  · apply pe_cons
    rw [encL_app,← List.append_nil (encL bs)]
    exact pe_append _ (pe_zeros 2)
  · apply pe_cons
    apply pe_cons
    rw [encR_app,← List.append_nil (encR bs)]
    exact pe_append _ (pe_zeros 2)

theorem counter_next (bs : List Bool) :
    ∃ t bs' z', 0<t ∧ run0 table t (counter bs) = some z' ∧ ZE (counter bs') z' := by
  obtain ⟨k,tail,h⟩ := splitFirstZero bs
  let bs' := List.replicate k false ++ true::tail
  have H : run0 table (22+16*k) (counter (bs++[false])) = some (counter bs') := by
    rw [h]
    simpa [counter,bs',encL_app,encR_app,encL_rep,encR_rep,encL,encR] using
      epoch k (encL tail) (encR tail)
  obtain ⟨z',hz',he⟩ := run_equiv table (22+16*k) (padded bs) H
  exact ⟨_,bs',z',by omega,hz',he⟩

def Good (z : Z0) : Prop := ∃ bs, ZE (counter bs) z
theorem next {z : Z0} (hg : Good z) :
    ∃ t z', 0<t ∧ run0 table t z = some z' ∧ Good z' := by
  obtain ⟨bs,hb⟩ := hg
  obtain ⟨t,bs',w,ht,hr,hw⟩ := counter_next bs
  obtain ⟨z',hz',he⟩ := run_equiv table t hb hr
  exact ⟨t,z',ht,hz',bs',BB6.Agent32Raw30OneREZeroLE.ze_trans hw he⟩

theorem seed : run0 table 18 ⟨0,[],[]⟩ = some (counter [true]) := rfl
theorem prefixes (n : Nat) :
    ∃ t z, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some z ∧ Good z := by
  induction n with
  | zero => exact ⟨18,_,by omega,seed,[true],ze_refl _⟩
  | succ n ih =>
    obtain ⟨t,z,ht,hr,hg⟩ := ih
    obtain ⟨s,z',hs,hr',hg'⟩ := next hg
    exact ⟨t+s,z',by omega,join0 hr hr',hg'⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro a
  obtain ⟨t,z,ha,hr,_⟩ := prefixes a
  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map project = some z :=
    (run_project table t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun table t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some w =>
    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start w h
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms epoch
#print axioms never
end BB6.Agent32Raw30OneREZeroLAR17
