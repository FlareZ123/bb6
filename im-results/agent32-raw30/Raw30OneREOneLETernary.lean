import SweepPumping
namespace BB6.Agent32Raw30OneREOneLETernary
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,true,if v then 1 else 0⟩)
  | 5,true => some (some ⟨true,false,5⟩)
  | _,_ => none
def ones := rep [true]
def sec (v : Bool) (W : List Bool) : Z0 :=
  ⟨if v then 1 else 0, W.headD false :: [false], W.tail⟩
def cursor (n : Nat) (W : List Bool) : Z0 :=
  ⟨0,W.headD false :: (ones n ++ [false]),W.tail⟩
theorem ones_succ (n : Nat) : ones (n+1) = true :: ones n := rfl
theorem ones_cat (n k : Nat) : ones (n+k) = ones n ++ ones k := by
  induction n with
  | zero => simp [ones,rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega, ones_succ, ih, ones_succ]
    rfl
theorem retF (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (n+1) ⟨5,ones n ++ [false],R⟩ =
      some (sec v (ones n ++ R)) := by
  induction n generalizing R with
  | zero => cases v <;> rfl
  | succ n ih =>
    rw [ones_succ]
    change run0 (table v) (n+1) ⟨5,ones n ++ [false],true::R⟩ =
      some (sec v (true :: (ones n ++ R)))
    have hh := ih (true::R)
    have h : ones n ++ true::R = true::(ones n ++ R) := by
      change ones n ++ ([true] ++ R) = [true] ++ (ones n ++ R)
      rw [← List.append_assoc, show ones n ++ [true] = [true] ++ ones n from rep_snoc [true] n, List.append_assoc]
    rw [h] at hh
    exact hh
theorem skip (v : Bool) (n : Nat) (W : List Bool) :
    run0 (table v) 2 (cursor n (false::true::W)) = some (cursor (n+2) W) := by
  cases v <;> rfl
theorem pair11 (v : Bool) (n : Nat) (W : List Bool) :
    run0 (table v) 2 (cursor n (true::true::W)) =
      some ⟨5,ones (n+1) ++ [false],false::W⟩ := by cases v <;> rfl
theorem pair10 (v : Bool) (n : Nat) (W : List Bool) :
    run0 (table v) 3 (cursor n (true::false::W)) =
      some ⟨5,ones n ++ [false],false::true::W⟩ := by cases v <;> rfl
theorem lone (v : Bool) (n : Nat) :
    run0 (table v) 3 (cursor n [true]) =
      some ⟨5,ones n ++ [false],[false,true]⟩ := by cases v <;> rfl
theorem empty (v : Bool) (n : Nat) :
    run0 (table v) 8 (cursor n []) =
      some ⟨5,ones (n+3) ++ [false],[false,true]⟩ := by cases v <;> rfl

inductive Good : List Bool → Prop
  | nil : Good []
  | one : Good [true]
  | p11 {W} : Good W → Good (true::true::W)
  | p10 {W} : Good W → Good (true::false::W)
  | p01 {W} : Good W → Good (false::true::W)

/-- A positive return from every word in the exact pair language. The
    prefix of ones records the already-scanned pairs; induction handles
    arbitrarily many carries without appealing to a simulation cutoff. -/
theorem advance (v : Bool) (W : List Bool) (h : Good W) (n : Nat) :
    ∃ t W', 0 < t ∧ Good W' ∧
      run0 (table v) t (cursor n W) = some (sec v (ones n ++ W')) := by
  induction h generalizing n with
  | nil =>
    refine ⟨8+(n+3+1),[true,true,true,false,true],by omega,Good.p11 (Good.p10 Good.one),?_⟩
    have H := join0 (empty v n) (retF v (n+3) [false,true])
    rw [ones_cat] at H
    rw [show ones 3 = [true,true,true] from rfl] at H
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using H
  | one =>
    exact ⟨3+(n+1),[false,true],by omega,Good.p01 Good.nil,join0 (lone v n) (retF v n [false,true])⟩
  | @p11 W h ih =>
    refine ⟨2+(n+1+1),_,by omega,Good.p10 h,?_⟩
    have H := join0 (pair11 v n W) (retF v (n+1) (false::W))
    rw [ones_cat] at H
    rw [show ones 1 = [true] from rfl] at H
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using H
  | @p10 W h ih =>
    exact ⟨3+(n+1),_,by omega,Good.p01 h,join0 (pair10 v n W) (retF v n (false::true::W))⟩
  | @p01 W h ih =>
    obtain ⟨t,W',hp,hg,hr⟩ := ih (n+2)
    refine ⟨2+t,true::true::W',by omega,Good.p11 hg,?_⟩
    have H := join0 (skip v n W) hr
    rw [ones_cat] at H
    rw [show ones 2 = [true,true] from rfl] at H
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using H

def family (v : Bool) (W : List Bool) : Z0 :=
  sec v (if v then true::W else W)
theorem nextGood (v : Bool) (W : List Bool) (h : Good W) :
    ∃ t W', 0 < t ∧ Good W' ∧ run0 (table v) t (family v W) = some (family v W') := by
  cases v
  · exact advance false W h 0
  · obtain ⟨t,W',hp,hg,hr⟩ := advance true W h 1
    have h0 : run0 (table true) 1 (family true W) = some (cursor 1 W) := rfl
    exact ⟨1+t,W',by omega,hg,join0 h0 hr⟩
def seedWord (v : Bool) : List Bool := if v then [true,true,false,true] else [true,true,true,false,true]
theorem seed_good (v : Bool) : Good (seedWord v) := by
  cases v
  · exact Good.p11 (Good.p10 Good.one)
  · exact Good.p11 (Good.p01 Good.nil)
theorem seed (v : Bool) : run0 (table v) 12 ⟨0,[],[]⟩ = some (family v (seedWord v)) := by cases v <;> rfl

theorem prefixes (v : Bool) (n : Nat) :
    ∃ t W, n ≤ t ∧ Good W ∧ run0 (table v) t ⟨0,[],[]⟩ = some (family v W) := by
  induction n with
  | zero => exact ⟨12,seedWord v,by omega,seed_good v,seed v⟩
  | succ n ih =>
    obtain ⟨t,W,ht,hg,hr⟩ := ih
    obtain ⟨s,W',hs,hg',hr'⟩ := nextGood v W hg
    exact ⟨t+s,W',by omega,hg',join0 hr hr'⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro a
  obtain ⟨t,W,ha,_,hr⟩ := prefixes v a
  have hz : (zrun (table v) t BB6Coverage.Agent31Pump.start).map project = some (family v W) :=
    (run_project (table v) t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun (table v) t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent32Raw30OneREOneLETernary
