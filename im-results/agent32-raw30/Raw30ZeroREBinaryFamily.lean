import Agent46AutoPump
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREBinaryFamily
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6Coverage.Agent31Pump.Auto (rep_add)

inductive V where
  | ld158 | ld159 | ld170 | ld173 | ld190
  | le45 | le47 | le48 | le49

def isLE : V → Bool
  | .le45 | .le47 | .le48 | .le49 => true
  | _ => false

def table (v : V) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with
    | .ld158 => some (some ⟨true,false,2⟩)
    | .ld159 | .le45 => some (some ⟨true,true,3⟩)
    | .ld170 | .le47 => some (some ⟨false,false,1⟩)
    | _ => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨true,false,if isLE v then 4 else 3⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => match v with
    | .ld158 | .ld159 | .le45 => some (some ⟨false,false,0⟩)
    | .ld170 | .le47 => some (some ⟨true,false,0⟩)
    | .ld173 | .le48 => some (some ⟨true,false,1⟩)
    | .ld190 | .le49 => some (some ⟨false,false,3⟩)
  | _,_ => none

def O (n : Nat) := rep [true] n
def Zeros (n : Nat) := rep [false] n
def C (n : Nat) (W : List Bool) : Z0 :=
  ⟨5,[true,true,false,true,true],Zeros n ++ true::true::W⟩

def inc : List Bool → List Bool
  | [] => [true]
  | false::W => true::W
  | true::W => false::inc W

def carryCost : List Bool → Nat
  | [] => 2
  | false::_ => 2
  | true::W => 1+carryCost W+1

/-- D traverses the leading ones of an arbitrary finite binary word;
    B restores the head and converts the carry region to zeros. -/
theorem carry (v : V) (W L : List Bool) :
    run0 (table v) (carryCost W) ⟨3,true::L,W⟩ =
      some ⟨1,true::L,inc W⟩ := by
  induction W generalizing L with
  | nil => rfl
  | cons b W ih =>
    cases b
    · rfl
    · have a : run0 (table v) 1 ⟨3,true::L,true::W⟩ =
          some ⟨3,true::true::L,W⟩ := rfl
      have c : run0 (table v) 1 ⟨1,true::true::L,inc W⟩ =
          some ⟨1,true::L,false::inc W⟩ := rfl
      exact join0 (join0 a (ih (true::L))) c

theorem rep_comm (b : Bool) (n k : Nat) :
    rep [b] n ++ rep [b] k = rep [b] k ++ rep [b] n := by
  rw [rep_add,rep_add,Nat.add_comm]

def preCost : V → Nat
  | .ld158 => 6
  | .ld159 | .ld190 | .le45 | .le49 => 4
  | _ => 2

theorem pre (v : V) (R : List Bool) :
    run0 (table v) (preCost v) ⟨5,[true,true,false,true,true],R⟩ =
      some ⟨1,[false,true,true],false::true::R⟩ := by
  cases v <;> rfl

theorem rightZeros (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (5*n)
      ⟨1,[false,true,true],false::true::(Zeros n ++ R)⟩ =
    some ⟨1,false::true::true::O n,false::true::R⟩ := by
  have H := sweepR (table v) 1 [false] [false,true] [false] [true] 5
    (by intro L R; rfl) n [true,true] R
  have h : O n ++ [true,true] = true::true::O n := rep_comm true n 2
  simpa only [O,Zeros,List.singleton_append,List.cons_append,List.nil_append,
    List.append_assoc,show rep [true] n ++ [true,true] = true::true::rep [true] n from h] using H

theorem leftOnes (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨1,O n++L,R⟩ = some ⟨1,L,Zeros n++R⟩ := by
  simpa only [O,Zeros,List.nil_append,Nat.one_mul] using
    sweepL (table v) 1 [] [] [true] [false] 1 (by intro L R; rfl) n L R

def coreCost (v : V) (n : Nat) (W : List Bool) :=
  preCost v+5*n+2+2+carryCost W+3

theorem core (v : V) (n : Nat) (W : List Bool) :
    run0 (table v) (coreCost v n W) (C n W) =
      some ⟨1,false::true::true::true::O n,false::false::false::inc W⟩ := by
  have a := pre v (Zeros n ++ true::true::W)
  have b := rightZeros v n (true::true::W)
  have c : run0 (table v) 2
      ⟨1,false::true::true::O n,false::true::true::true::W⟩ =
      some ⟨3,true::false::true::true::true::O n,true::true::W⟩ := rfl
  have d : run0 (table v) 2
      ⟨3,true::false::true::true::true::O n,true::true::W⟩ =
      some ⟨3,true::true::true::false::true::true::true::O n,W⟩ := rfl
  have e := carry v W (true::true::false::true::true::true::O n)
  have f : run0 (table v) 3
      ⟨1,true::true::true::false::true::true::true::O n,inc W⟩ =
      some ⟨1,false::true::true::true::O n,false::false::false::inc W⟩ := rfl
  exact join0 (join0 (join0 (join0 (join0 a b) c) d) e) f

theorem stageLD (v : V) (hv : isLE v = false) (L W : List Bool) :
    run0 (table v) 7 ⟨1,false::true::true::true::L,false::false::false::W⟩ =
      some ⟨1,true::true::true::true::true::L,true::true::W⟩ := by
  cases v <;> simp [isLE] at hv <;> rfl

theorem tailLD (v : V) (hv : isLE v = false) (R : List Bool) :
    run0 (table v) 20 ⟨1,[true,true,true,true,true],R⟩ =
      some ⟨5,[true,true,false,true,true],false::false::R⟩ := by
  cases v <;> simp [isLE] at hv <;> rfl

theorem stageLE (v : V) (hv : isLE v = true) (L W : List Bool) :
    run0 (table v) 8 ⟨1,false::true::true::true::L,false::false::false::W⟩ =
      some ⟨5,true::true::true::true::true::true::L,true::W⟩ := by
  cases v <;> simp [isLE] at hv <;> rfl

def postCost : V → Nat
  | .le45 | .le49 => 4
  | _ => 2

theorem post (v : V) (hv : isLE v = true) (L W : List Bool) :
    run0 (table v) (postCost v) ⟨5,true::true::L,true::W⟩ =
      some ⟨1,L,false::true::true::W⟩ := by
  cases v <;> simp [isLE] at hv <;> rfl

theorem tailLE (v : V) (hv : isLE v = true) (R : List Bool) :
    run0 (table v) 12 ⟨1,[true,true,true,true],false::R⟩ =
      some ⟨5,[true,true,true],true::false::false::R⟩ := by
  cases v <;> simp [isLE] at hv <;> rfl

theorem finalLE (v : V) (hv : isLE v = true) (R : List Bool) :
    run0 (table v) 7 ⟨1,[true],false::true::true::R⟩ =
      some ⟨5,[true,true,false,true,true],R⟩ := by
  cases v <;> simp [isLE] at hv <;> rfl

theorem zeros_two (n : Nat) : Zeros (n+2) = false::false::Zeros n := by
  rw [show n+2=2+n by omega]
  exact (rep_add [false] 2 n).symm

theorem growthLD (v : V) (hv : isLE v = false) (n : Nat) (W : List Bool) :
    run0 (table v) (coreCost v n W+7+n+20) (C n W) =
      some (C (n+2) (inc W)) := by
  have a := core v n W
  have b := stageLD v hv (O n) (inc W)
  have c := leftOnes v n [true,true,true,true,true] (true::true::inc W)
  have hc : O n ++ [true,true,true,true,true] =
      true::true::true::true::true::O n := rep_comm true n 5
  rw [hc] at c
  have d := tailLD v hv (Zeros n ++ true::true::inc W)
  have H := join0 (join0 (join0 a b) c) d
  simpa only [C,zeros_two,List.cons_append] using H

theorem growthLE (v : V) (hv : isLE v = true) (n : Nat) (W : List Bool) :
    run0 (table v) (coreCost v n W+8+postCost v+n+12+postCost v+7) (C n W) =
      some (C (n+2) (inc W)) := by
  have a := core v n W
  have b := stageLE v hv (O n) (inc W)
  have c := post v hv (true::true::true::true::O n) (inc W)
  have d := leftOnes v n [true,true,true,true] (false::true::true::inc W)
  have hd : O n ++ [true,true,true,true] =
      true::true::true::true::O n := rep_comm true n 4
  rw [hd] at d
  have hz : Zeros n ++ [false] = false::Zeros n := rep_comm false n 1
  have hd' : Zeros n ++ false::true::true::inc W =
      false::(Zeros n ++ true::true::inc W) := by
    change Zeros n ++ ([false] ++ true::true::inc W) = _
    rw [← List.append_assoc,hz,List.cons_append,List.nil_append]
  rw [hd'] at d
  have e := tailLE v hv (Zeros n ++ true::true::inc W)
  have f := post v hv [true] (false::false::(Zeros n ++ true::true::inc W))
  have g := finalLE v hv (false::false::(Zeros n ++ true::true::inc W))
  have H := join0 (join0 (join0 (join0 (join0 (join0 a b) c) d) e) f) g
  simpa only [C,zeros_two,List.cons_append] using H

def entry : V → Nat
  | .le45 | .le49 => 34
  | .le47 | .le48 => 30
  | _ => 26

theorem first (v : V) :
    run0 (table v) (entry v) ⟨0,[],[]⟩ = some (C 0 []) := by
  cases v <;> rfl

theorem next (v : V) (n : Nat) (W : List Bool) :
    ∃ t, 0<t ∧ run0 (table v) t (C n W) = some (C (n+2) (inc W)) := by
  cases h : isLE v
  · exact ⟨_,by omega,growthLD v h n W⟩
  · exact ⟨_,by omega,growthLE v h n W⟩

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t n W, k ≤ t ∧ run0 (table v) t ⟨0,[],[]⟩ = some (C n W) := by
    intro k
    induction k with
    | zero => exact ⟨entry v,0,[],by omega,first v⟩
    | succ k ih =>
      obtain ⟨t,n,W,ht,hr⟩ := ih
      obtain ⟨s,hs,hr'⟩ := next v n W
      exact ⟨t+s,n+2,inc W,by omega,join0 hr hr'⟩
  intro n
  obtain ⟨t,k,W,ha,hr⟩ := arbitrary n
  have hz : (zrun (table v) t BB6Coverage.Agent31Pump.start).map project = some (C k W) :=
    (run_project (table v) t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun (table v) t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent32Raw30ZeroREBinaryFamily
