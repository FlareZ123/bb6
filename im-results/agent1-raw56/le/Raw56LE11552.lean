import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE11552
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none
abbrev T := rep [true]
abbrev Z := rep [false]
abbrev P : List Bool := [true,true,false]
abbrev Q : List Bool := [true,true,true,true,true,false]
abbrev E (L R : List Bool) : Z0 := ⟨4,L,R⟩
abbrev C (L : List Bool) : Z0 := ⟨2,L,[]⟩

theorem edge24 (L : List Bool) :
  run0 table 24 (C (false::P++P++L)) = some (E (false::L) (Z 4 ++ T 4)) := by rfl

theorem pop2 (L R : List Bool) :
  run0 table 9 (E (false::P++L) (Z 2 ++ R)) = some (E (false::L) (Z 2 ++ T 3 ++ R)) := by rfl

theorem pop5 (L R : List Bool) :
  run0 table 12 (E (false::Q++L) (Z 2 ++ R)) = some (E (false::L) (Z 5 ++ T 3 ++ R)) := by rfl

theorem pop6 (R : List Bool) :
  run0 table 13 (E (false::T 6) (Z 2 ++ R)) = some (E [] (Z 6 ++ T 3 ++ R)) := by rfl

theorem turn110 (R : List Bool) :
  run0 table 110 (E [] (Z 6 ++ T 3 ++ R)) = some (E (Z 2 ++ T 6) (T 7 ++ R)) := by rfl

theorem scan7 (L R : List Bool) :
  run0 table 7 (E (Z 2 ++ L) (T 3 ++ true::R)) = some (E (Z 2 ++ P ++ L) (true::R)) := by rfl

theorem end4 (L : List Bool) :
  run0 table 4 (E (Z 2 ++ L) [true]) = some (C (false::P++L)) := by rfl

theorem commit21 (L R : List Bool) :
  run0 table 21 (E (Z 2 ++ P ++ L) (true::Z 2 ++ T 4 ++ R)) = some (E (Z 2 ++ Q ++ L) (T 4 ++ R)) := by rfl

theorem rewind28 (L R : List Bool) :
  run0 table 28 (E (Z 2 ++ P ++ L) (true::Z 3 ++ R)) = some (E (false::L) (Z 4 ++ T 4 ++ R)) := by rfl


theorem rep_add (w : List Bool) (a b : Nat) : rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem scanMany (n : Nat) (L R : List Bool) :
    run0 table (7*n) (E (Z 2 ++ L) (T (3*n) ++ true::R)) =
    some (E (Z 2 ++ rep P n ++ L) (true::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have he : T (3*n) ++ true::R = true :: (T (3*n) ++ R) := by
      change rep [true] (3*n) ++ ([true] ++ R) = true :: (rep [true] (3*n) ++ R)
      rw [← List.append_assoc,rep_snoc]; rfl
    have h := scan7 L (T (3*n) ++ R)
    rw [← he] at h
    have h2 := ih (P++L)
    have h3 := join0 h h2
    rw [show 7+7*n=7*(n+1) by omega] at h3
    have hL : rep P n ++ P ++ L = rep P (n+1) ++ L := by rw [rep_snoc]; rfl
    have hR : T (3*(n+1)) = T 3 ++ T (3*n) := by
      change rep [true] (3*(n+1)) = rep [true] 3 ++ rep [true] (3*n)
      rw [show 3*(n+1)=3+3*n by omega,rep_add]
    rw [hR]
    simpa only [List.append_assoc,← List.append_assoc (rep P n) P L,hL] using h3

inductive LeftOK : List Bool → Prop where
  | base : LeftOK (T 6)
  | two {L : List Bool} : LeftOK L → LeftOK (P++L)
  | five {L : List Bool} : LeftOK L → LeftOK (Q++L)

theorem LeftOK.push (n : Nat) {L : List Bool} (h : LeftOK L) : LeftOK (rep P n ++ L) := by
  induction n with
  | zero => exact h
  | succ n ih => exact LeftOK.two ih

/-- Each suffix gap records which residue class its following positive
    one-run inhabits. The invariant is intentionally larger than the orbit. -/
inductive RightOK : List Bool → Prop where
  | nil : RightOK []
  | short (k : Nat) {R : List Bool} : RightOK R → RightOK (Z 2 ++ T (3*k+4) ++ R)
  | long (k : Nat) {R : List Bool} : RightOK R → RightOK (Z 3 ++ T (3*k+3) ++ R)

inductive Ready : Z0 → Prop where
  | edge {L : List Bool} : LeftOK L → Ready (C (false::P++P++L))
  | carry (k : Nat) {L R : List Bool} : LeftOK L → RightOK R →
      Ready (E (false::L) (Z 2 ++ T (3*k) ++ R))
  | scan (k : Nat) {L R : List Bool} : LeftOK L → RightOK R →
      Ready (E (Z 2 ++ L) (T (3*k+4) ++ R))

def Adv (s : Z0) : Prop := ∃ n t, 0 < n ∧ run0 table n s = some t ∧ Ready t

theorem scanAdvance (k : Nat) {L R : List Bool} (hl : LeftOK L) (hr : RightOK R) :
    Adv (E (Z 2 ++ L) (T (3*k+4) ++ R)) := by
  let L' := rep P k ++ L
  have hl' : LeftOK L' := hl.push k
  have h := scanMany (k+1) L R
  have he : T (3*(k+1)) ++ true::R = T (3*k+4) ++ R := by
    change rep [true] (3*(k+1)) ++ ([true] ++ R) = rep [true] (3*k+4) ++ R
    rw [show 3*k+4=3*(k+1)+1 by omega,rep_add]
    simp only [List.append_assoc]; rfl
  rw [he] at h
  have hs : run0 table (7*(k+1)) (E (Z 2 ++ L) (T (3*k+4) ++ R)) =
      some (E (Z 2 ++ P ++ L') (true::R)) := by
    simpa only [L',rep,List.append_assoc] using h
  cases hr with
  | nil =>
    exact ⟨_,_,by omega,join0 hs (end4 (P++L')),Ready.edge hl'⟩
  | @short j R hr =>
    have hj : T (3*j+4) = T 4 ++ T (3*j) := by
      change rep [true] (3*j+4) = rep [true] 4 ++ rep [true] (3*j)
      rw [show 3*j+4=4+3*j by omega,rep_add]
    have ht := commit21 L' (T (3*j) ++ R)
    have ht' : run0 table 21 (E (Z 2 ++ P ++ L') (true::(Z 2 ++ T (3*j+4) ++ R))) =
        some (E (Z 2 ++ Q ++ L') (T (3*j+4) ++ R)) := by
      rw [hj]; simpa only [List.append_assoc,List.cons_append] using ht
    exact ⟨_,_,by omega,join0 hs ht',Ready.scan j (.five hl') hr⟩
  | @long j R hr =>
    have ht := rewind28 L' (T (3*j+3) ++ R)
    have ht' : run0 table 28 (E (Z 2 ++ P ++ L') (true::(Z 3 ++ T (3*j+3) ++ R))) =
        some (E (false::L') (Z 2 ++ T (3*0) ++ (Z 2 ++ T (3*(j+1)+4) ++ R))) := by
      have hj : T (3*(j+1)+4) = T 4 ++ T (3*j+3) := by
        change rep [true] (3*(j+1)+4) = rep [true] 4 ++ rep [true] (3*j+3)
        rw [show 3*(j+1)+4=4+(3*j+3) by omega,rep_add]
      rw [hj]
      simpa only [T,show 3*0=0 by rfl,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using ht
    exact ⟨_,_,by omega,join0 hs ht',Ready.carry 0 hl' (.short (j+1) hr)⟩

theorem progress {s : Z0} (h : Ready s) : Adv s := by
  cases h with
  | @edge L hl =>
    exact ⟨24,_,by decide,edge24 L,Ready.carry 0 hl (.short 0 .nil)⟩
  | @carry k L R hl hr =>
    cases hl with
    | base =>
      have h1 := pop6 (T (3*k) ++ R)
      have h2 := turn110 (T (3*k) ++ R)
      have h := join0 h1 h2
      have he : T (3*(k+1)+4) = T 7 ++ T (3*k) := by
        change rep [true] (3*(k+1)+4) = rep [true] 7 ++ rep [true] (3*k)
        rw [show 3*(k+1)+4=7+3*k by omega,rep_add]
      refine ⟨123,_,by decide,?_,Ready.scan (k+1) .base hr⟩
      rw [he]; simpa only [List.append_assoc,List.cons_append] using h
    | @two L hl =>
      have h := pop2 L (T (3*k) ++ R)
      have he : T (3*(k+1)) = T 3 ++ T (3*k) := by
        change rep [true] (3*(k+1)) = rep [true] 3 ++ rep [true] (3*k)
        rw [show 3*(k+1)=3+3*k by omega,rep_add]
      refine ⟨9,_,by decide,?_,Ready.carry (k+1) hl hr⟩
      rw [he]; simpa only [List.append_assoc,List.cons_append] using h
    | @five L hl =>
      have h := pop5 L (T (3*k) ++ R)
      have he : T (3*k+3) = T 3 ++ T (3*k) := by
        change rep [true] (3*k+3) = rep [true] 3 ++ rep [true] (3*k)
        rw [show 3*k+3=3+3*k by omega,rep_add]
      refine ⟨12,_,by decide,?_,Ready.carry 0 hl (.long k hr)⟩
      rw [he]; simpa only [T,show 3*0=0 by rfl,rep,List.nil_append,List.append_assoc,List.cons_append] using h
  | scan k hl hr => exact scanAdvance k hl hr

def first : Z0 := C (false::P++P++P++P++Q++Q++P++T 6)
theorem entry : run0 table 635 ⟨0,[],[]⟩ = some first := by decide
theorem firstReady : Ready first := Ready.edge (.two (.two (.five (.five (.two .base)))))

theorem arbitraryLive (n : Nat) : ∃ t s, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some s ∧ Ready s := by
  induction n with
  | zero => exact ⟨635,first,by decide,entry,firstReady⟩
  | succ n ih =>
    obtain ⟨t,s,ht,hs,hr⟩ := ih
    obtain ⟨d,s',hd,hs',hr'⟩ := progress hr
    exact ⟨t+d,s',by omega,join0 hs hs',hr'⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,s,ht,hr,_⟩ := arbitraryLive n
  have hz : (zrun table t start).map project = some s := (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms scanMany
#print axioms scanAdvance
#print axioms progress
#print axioms never
end BB6.Agent11Raw56.LE11552
