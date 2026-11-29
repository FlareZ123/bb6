import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RC2622
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none
abbrev I : List Bool := [true,true,true]
abbrev Z : List Bool := [false]
def D (b c : Bool) : List Bool := [b,c,true]
inductive Words : List Bool → Prop where
  | end1 : Words []
  | end11 : Words [true]
  | end10 : Words [false]
  | digit (b c : Bool) {R} : Words R → Words (D b c++R)
def home (R : List Bool) : Z0 := ⟨4,Z,true::R⟩
def scan (n : Nat) (R : List Bool) : Z0 := ⟨2,[true]++rep I n++Z,R⟩
theorem entry : run0 table 15 ⟨0,[],[]⟩ = some (home (D false true++[])) := by rfl
theorem beginScan (R : List Bool) : run0 table 1 (home R) = some (scan 0 R) := by rfl
theorem carry (n : Nat) (R : List Bool) : run0 table 3 (scan n (D false false++R)) = some (scan (n+1) R) := by rfl
theorem dec11 (n : Nat) (R : List Bool) :
    run0 table 2 (scan n (D true true++R)) = some ⟨4,[true]++rep I n++Z,[false,true,true]++R⟩ := by rfl
theorem dec10 (n : Nat) (R : List Bool) :
    run0 table 2 (scan n (D true false++R)) = some ⟨4,[true]++rep I n++Z,[false,false,true]++R⟩ := by rfl
theorem dec01 (n : Nat) (R : List Bool) :
    run0 table 7 (scan n (D false true++R)) = some ⟨4,rep I n++Z,[true,true,false,true]++R⟩ := by rfl
theorem decEnd11 (n : Nat) :
    run0 table 2 (scan n [true]) = some ⟨4,[true]++rep I n++Z,[false]⟩ := by rfl
theorem overflow1 (n : Nat) :
    run0 table 9 (scan n []) = some ⟨4,rep I n++Z,[true,false,true,true,true]⟩ := by rfl
theorem overflow10 (n : Nat) :
    run0 table 9 (scan n [false]) = some ⟨4,rep I n++Z,[true,false,true,true,true]⟩ := by rfl
theorem sweepOne (L R : List Bool) :
    run0 table 3 ⟨4,I++L,R⟩ = some ⟨4,L,I++R⟩ := by rfl
theorem addPrefix (n : Nat) {R : List Bool} (h : Words R) : Words (rep I n++R) := by
  induction n with
  | zero => exact h
  | succ n ih => exact Words.digit true true ih
theorem pushOne (L R : List Bool) : run0 table 1 ⟨4,true::L,R⟩ = some ⟨4,L,true::R⟩ := by rfl
theorem repComm (n : Nat) (R : List Bool) : rep I n++true::R = true::(rep I n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.append_assoc,ih]; rfl
theorem drain (n : Nat) (R : List Bool) :
    run0 table (3*n) ⟨4,rep I n++Z,true::R⟩ = some (home (rep I n++R)) := by
  have h := sweepL table 4 [] [] I I 3 (by simpa only [List.nil_append] using sweepOne) n Z (true::R)
  simpa only [List.nil_append,repComm,home] using h
theorem resume (n : Nat) {R : List Bool} (h : Words R) :
    ∃ t S, 0<t ∧ Words S ∧ run0 table t (scan n R) = some (home S) := by
  induction h generalizing n with
  | end1 => exact ⟨_,_,by omega,addPrefix n (Words.digit false true Words.end11),join0 (overflow1 n) (drain n (D false true++[true]))⟩
  | end10 => exact ⟨_,_,by omega,addPrefix n (Words.digit false true Words.end11),join0 (overflow10 n) (drain n (D false true++[true]))⟩
  | end11 => exact ⟨_,_,by omega,addPrefix n Words.end10,join0 (join0 (decEnd11 n) (pushOne (rep I n++Z) [false])) (drain n [false])⟩
  | @digit b c R h ih =>
    cases b <;> cases c
    · obtain ⟨t,S,ht,hS,hs⟩ := ih (n+1)
      exact ⟨3+t,S,by omega,hS,join0 (carry n R) hs⟩
    · exact ⟨_,_,by omega,addPrefix n (Words.digit true false h),join0 (dec01 n R) (drain n (D true false++R))⟩
    · exact ⟨_,_,by omega,addPrefix n (Words.digit false false h),join0 (join0 (dec10 n R) (pushOne (rep I n++Z) (D false false++R))) (drain n (D false false++R))⟩
    · exact ⟨_,_,by omega,addPrefix n (Words.digit false true h),join0 (join0 (dec11 n R) (pushOne (rep I n++Z) (D false true++R))) (drain n (D false true++R))⟩
theorem arbitrary (k : Nat) : ∃ t R, k≤t ∧ Words R ∧ run0 table t ⟨0,[],[]⟩ = some (home R) := by
  induction k with
  | zero => exact ⟨15,D false true,by omega,Words.digit false true Words.end1,entry⟩
  | succ k ih =>
    obtain ⟨t,R,ht,hR,hr⟩ := ih
    obtain ⟨u,S,hu,hS,hs⟩ := resume 0 hR
    exact ⟨_,_,by omega,hS,join0 hr (join0 (beginScan R) hs)⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,_,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home R) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms arbitrary
#print axioms never
end BB6.Agent19Raw40.E00RC2622
