import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0ModFive
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def zeros (n : Nat) := List.replicate n false
def filled (n : Nat) : List Bool := List.replicate n true ++ [false]
def home (v : List Bool) : Z0 := ⟨0,[true,false],false::v⟩
def scan (n : Nat) (v : List Bool) : Z0 := ⟨0,v.headD false :: filled (2+5*n),v.tail⟩

/-- Five-cell words. A terminal block has its last 1 at position 1;
    every earlier run of 1s ends at position 3 modulo five. If a block
    ends in 1, its successor starts in 1 (the run spans the boundary). -/
inductive Good : Bool → List Bool → Prop where
  | term0 (k : Nat) : Good false (false::true::zeros k)
  | term1 (req : Bool) (k : Nat) : Good req (true::true::zeros k)
  | b0000 (b : Bool) {w : List Bool} : Good b w → Good false ([false,false,false,false,b]++w)
  | b0001 (b : Bool) {w : List Bool} : Good b w → Good false ([false,false,false,true,b]++w)
  | b0111 (b : Bool) {w : List Bool} : Good b w → Good false ([false,true,true,true,b]++w)
  | b1111 (req b : Bool) {w : List Bool} : Good b w → Good req ([true,true,true,true,b]++w)

theorem weaken {b w} (h : Good b w) : Good false w := by
  cases h with
  | term0 k => exact .term0 k
  | term1 _ k => exact .term1 false k
  | b0000 b h => exact .b0000 b h
  | b0001 b h => exact .b0001 b h
  | b0111 b h => exact .b0111 b h
  | b1111 _ b h => exact .b1111 false b h

theorem nonempty {b w} (h : Good b w) : w ≠ [] := by cases h <;> simp

theorem pad (n : Nat) {w} (h : Good false w) : Good false (zeros (5*n)++w) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have he : zeros (5*(n+1)) = [false,false,false,false,false]++zeros (5*n) := by
      rw [show 5*(n+1)=5+5*n by omega]
      simp only [zeros,← List.replicate_append_replicate]; rfl
    rw [he,List.append_assoc]
    exact .b0000 false ih

theorem cleanStep (L R : List Bool) : run0 table 3 ⟨0,true::true::L,R⟩ = some ⟨0,true::L,false::R⟩ := by rfl

theorem clean (n : Nat) (R : List Bool) : run0 table (3*n) ⟨0,true::filled n,R⟩ = some ⟨0,[true,false],zeros n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (cleanStep (filled n) R) (ih (false::R))
    have he : zeros n ++ false::R = zeros (n+1)++R := by
      rw [show n+1=n+1 by rfl]
      simp only [zeros,← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [he] at h
    simpa only [filled,List.replicate_succ,List.cons_append,show 3*(n+1)=3+3*n by omega] using h

theorem startScan (v : List Bool) : run0 table 4 (home v) = some (scan 0 v) := by cases v <;> rfl

/-- When a block is consumed, the scan has written five ones and moves
    to the next block. No assumption is made on the untouched suffix. -/
theorem carryStep (L R : List Bool) :
    run0 table 7 ⟨0,false::L,[false,false,true,false]++R⟩ =
    some ⟨0,R.headD false::[true,true,true,true,true]++L,R.tail⟩ := by cases R <;> rfl

theorem insertStep (L R : List Bool) (b : Bool) :
    run0 table 6 ⟨0,false::L,[false,false,false,b]++R⟩ =
    some ⟨0,true::L,[true,true,true,b]++R⟩ := by cases b <;> rfl

theorem erasePairStep (L R : List Bool) :
    run0 table 7 ⟨0,false::L,[false,false,true,true]++R⟩ =
    some ⟨0,[true,true,true,true]++L,false::R⟩ := by rfl

theorem eraseLowStep (L R : List Bool) (b : Bool) :
    run0 table 6 ⟨0,false::L,[true,true,true,b]++R⟩ =
    some ⟨0,true::L,[false,false,true,b]++R⟩ := by cases b <;> rfl

theorem growStep (L : List Bool) (k : Nat) :
    run0 table 9 ⟨0,false::L,true::zeros k⟩ =
    some ⟨0,[true,true,true,true]++L,[true,true,true]++zeros (k-5)⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ k => rfl

/-- The zeroed prefix is a whole number of five-cell blocks. -/
theorem finish (n j : Nat) (R : List Bool) :
    run0 table (3*(2+5*n+j)) ⟨0,true::filled (2+5*n+j),R⟩ =
    some (home (zeros (5*n)++zeros (j+1)++R)) := by
  have h := clean (2+5*n+j) R
  have he : zeros (2+5*n+j)++R = false::(zeros (5*n)++zeros (j+1)++R) := by
    rw [show 2+5*n+j=1+(5*n+(j+1)) by omega]
    simp only [zeros,← List.replicate_append_replicate,List.append_assoc]; rfl
  rw [he] at h
  exact h

/-- A scan through any grammatical word returns to the home configuration
    with a grammatical word, after a positive number of real machine steps. -/
theorem resume {b v} (hg : Good b v) (n : Nat) :
    ∃ t w, 0<t ∧ run0 table t (scan n v) = some (home w) ∧ Good false w := by
  induction hg generalizing n with
  | term0 k =>
    have hs := growStep (filled (2+5*n)) k
    have he : [true,true,true,true]++filled (2+5*n) = true::filled (2+5*n+3) := by
      simp only [filled,show 2+5*n+3=3+(2+5*n) by omega,← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [he] at hs
    have h := join0 hs (finish n 3 ([true,true,true]++zeros (k-5)))
    refine ⟨9+3*(2+5*n+3),zeros (5*n)++zeros 4++([true,true,true]++zeros (k-5)),by omega,?_,?_⟩
    · exact h
    · rw [List.append_assoc]
      exact pad n (.b0000 true (.term1 true (k-5)))
  | term1 req k =>
    refine ⟨3*(2+5*n+0),_,by omega,finish n 0 (true::zeros k),?_⟩
    rw [List.append_assoc]
    exact pad n (.term0 k)
  | @b0000 b w hg ih =>
    have h := join0 (insertStep (filled (2+5*n)) w b) (finish n 0 ([true,true,true,b]++w))
    refine ⟨6+3*(2+5*n+0),_,by omega,h,?_⟩
    rw [List.append_assoc]
    exact pad n (.b0111 b hg)
  | @b0001 b w hg ih =>
    cases b with
    | false =>
      have hs := carryStep (filled (2+5*n)) w
      have he : [true,true,true,true,true]++filled (2+5*n) = filled (2+5*(n+1)) := by
        simp only [filled,show 2+5*(n+1)=5+(2+5*n) by omega,← List.replicate_append_replicate,List.append_assoc]; rfl
      change run0 table 7 _ = some ⟨0,w.headD false::([true,true,true,true,true]++filled (2+5*n)),w.tail⟩ at hs
      rw [he] at hs
      obtain ⟨t,u,ht,hr,hu⟩ := ih (n+1)
      exact ⟨7+t,u,by omega,join0 hs hr,hu⟩
    | true =>
      have hs := erasePairStep (filled (2+5*n)) w
      have he : [true,true,true,true]++filled (2+5*n) = true::filled (2+5*n+3) := by
        simp only [filled,show 2+5*n+3=3+(2+5*n) by omega,← List.replicate_append_replicate,List.append_assoc]; rfl
      rw [he] at hs
      have h := join0 hs (finish n 3 (false::w))
      refine ⟨7+3*(2+5*n+3),_,by omega,h,?_⟩
      rw [List.append_assoc]
      exact pad n (.b0000 false (weaken hg))
  | @b0111 b w hg ih =>
    have h := join0 (eraseLowStep (filled (2+5*n)) w b) (finish n 0 ([false,false,true,b]++w))
    refine ⟨6+3*(2+5*n+0),_,by omega,h,?_⟩
    rw [List.append_assoc]
    exact pad n (.b0001 b hg)
  | @b1111 req b w hg ih =>
    refine ⟨3*(2+5*n+0),_,by omega,finish n 0 ([true,true,true,b]++w),?_⟩
    rw [List.append_assoc]
    exact pad n (.b0111 b hg)

theorem entry : run0 table 20 ⟨0,[],[]⟩ = some (home [false,true]) := by rfl

theorem arbitrary (k : Nat) : ∃ t w, k≤t ∧ run0 table t ⟨0,[],[]⟩ = some (home w) ∧ Good false w := by
  induction k with
  | zero => exact ⟨20,[false,true],by omega,entry,.term0 0⟩
  | succ k ih =>
    obtain ⟨t,w,ht,hr,hg⟩ := ih
    obtain ⟨d,u,hd,hs,hu⟩ := resume hg 0
    exact ⟨t+(4+d),u,by omega,join0 hr (join0 (startScan w) hs),hu⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,hr,_⟩ := arbitrary n
  have hproj : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home w) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hproj
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent19Raw40.E0ModFive
