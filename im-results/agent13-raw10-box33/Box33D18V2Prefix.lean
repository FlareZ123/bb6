import Box33SourceBridge

namespace BB6.Agent13.Box33D18V2Prefix
open BB6Coverage C9Pair
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev zeros : Stream := fun _ => false
abbrev rep := Box33BinaryCounter.rep
@[simp] theorem zeros_push : push false zeros = zeros := by funext n; cases n <;> rfl
@[simp] theorem zeros_pop : pop zeros = zeros := rfl
@[simp] theorem zeros_head : zeros 0 = false := rfl
@[simp] theorem rep_zero (b : Bool) (s : Stream) : rep b 0 s = s := rfl
@[simp] theorem rep_succ (b : Bool) (n : Nat) (s : Stream) : rep b (n+1) s = push b (rep b n s) := rfl
@[simp] theorem rep_add (b : Bool) (m n : Nat) (s : Stream) :
    rep b (m+n) s = rep b m (rep b n s) := Box33BinaryCounter.rep_add b m n s
@[simp] theorem rep_zeros (n : Nat) : rep false n zeros = zeros := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem rep_push (b : Bool) (n : Nat) (s : Stream) :
    rep b n (push b s) = push b (rep b n s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep_succ,ih]

def atQ (q : Q) (l w : Stream) : C9Pair.Config := ⟨q,l,w 0,pop w⟩
def backQ (q : Q) (l r : Stream) : C9Pair.Config := ⟨q,pop l,l 0,r⟩
def atA (w : Stream) : C9Pair.Config := atQ .A zeros w

def step (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q, c.a with
  | .A, false => some (right .B true c)
  | .A, true => some (right .A true c)
  | .B, false => some (left .C true c)
  | .B, true => some (left .F true c)
  | .C, false => some (left .A false c)
  | .C, true => some (left .D false c)
  | .D, false => some (right .E false c)
  | .D, true => some (left .E false c)
  | .E, false => some (right .A false c)
  | .E, true => some (left .C false c)
  | .F, false => none
  | .F, true => some (left .B true c)

def run : Nat → C9Pair.Config → Option C9Pair.Config
  | 0,c => some c
  | n+1,c => (step c).bind (run n)

theorem run_add (m n : Nat) (c : C9Pair.Config) :
    run (m+n) c = (run m c).bind (run n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add,run,run]
    cases h : step c <;> simp [ih]

theorem join {n m : Nat} {a b c : C9Pair.Config} (h : run n a = some b)
    (g : run m b = some c) : run (n+m) a = some c := by rw [run_add,h]; exact g

-- Move right over a finite prefix of ones; no assumption on either tail.
theorem scanA (n : Nat) (l s : Stream) :
    run n (atQ .A l (rep true n s)) = some (atQ .A (rep true n l) s) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [run]
    simp only [rep_succ,atQ,step,push_zero,pop_push,right,Option.bind_some]
    have h := ih (push true l)
    simp only [atQ] at h
    rw [rep_push] at h
    exact h

-- Enter the three-state zeroing sweep after the next two cells are zero.
theorem enterD (l s : Stream) :
    run 3 (atQ .A l (push false (push false s))) =
      some (backQ .D l (push false (push true s))) := rfl

theorem clearD (k : Nat) (l r : Stream) :
    run (3*k) (backQ .D (rep true (3*k) l) r) =
      some (backQ .D l (rep false (3*k) r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)=3+3*k by omega,run_add]
    simp only [rep_add]
    have h : run 3 (backQ .D (rep true 3 (rep true (3*k) l)) r) =
        some (backQ .D (rep true (3*k) l) (rep false 3 r)) := rfl
    rw [h,Option.bind_some,ih,← rep_add]
    rw [Nat.add_comm (3*k) 3]
    rw [rep_add]

theorem exitD0 (s : Stream) :
    run 2 (backQ .D zeros (push false s)) = some (atA s) := by simp [run,step,right,left,atA,atQ,backQ]

theorem exitD1 (r : Stream) :
    run 2 (backQ .D (push true zeros) r) = some (atA (push false r)) := by simp [run,step,right,left,atA,atQ,backQ]

theorem exitD2 (r : Stream) :
    run 3 (backQ .D (rep true 2 zeros) r) = some (atA (rep false 4 r)) := rfl

-- Reachability permits zero cost for the base case; the carry has positive cost.
def Reach (a b : C9Pair.Config) : Prop := ∃ n, run n a = some b

theorem reach_refl (a : C9Pair.Config) : Reach a a := ⟨0,rfl⟩
theorem reach_trans {a b c : C9Pair.Config} : Reach a b → Reach b c → Reach a c := by
  rintro ⟨n,h⟩ ⟨m,g⟩; exact ⟨n+m,join h g⟩

theorem prefix00 (k j : Nat) (hj : j < 3) (s : Stream) :
    ∃ n, 0 < n ∧ run n (atA (rep true (3*k+j) (push false (push false s)))) =
      some (atA (rep false (3*k+j+(if j=0 then 0 else if j=1 then 1 else 3)) (push true s))) := by
  have h₁ := scanA (3*k+j) zeros (push false (push false s))
  have h₂ := enterD (rep true (3*k+j) zeros) s
  have h₃ := clearD k (rep true j zeros) (push false (push true s))
  rw [← rep_add] at h₃
  have h := join (join h₁ h₂) h₃
  have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hj' with rfl|rfl|rfl
  · simp only [Nat.add_zero,rep_zero,↓reduceIte] at h ⊢
    have he := exitD0 (rep false (3*k) (push true s))
    rw [rep_push] at h
    exact ⟨3*k+3+3*k+2,by omega,join h he⟩
  · simp only [rep_succ,rep_zero,show (1:Nat) ≠ 0 by decide,↓reduceIte] at h ⊢
    have he := exitD1 (rep false (3*k) (push false (push true s)))
    refine ⟨3*k+1+3+3*k+2,by omega,?_⟩
    have g := join h he
    rw [rep_push] at g
    exact g
  · simp only [show (2:Nat) ≠ 0 by decide,show (2:Nat) ≠ 1 by decide,↓reduceIte]
    have he := exitD2 (rep false (3*k) (push false (push true s)))
    refine ⟨3*k+2+3+3*k+3,by omega,?_⟩
    have g := join h he
    rw [rep_push,← rep_succ,← rep_add,show 4+(3*k+1)=3*k+2+3 by omega] at g
    exact g

-- The BF sweep consumes two ones per round, preserving their contents.
theorem sweepB (k : Nat) (l r : Stream) :
    run (2*k) (backQ .B (rep true (2*k) l) r) =
      some (backQ .B l (rep true (2*k) r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,run_add]
    simp only [rep_add]
    have h : run 2 (backQ .B (rep true 2 (rep true (2*k) l)) r) =
        some (backQ .B (rep true (2*k) l) (rep true 2 r)) := rfl
    rw [h,Option.bind_some,ih,← rep_add]
    rw [Nat.add_comm (2*k) 2]
    rw [rep_add]

theorem prefix01 (k : Nat) (s : Stream) :
    ∃ n, 0 < n ∧ run n (atA (rep true (2*k) (push false (push true s)))) =
      some (atA (rep false 2 (rep true (2*k+3) s))) := by
  have h₁ := scanA (2*k) zeros (push false (push true s))
  have h₂ : run 1 (atQ .A (rep true (2*k) zeros) (push false (push true s))) =
      some (backQ .B (rep true (2*(k+1)) zeros) s) := by
    rw [show 2*(k+1)=2+2*k by omega,rep_add]; rfl
  have h₃ := sweepB (k+1) zeros s
  have h₄ : run 2 (backQ .B zeros (rep true (2*(k+1)) s)) =
      some (atA (rep false 2 (rep true (2*k+3) s))) := by
    rw [show 2*k+3=2*(k+1)+1 by omega, Nat.add_comm (2*(k+1)) 1,rep_add]; rfl
  exact ⟨2*k+1+2*(k+1)+2,by omega,join (join (join h₁ h₂) h₃) h₄⟩

-- A finite prefix transformation is uniform in the arbitrary suffix.
def W (a b : Stream) : Prop := Reach (atA a) (atA b)
theorem wt {a b c : Stream} : W a b → W b c → W a c := reach_trans

theorem word00 (k j : Nat) (hj : j < 3) (s : Stream) :
    W (rep true (3*k+j) (rep false 2 s))
      (rep false (3*k+j+(if j=0 then 0 else if j=1 then 1 else 3)) (push true s)) := by
  obtain ⟨n,_,h⟩ := prefix00 k j hj s
  exact ⟨n,h⟩

theorem word01 (k : Nat) (s : Stream) :
    W (rep true (2*k) (push false (push true s))) (rep false 2 (rep true (2*k+3) s)) := by
  obtain ⟨n,_,h⟩ := prefix01 k s
  exact ⟨n,h⟩

def Collapse (i j : Nat) : Prop := ∀ s : Stream, W (rep false i s) (rep true j s)

-- If six k zeros can be converted to six k ones, the next two zeros
-- increase the output by one. This uses the residue-0 zeroing sweep.
theorem collapse2 (k : Nat) (h : Collapse (6*k) (6*k)) : Collapse (6*k+2) (6*k+1) := by
  intro s
  rw [rep_add false]
  apply wt (h (rep false 2 s))
  have h₁ := word00 (2*k) 0 (by decide) s
  simp only [show 3*(2*k)=6*k by omega,Nat.add_zero,↓reduceIte] at h₁
  apply wt h₁
  rw [rep_add true]
  exact h (push true s)

theorem collapse4 (k : Nat) (h : Collapse (6*k+2) (6*k+1)) : Collapse (6*k+4) (6*k+2) := by
  intro s
  rw [show 6*k+4=(6*k+2)+2 by omega,rep_add false]
  apply wt (h (rep false 2 s))
  have h₁ := word00 (2*k) 1 (by decide) s
  simp only [show 3*(2*k)=6*k by omega,show (1:Nat) ≠ 0 by decide,↓reduceIte,show 6*k+1+1=6*k+2 by omega] at h₁
  apply wt h₁
  rw [show 6*k+2=(6*k+1)+1 by omega,rep_add true]
  exact h (push true s)

-- The carry case: an even run followed by 01 grows by three ones,
-- then the leading 00 produces one further one.
theorem collapse5 (k : Nat) (h : Collapse (6*k+4) (6*k+2)) (s : Stream) :
    W (rep false (6*k+5) (push true s)) (rep true (6*k+6) s) := by
  rw [show 6*k+5=(6*k+4)+1 by omega,rep_add false]
  apply wt (h (push false (push true s)))
  have h₁ := word01 (3*k+1) s
  rw [show 2*(3*k+1)=6*k+2 by omega,show 6*k+2+3=6*k+5 by omega] at h₁
  apply wt h₁
  have h₂ := word00 0 0 (by decide) (rep true (6*k+5) s)
  simp only [Nat.mul_zero,Nat.add_zero,rep_zero,↓reduceIte] at h₂
  exact h₂

-- Induction closes a six-cell block using only strictly smaller prefix
-- transformations. No bounded simulation hypothesis appears here.
theorem collapse6 (k : Nat) : Collapse (6*k) (6*k) := by
  induction k with
  | zero => intro s; exact reach_refl _
  | succ k ih =>
    intro s
    have h₂ := collapse2 k ih
    have h₄ := collapse4 k h₂
    rw [show 6*(k+1)=(6*k+4)+2 by omega,rep_add false]
    apply wt (h₄ (rep false 2 s))
    have h₁ := word00 (2*k) 2 (by decide) s
    simp only [show 3*(2*k)=6*k by omega,show (2:Nat) ≠ 0 by decide,show (2:Nat) ≠ 1 by decide,↓reduceIte,show 6*k+2+3=6*k+5 by omega] at h₁
    exact wt h₁ (collapse5 k h₄ s)

theorem never_blank (n : Nat) : run n (atA zeros) ≠ none := by
  intro hn
  have h := collapse6 n zeros
  rw [rep_zeros] at h
  obtain ⟨t,ht⟩ := h
  have hscan := scanA (6*n) zeros zeros
  have hlong := join ht hscan
  rw [show t+6*n = n+(t+6*n-n) by omega,run_add,hn] at hlong
  contradiction

-- Exact source identity: 1RB 1RA 1LC 1LF 0LA 0LD 0RE 0LE 0RA 0LC H 1LB.
def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨true,true,0⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨true,false,5⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨false,false,4⟩
  | (4,false) => some ⟨false,true,0⟩
  | (4,true) => some ⟨false,false,2⟩
  | (5,false) => none
  | (5,true) => some ⟨true,false,1⟩
  | _ => none

def partialTable : PartialMachine := fun s => some (table s)
abbrev project := Box33Source.project false

theorem project_step (z : BB6Coverage.Config) :
    (rawStep table z).map project = step (project z) := by
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;>
    simp only [rawStep,readSlot,table,hb,Option.map_some,Option.map_none]
  all_goals
    simp only [project,Box33Source.project_applyMove]
    simp [step,Box33Source.project,Box33Source.q,Box33Source.perm,hb] <;> rfl

theorem project_run (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run table n z).map project = run n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add n 1,← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run table n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run n blank
  have hblank : project blank = atA zeros := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run table n blank with
  | none => exact False.elim (never_blank n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms collapse6
#print axioms compatible_never
end BB6.Agent13.Box33D18V2Prefix
