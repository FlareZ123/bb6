import Raw30OneREZeroLECounter

namespace BB6.Agent32Raw30OneREOneLDR60
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent32Raw30OneREZeroLE (reps_add ZE pe_refl pe_zeros ze_refl ze_trans run_equiv)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def o (k : Nat) := rep [true] k
def z (k : Nat) := rep [false] k
def tail : List Bool := [false,true,true,true,false]
def S (q : Fin 6) (k : Nat) (R : List Bool) : Z0 :=
  ⟨q,o (k+5) ++ tail,R⟩

theorem scan (k : Nat) (R : List Bool) :
    run0 table (3*k) ⟨3,[true] ++ o k ++ tail,R⟩ =
      some ⟨3,[true] ++ tail,z k ++ R⟩ := by
  have h := sweepL table 3 [true] [] [true] [false] 3 (by intro L R; rfl) k tail R
  simpa [o,z,List.append_assoc] using h

theorem startC (k : Nat) (R : List Bool) :
    run0 table 2 (S 2 k (false::R)) =
      some ⟨3,o (k+5) ++ tail,true::R⟩ := by
  rw [show k+5=(k+4)+1 by omega]
  rfl

theorem startE (k : Nat) (R : List Bool) :
    run0 table 2 (S 4 k (false::R)) =
      some ⟨3,o (k+5) ++ tail,true::R⟩ := by
  rw [show k+5=(k+4)+1 by omega]
  rfl

theorem finish (R : List Bool) :
    run0 table 8 ⟨3,[true] ++ tail,z 4 ++ R⟩ = some (S 2 0 R) := by rfl

theorem reset (q : Fin 6) (hq : q=2 ∨ q=4) (k : Nat) (R : List Bool) :
    run0 table (22+3*k) (S q k (false::R)) =
      some (S 2 0 (z k ++ true::R)) := by
  have h1 : run0 table 2 (S q k (false::R)) =
      some ⟨3,o (k+5) ++ tail,true::R⟩ := by
    rcases hq with rfl|rfl
    · exact startC k R
    · exact startE k R
  have h2 := scan (k+4) (true::R)
  have he : o (k+5) = [true] ++ o (k+4) := by rw [show k+5=(k+4)+1 by omega]; rfl
  rw [he] at h1
  have h := join0 h1 h2
  have hz : z (k+4) = z 4 ++ z k := by
    unfold z
    rw [show k+4=4+k by omega,reps_add]
  rw [hz,List.append_assoc] at h
  have h := join0 h (finish (z k ++ true::R))
  rw [show 22+3*k=2+3*(k+4)+8 by omega]
  exact h

theorem inc (q : Fin 6) (hq : q=2 ∨ q=4) (k : Nat) (R : List Bool) :
    run0 table 1 (S q k (true::R)) = some (S 4 (k+1) R) := by
  rcases hq with rfl|rfl <;> rfl

def cost (k : Nat) : Nat := 26*2^k-3

theorem cost_pos (k : Nat) : 0 < cost k := by
  have h : 0 < 2^k := Nat.pow_pos (by decide)
  unfold cost
  omega

theorem cost_succ (k : Nat) : cost (k+1) = 2*cost k+3 := by
  have h : 0 < 2^k := Nat.pow_pos (by decide)
  unfold cost
  rw [Nat.pow_succ]
  omega

def sumCost (k : Nat) : Nat := match k with
  | 0 => 0
  | k+1 => sumCost k + cost k

theorem cost_eq (k : Nat) : cost k = 23+3*k+sumCost k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cost_succ,sumCost]; omega

-- Ascending diagonal: apply each smaller return once, consuming the zeros.
theorem diag (k : Nat) (hs : ∀ j, j<k → ∀ q : Fin 6, q=2 ∨ q=4 → ∀ R,
    run0 table (cost j) (S q j (false::R)) = some (S 4 (j+1) R))
    (q : Fin 6) (hq : q=2 ∨ q=4) (R : List Bool) :
    ∃ q' : Fin 6, (q'=2 ∨ q'=4) ∧
      run0 table (sumCost k) (S q 0 (z k ++ R)) = some (S q' k R) := by
  induction k generalizing R with
  | zero => exact ⟨q,hq,rfl⟩
  | succ k ih =>
    obtain ⟨q',hq',hr⟩ := ih (fun j hj => hs j (by omega)) (false::R)
    have h := join0 hr (hs k (by omega) q' hq' R)
    have hz : z (k+1) ++ R = z k ++ false::R := by
      unfold z
      rw [reps_add,List.append_assoc]
      rfl
    rw [← hz] at h
    exact ⟨4,Or.inr rfl,h⟩

theorem advance (k : Nat) (q : Fin 6) (hq : q=2 ∨ q=4) (R : List Bool) :
    run0 table (cost k) (S q k (false::R)) = some (S 4 (k+1) R) := by
  induction k using Nat.strongRecOn generalizing q R with
  | ind k ih =>
    obtain ⟨q',hq',hd⟩ := diag k (fun j hj q hq R => ih j hj q hq R) 2 (Or.inl rfl) (true::R)
    have h := join0 (reset q hq k R) (join0 hd (inc q' hq' k R))
    rw [cost_eq]
    rw [show 23+3*k+sumCost k=(22+3*k)+(sumCost k+1) by omega]
    exact h

theorem seed : run0 table 53 ⟨0,[],[]⟩ = some (S 4 1 []) := by rfl

def Good (x : Z0) : Prop := ∃ k, ZE (S 4 k []) x

theorem next {x : Z0} (hg : Good x) :
    ∃ t y, 0<t ∧ run0 table t x = some y ∧ Good y := by
  obtain ⟨k,hk⟩ := hg
  have hpad : ZE (S 4 k [false]) (S 4 k []) :=
    ⟨rfl,pe_refl _,pe_zeros 1⟩
  obtain ⟨y,hy,he⟩ := run_equiv table (cost k) (ze_trans hpad hk)
    (advance k 4 (Or.inr rfl) [])
  exact ⟨cost k,y,cost_pos k,hy,k+1,he⟩

theorem prefixes (n : Nat) :
    ∃ t x, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some x ∧ Good x := by
  induction n with
  | zero => exact ⟨53,_,by omega,seed,1,ze_refl _⟩
  | succ n ih =>
    obtain ⟨t,x,ht,hr,hg⟩ := ih
    obtain ⟨s,y,hs,hy,hg'⟩ := next hg
    exact ⟨t+s,y,by omega,join0 hr hy,hg'⟩

#print axioms advance
#print axioms prefixes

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
#print axioms never
end BB6.Agent32Raw30OneREOneLDR60
