import Raw54ZeroLAOneRBBinary
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace BB6.Agent43Raw54OneRBBinary
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

def lp : Nat → Nat | 0 => 0 | k+1 => lp k + size k + 2
def rp : Nat → Nat | 0 => 0 | k+1 => rp k + 2*size k + 4

theorem zero_rep_length (n : Nat) : (zs n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zs,rep,ih]

theorem zeros_add (a b : Nat) : zs (a+b) = zs a ++ zs b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [zs,rep,ih,List.append_assoc]

theorem seed_padded (L R : List Bool) :
    run0 p 29 ⟨0,zs 4++L,zs 5++R⟩ = some (G L 1 (os 3++R)) := by rfl

theorem growth_pos (k : Nat) (L R : List Bool) : ∃ t, 0<t ∧
    run0 p t (G (zs (size k+2)++L) (2*size k+1)
      (os (size k+3)++zs (2*size k+4)++R)) =
    some (G L (2*size (k+1)+1) (os (size (k+1)+3)++R)) := by
  obtain ⟨t,ht⟩ := padded_growth k L R
  refine ⟨t,?_,ht⟩
  by_cases hz : t=0
  · subst t
    have he := congrArg Z0.l (Option.some.inj ht)
    have hl := congrArg List.length he
    simp only [G,C,List.length_append,zero_rep_length] at hl
    omega
  · omega

theorem many (k : Nat) (L R : List Bool) : ∃ t, k≤t ∧
    run0 p t (G (zs (lp k)++L) 1 (os 3++zs (rp k)++R)) =
      some (G L (2*size k+1) (os (size k+3)++R)) := by
  induction k generalizing L R with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ k ih =>
    obtain ⟨t,ht,h⟩ := ih (zs (size k+2)++L) (zs (2*size k+4)++R)
    obtain ⟨u,hu,g⟩ := growth_pos k L R
    refine ⟨t+u,by omega,?_⟩
    have g' : run0 p u (G (zs (size k+2)++L) (2*size k+1) (os (size k+3)++(zs (2*size k+4)++R))) = some (G L (2*size (k+1)+1) (os (size (k+1)+3)++R)) := by
      simpa only [List.append_assoc] using g
    have H := join0 h g'
    simpa only [lp,rp,show lp k+size k+2=lp k+(size k+2) by omega,
      show rp k+2*size k+4=rp k+(2*size k+4) by omega,
      zeros_add,List.append_assoc] using H

theorem zeros_cell (n i : Nat) : (zs n).getD i false = false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem padded_blank (a b : Nat) : embed ⟨0,0,zs a,zs b⟩ = blank := by
  unfold embed blank
  congr 1
  funext x
  change (if x ≤ 0 then (zs a).getD (0-x).toNat false else (zs b).getD (x-0-1).toNat false) = false
  rw [zeros_cell,zeros_cell]
  split <;> rfl

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,h⟩ := many n [] []
  have hseed := seed_padded (zs (lp n)) (zs (rp n))
  simp only [List.append_nil] at h
  have H := join0 hseed h
  rw [← zeros_add,← zeros_add] at H
  let z : Z := ⟨0,0,zs (4+lp n),zs (5+rp n)⟩
  have hz := (run_project p (29+t) z).trans H
  cases he : zrun p (29+t) z with
  | none => simp [he] at hz
  | some w =>
    have hr := zrun_sound p m hm (29+t) z w he
    have hb : embed z = blank := padded_blank _ _
    rw [hb,show 29+t=n+(29+t-n) by omega,run_append] at hr
    cases hn : run m n blank with
    | none => simp [hn] at hr
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) p :=
  Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end BB6.Agent43Raw54OneRBBinary
