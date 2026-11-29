import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RC2257
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none
abbrev U (n : Nat) := List.replicate n true
abbrev Z := [false]
theorem appendU (a b : Nat) : U a ++ U b = U (a+b) := List.replicate_append_replicate
theorem repU (a n : Nat) : rep (U a) n = U (a*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,appendU,Nat.mul_succ,Nat.add_comm a]
theorem rightOne (L R : List Bool) :
    run0 table 8 ⟨0,Z++L,[true]++U 4++R⟩ = some ⟨0,Z++U 4++L,[true]++R⟩ := by rfl
theorem leftOne (L R : List Bool) :
    run0 table 7 ⟨0,[true]++U 3++L,U 3++R⟩ = some ⟨0,[true]++L,U 3++U 3++R⟩ := by rfl
theorem rightMany (n : Nat) (L R : List Bool) :
    run0 table (8*n) ⟨0,Z++L,[true]++U (4*n)++R⟩ = some ⟨0,Z++U (4*n)++L,[true]++R⟩ := by
  simpa only [repU] using sweepR table 0 Z [true] (U 4) (U 4) 8 rightOne n L R
theorem leftMany (n : Nat) (L R : List Bool) :
    run0 table (7*n) ⟨0,[true]++U (3*n)++L,U 3++R⟩ = some ⟨0,[true]++L,U 3++U (3*n)++R⟩ := by
  simpa only [repU] using sweepL table 0 [true] (U 3) (U 3) (U 3) 7 leftOne n L R
theorem emptyStart (R : List Bool) :
    run0 table 8 ⟨0,[],U 5++R⟩ = some ⟨0,Z++U 4,[true]++R⟩ := by rfl
theorem turn1 (L : List Bool) : run0 table 6 ⟨0,Z++L,U 1⟩ = some ⟨0,U 1++L,U 3⟩ := by rfl
theorem turn3 (L : List Bool) : run0 table 11 ⟨0,Z++L,U 3⟩ = some ⟨0,U 2++L,U 5⟩ := by rfl
theorem turn4 (L : List Bool) : run0 table 10 ⟨0,Z++L,U 4⟩ = some ⟨0,U 3++L,U 3⟩ := by rfl
theorem finishA (R : List Bool) : run0 table 4 ⟨0,U 1,U 3++R⟩ = some ⟨0,[false,false],U 3++R⟩ := by rfl
theorem finishB (R : List Bool) : run0 table 7 ⟨0,U 3++Z,U 3++R⟩ = some ⟨0,Z,U 6++R⟩ := by rfl
theorem finishC (R : List Bool) : run0 table 7 ⟨0,U 2,U 3++R⟩ = some ⟨0,[],U 6++R⟩ := by rfl
def home (k : Nat) : Z0 := ⟨0,[],U (12*k+8)⟩
theorem entry : run0 table 28 ⟨0,[],[]⟩ = some (home 0) := by rfl
theorem rightManyU (n a b : Nat) (L : List Bool) :
    run0 table (8*n) ⟨0,Z++U a++L,U (1+4*n+b)⟩ = some ⟨0,Z++U (4*n+a)++L,U (1+b)⟩ := by
  have h := rightMany n (U a++L) (U b)
  change run0 table (8*n) ⟨0,Z++(U a++L),U 1++U (4*n)++U b⟩ = some ⟨0,Z++U (4*n)++(U a++L),U 1++U b⟩ at h
  simpa only [List.append_assoc, ← appendU] using h
theorem leftManyU (n a b : Nat) (L : List Bool) :
    run0 table (7*n) ⟨0,U (1+3*n+a)++L,U (3+b)⟩ = some ⟨0,U (1+a)++L,U (3+3*n+b)⟩ := by
  have h := leftMany n (U a++L) (U b)
  change run0 table (7*n) ⟨0,U 1++U (3*n)++(U a++L),U 3++U b⟩ = some ⟨0,U 1++(U a++L),U 3++U (3*n)++U b⟩ at h
  simpa only [← List.append_assoc, appendU] using h
theorem emptyStartU (b : Nat) :
    run0 table 8 ⟨0,[],U (5+b)⟩ = some ⟨0,Z++U 4,U (1+b)⟩ := by
  have h := emptyStart (U b)
  change run0 table 8 ⟨0,[],U 5++U b⟩ = some ⟨0,Z++U 4,U 1++U b⟩ at h
  simpa only [appendU] using h
theorem phaseA (k : Nat) : ∃ t, 0<t ∧ run0 table t (home k) = some ⟨0,[false,false],U (12*k+9)⟩ := by
  have h1 := emptyStartU (12*k+3)
  have h2 := rightManyU (3*k) 4 3 []
  simp only [List.append_nil] at h2
  rw [show 5+(12*k+3)=12*k+8 by omega,show 1+(12*k+3)=1+4*(3*k)+3 by omega] at h1
  have h3 := join0 h1 h2
  have h4 := turn4 (U (4*(3*k)+4))
  have h5 := join0 h3 h4
  rw [appendU] at h5
  have h6 := leftManyU (4*k+2) 0 0 []
  simp only [List.append_nil] at h6
  rw [show 3+(4*(3*k)+4)=1+3*(4*k+2)+0 by omega] at h5
  have h7 := join0 h5 h6
  have h8 := finishA (U (12*k+6))
  rw [appendU,show 3+(12*k+6)=3+3*(4*k+2)+0 by omega] at h8
  have h9 := join0 h7 h8
  rw [show 3+3*(4*k+2)+0=12*k+9 by omega] at h9
  exact ⟨_,by omega,h9⟩
theorem phaseB (k : Nat) : ∃ t, 0<t ∧ run0 table t ⟨0,[false,false],U (12*k+9)⟩ = some ⟨0,Z,U (12*k+12)⟩ := by
  have h1 := rightManyU (3*k+2) 0 0 Z
  rw [show 1+4*(3*k+2)+0=12*k+9 by omega] at h1
  have h2 := turn1 (U (4*(3*k+2)+0)++Z)
  have h3 := join0 h1 h2
  rw [← List.append_assoc,appendU] at h3
  have h4 := leftManyU (4*k+2) 2 0 Z
  rw [show 1+(4*(3*k+2)+0)=1+3*(4*k+2)+2 by omega] at h3
  have h5 := join0 h3 h4
  have h6 := finishB (U (12*k+6))
  rw [appendU,appendU,show 3+(12*k+6)=3+3*(4*k+2)+0 by omega,show 6+(12*k+6)=12*k+12 by omega] at h6
  exact ⟨_,by omega,join0 h5 h6⟩
theorem phaseC (k : Nat) : ∃ t, 0<t ∧ run0 table t ⟨0,Z,U (12*k+12)⟩ = some ⟨0,[],U (12*k+15)⟩ := by
  have h1 := rightManyU (3*k+2) 0 3 []
  simp only [List.append_nil] at h1
  rw [show 1+4*(3*k+2)+3=12*k+12 by omega] at h1
  have h2 := turn4 (U (4*(3*k+2)+0))
  have h3 := join0 h1 h2
  rw [appendU,show 3+(4*(3*k+2)+0)=1+3*(4*k+3)+1 by omega] at h3
  have h4 := leftManyU (4*k+3) 1 0 []
  simp only [List.append_nil] at h4
  have h5 := join0 h3 h4
  have h6 := finishC (U (12*k+9))
  rw [appendU,appendU,show 3+(12*k+9)=3+3*(4*k+3)+0 by omega,show 6+(12*k+9)=12*k+15 by omega] at h6
  exact ⟨_,by omega,join0 h5 h6⟩
theorem phaseD (k : Nat) : ∃ t, 0<t ∧ run0 table t ⟨0,[],U (12*k+15)⟩ = some (home (k+1)) := by
  have h1 := emptyStartU (12*k+10)
  have h2 := rightManyU (3*k+2) 4 2 []
  simp only [List.append_nil] at h2
  rw [show 5+(12*k+10)=12*k+15 by omega,show 1+(12*k+10)=1+4*(3*k+2)+2 by omega] at h1
  have h3 := join0 h1 h2
  have h4 := turn3 (U (4*(3*k+2)+4))
  have h5 := join0 h3 h4
  rw [appendU,show 2+(4*(3*k+2)+4)=1+3*(4*k+4)+1 by omega] at h5
  have h6 := leftManyU (4*k+4) 1 2 []
  simp only [List.append_nil] at h6
  have h7 := join0 h5 h6
  have h8 := finishC (U (12*k+14))
  rw [appendU,appendU,show 3+(12*k+14)=3+3*(4*k+4)+2 by omega,show 6+(12*k+14)=12*(k+1)+8 by omega] at h8
  exact ⟨_,by omega,join0 h7 h8⟩
theorem arbitrary (k : Nat) : ∃ t, k≤t ∧ run0 table t ⟨0,[],[]⟩ = some (home k) := by
  induction k with
  | zero => exact ⟨28,by omega,entry⟩
  | succ k ih =>
    obtain ⟨t,ht,hr⟩ := ih
    obtain ⟨a,ha,hA⟩ := phaseA k
    obtain ⟨b,hb,hB⟩ := phaseB k
    obtain ⟨c,hc,hC⟩ := phaseC k
    obtain ⟨d,hd,hD⟩ := phaseD k
    exact ⟨_,by omega,join0 (join0 (join0 (join0 hr hA) hB) hC) hD⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home n) :=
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
end BB6.Agent19Raw40.E00RC2257
