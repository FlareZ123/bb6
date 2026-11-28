import Raw48CounterCore
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace BB6.Agent50Raw48Nested
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw48Counter

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,2⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none

abbrev o (n : Nat) := rep [true] n

theorem oadd (a b : Nat) : o a ++ o b = o (a+b) := by
  induction a with
  | zero => simp [rep]
  | succ a ih => simp only [rep,List.cons_append,List.nil_append,List.append_assoc,ih]; rw [show a+1+b=(a+b)+1 by omega]; rfl

theorem aSweep (k : Nat) (L R : List Bool) :
    run0 table (3*k) ⟨0,o k++L,true::R⟩ = some ⟨0,L,true::(o k++R)⟩ := by
  simpa only [List.nil_append,List.cons_append] using sweepL table 0 [] [true] [true] [true] 3 (by intro L R; rfl) k L R

theorem eSweep (k : Nat) (L R : List Bool) :
    run0 table k ⟨4,true::L,o k++R⟩ = some ⟨4,true::(o k++L),R⟩ := by
  simpa only [Nat.one_mul,List.nil_append,List.cons_append] using sweepR table 4 [true] [] [true] [true] 1 (by intro L R; rfl) k L R

def Outer (n : Nat) : Z0 := ⟨0,[],o (2*n+4)⟩
def Inner (k j : Nat) : Z0 := ⟨0,o (2*k+1)++false::o (j+1),true::false::o (j+1)⟩

theorem startInner (n : Nat) : ∃ t, 0<t ∧ run0 table t (Outer n) = some (Inner n 0) := by
  have h0 : run0 table 2 (Outer n) = some ⟨4,[true,false,true],o (2*n+2)⟩ := by
    unfold Outer; rw [show 2*n+4=(2*n+2)+2 by omega]; rfl
  have h1 := eSweep (2*n+2) [false,true] []
  simp only [List.append_nil] at h1
  have h2 : run0 table 4 ⟨4,true::(o (2*n+2)++[false,true]),[]⟩ = some (Inner n 0) := by
    unfold Inner; rw [show 2*n+2=(2*n+1)+1 by omega,show 2*n+1=(2*n)+1 by omega]; rfl
  exact ⟨2+(2*n+2)+4,by omega,join0 (join0 h0 h1) h2⟩

theorem innerStep (k j : Nat) : ∃ t, 0<t ∧ run0 table t (Inner (k+1) j) = some (Inner k (j+1)) := by
  have h0 := aSweep (2*(k+1)+1) (false::o (j+1)) (false::o (j+1))
  have h1 : run0 table 2 ⟨0,false::o (j+1),true::(o (2*(k+1)+1)++false::o (j+1))⟩ = some ⟨4,true::false::true::o (j+1),o (2*k+2)++false::o (j+1)⟩ := by
    rw [show 2*(k+1)+1=(2*k+2)+1 by omega]; rfl
  have h2 := eSweep (2*k+2) (false::true::o (j+1)) (false::o (j+1))
  have h3 : run0 table 4 ⟨4,true::(o (2*k+2)++false::true::o (j+1)),false::o (j+1)⟩ = some (Inner k (j+1)) := by
    unfold Inner; rw [show 2*k+2=(2*k+1)+1 by omega,show 2*k+1=2*k+1 by rfl]; rfl
  exact ⟨3*(2*(k+1)+1)+2+(2*k+2)+4,by omega,join0 (join0 (join0 h0 h1) h2) h3⟩

theorem innerEnd (j : Nat) : ∃ t, 0<t ∧ run0 table t (Inner 0 j) = some (Outer (j+1)) := by
  have h0 := aSweep 1 (false::o (j+1)) (false::o (j+1))
  have h1 : run0 table 10 ⟨0,false::o (j+1),true::(o 1++false::o (j+1))⟩ = some ⟨0,o j,o (j+6)⟩ := by
    rw [show j+6=j+1+5 by omega,show j+1+5=j+5+1 by omega]; rfl
  have h2 := aSweep j [] (o (j+5))
  have h2' : run0 table (3*j) ⟨0,o j,o (j+6)⟩ = some (Outer (j+1)) := by
    unfold Outer
    rw [show j+6=j+5+1 by omega]
    have h := h2
    simp only [List.append_nil] at h
    rw [oadd] at h
    rw [show 2*(j+1)+4=j+(j+5)+1 by omega]
    exact h
  exact ⟨3+10+3*j,by omega,join0 (join0 h0 h1) h2'⟩

theorem finishInner (k j : Nat) : ∃ t, 0<t ∧ run0 table t (Inner k j) = some (Outer (k+j+1)) := by
  induction k generalizing j with
  | zero => simpa using innerEnd j
  | succ k ih =>
    obtain ⟨t,ht,h⟩ := innerStep k j
    obtain ⟨u,hu,g⟩ := ih (j+1)
    exact ⟨t+u,by omega,by simpa only [show k+(j+1)+1=k+1+j+1 by omega] using join0 h g⟩

theorem growth (n : Nat) : ∃ t, 0<t ∧ run0 table t (Outer n) = some (Outer (n+1)) := by
  obtain ⟨t,ht,h⟩ := startInner n
  obtain ⟨u,hu,g⟩ := finishInner n 0
  exact ⟨t+u,by omega,by simpa using join0 h g⟩

def Good (z : Z0) := ∃ n, z=Outer n
theorem entry : run0 table 7 ⟨0,[],[]⟩ = some (Outer 0) := by rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_progress table Good ⟨7,_,entry,⟨0,rfl⟩⟩ _ m hm
  intro z hz
  obtain ⟨n,rfl⟩ := hz
  obtain ⟨t,ht,h⟩ := growth n
  exact ⟨t,_,ht,h,⟨n+1,rfl⟩⟩
#print axioms never
end BB6.Agent50Raw48Nested
