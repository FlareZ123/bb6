import Raw48Counter1LA1106
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace BB6.Agent50Raw48Nested.M6411
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw48Counter
open BB6.Agent50Raw48Nested (o oadd)

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,2⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

def Outer (n : Nat) : Z0 := ⟨0,false::(o (3*n+3)++false::o (n+1)),[]⟩

theorem entry : run0 table 12 ⟨0,[],[]⟩ = some (Outer 0) := by rfl

theorem triple (n : Nat) : rep [true,true,true] n = o (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 3*(n+1)=3*n+3 by omega,rep,ih]; rfl

theorem start (n : Nat) : run0 table 7 (Outer n) = some ⟨4,o (3*n+3)++false::o (n+1),o 4⟩ := by rfl

theorem mid (n : Nat) (L : List Bool) : run0 table (11*n) ⟨4,o (3*n)++L,o 4⟩ = some ⟨4,L,o (3*n+4)⟩ := by
  have h := sweepL table 4 [] [true,true,true,true] [true,true,true] [true,true,true] 11 (by intro L R; rfl) n L []
  simp only [List.nil_append,List.append_nil,triple] at h
  have he : o 4 ++ o (3*n) = o (3*n+4) := by rw [oadd,Nat.add_comm]
  change run0 table (11*n) ⟨4,o (3*n)++L,o 4⟩ = some ⟨4,L,o 4++o (3*n)⟩ at h
  rw [he] at h
  exact h

theorem grow (n : Nat) : ∃ t, 0<t ∧ run0 table t (Outer n) = some (Outer (n+1)) := by
  have h0 := start n
  have h1 := mid (n+1) (false::o (n+1))
  rw [show 3*(n+1)=3*n+3 by omega] at h1
  have h2 : run0 table 2 ⟨4,false::o (n+1),o (3*n+3+4)⟩ = some ⟨0,true::false::o (n+2),o (3*n+5)⟩ := by
    rw [show 3*n+3+4=(3*n+5)+2 by omega,show n+2=(n+1)+1 by omega]; rfl
  have h3 := sweepR table 0 [true] [] [true] [true] 1 (by intro L R; rfl) (3*n+5) (false::o (n+2)) []
  simp only [Nat.one_mul,List.nil_append,List.append_nil,List.cons_append] at h3
  have h4 : run0 table 1 ⟨0,true::(o (3*n+5)++false::o (n+2)),[]⟩ = some (Outer (n+1)) := by
    unfold Outer; rw [show 3*(n+1)+3=(3*n+5)+1 by omega,show n+1+1=n+2 by omega]; rfl
  exact ⟨7+11*(n+1)+2+(3*n+5)+1,by omega,join0 (join0 (join0 (join0 h0 h1) h2) h3) h4⟩

def Good (z : Z0) := ∃ n, z=Outer n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_progress table Good ⟨12,_,entry,⟨0,rfl⟩⟩ _ m hm
  intro z hz
  obtain ⟨n,rfl⟩ := hz
  obtain ⟨t,ht,h⟩ := grow n
  exact ⟨t,_,ht,h,⟨n+1,rfl⟩⟩
#print axioms never
end BB6.Agent50Raw48Nested.M6411
