import SweepPumping

namespace BB6.Agent35Raw17Hard45
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table : PartialMachine :=
  fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true  => some (some ⟨false,true,3⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true  => some (some ⟨false,true,2⟩)
  | 2, false => some (some ⟨true,false,1⟩)
  | 2, true  => some (some ⟨true,false,0⟩)
  | 3, false => some (some ⟨true,false,4⟩)
  | 3, true  => some (some ⟨false,true,3⟩)
  | 4, false => some (some ⟨false,false,5⟩)
  | 5, false => some (some ⟨false,false,0⟩)
  | 5, true  => some (some ⟨false,false,3⟩)
  | _, _ => none

def family (k : Nat) : Z0 :=
  ⟨4,[false],[true,false,true,false,true] ++ rep [false,true,false,true] (k+2)⟩

def cost (k : Nat) : Nat := 116+30*k

theorem entry : run0 table 132 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem phase1 (R : List Bool) :
    run0 table 19 ⟨4,[false],[true,false,true,false,true]++R⟩ =
      some ⟨4,[false,false,false,true,true,true],[true,true]++R⟩ := rfl

theorem blockR (L R : List Bool) :
    run0 table 22 ⟨4,[false,false,false,true,true,true]++L,[true,true]++[false,true,false,true]++R⟩ =
      some ⟨4,[false,false,false,true,true,true]++[true,true,true,true]++L,[true,true]++R⟩ := rfl

theorem phase3 (L : List Bool) :
    run0 table 21 ⟨4,[false,false,false,true,true,true]++L,[true,true]⟩ =
      some ⟨4,[false,false,true,true,true,true,true,true,true]++L,[true]⟩ := rfl

theorem phase4 (L : List Bool) :
    run0 table 4 ⟨4,[false,false,true]++L,[true]⟩ =
      some ⟨4,[false]++L,[true,false,true]⟩ := rfl

theorem blockL (L R : List Bool) :
    run0 table 4 ⟨4,[false]++[true,true]++L,[true,false,true]++R⟩ =
      some ⟨4,[false]++L,[true,false,true]++[false,true]++R⟩ := rfl

private theorem rep_add' (P : List Bool) (m n : Nat) :
    rep P (m+n) = rep P m ++ rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega]; simp only [rep,ih,List.append_assoc]

private theorem rep_pair (P : List Bool) (n : Nat) :
    rep (P++P) n = rep P (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    simp only [rep,ih,List.append_assoc]

theorem cycle (k : Nat) : run0 table (cost k) (family k) = some (family (k+1)) := by
  have h1 := phase1 (rep [false,true,false,true] (k+2))
  have h2 := sweepR table 4 [false,false,false,true,true,true] [true,true]
    [false,true,false,true] [true,true,true,true] 22 blockR (k+2) [] []
  have h12 := join0 h1 (by simpa only [List.append_nil] using h2)
  have h3 := phase3 (rep [true,true,true,true] (k+2))
  have h123 := join0 h12 h3
  have h4 := phase4 ([true,true,true,true,true,true] ++ rep [true,true,true,true] (k+2))
  have h1234 := join0 h123 h4
  have h5 := sweepL table 4 [false] [true,false,true] [true,true] [false,true]
    4 blockL (3+2*(k+2)) [] []
  simp only [List.append_nil] at h5
  have hleft : [true,true,true,true,true,true] ++ rep [true,true,true,true] (k+2) =
      rep [true,true] (3+2*(k+2)) := by
    rw [rep_add' [true,true] 3 (2*(k+2))]
    change rep [true,true] 3 ++ rep ([true,true]++[true,true]) (k+2) = _
    rw [rep_pair]
  rw [hleft] at h1234
  have hh := join0 h1234 h5
  have hright : [true,false,true] ++ rep [false,true] (3+2*(k+2)) =
      [true,false,true,false,true] ++ rep [false,true,false,true] (k+1+2) := by
    rw [show 3+2*(k+2)=1+2*(k+1+2) by omega,rep_add' [false,true] 1 (2*(k+1+2))]
    change [true,false,true] ++ rep [false,true] 1 ++ rep [false,true] (2*(k+1+2)) = _
    rw [← rep_pair]
    rfl
  rw [hright] at hh
  change run0 table (116+30*k) _ = _
  rw [show 116+30*k=19+22*(k+2)+21+4+4*(3+2*(k+2)) by omega]
  exact hh

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 132 cost entry (fun k => by unfold cost; omega) cycle m hm

#print axioms entry
#print axioms cycle
#print axioms never
end BB6.Agent35Raw17Hard45
