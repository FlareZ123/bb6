import SweepPumping
import OneHoleFirstQuery

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF1LE990
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump

/-- Exact frozen OLF1LE/990; A1 is unassigned. -/
def table : PartialMachine := fromCodes [7,24,11,7,13,3,14,17,5,20,18,20]

def B (L R : List Bool) : Z0 := ⟨1,R.headD false::L,R.tail⟩

/-- The scan language is (1 | 010)*. Each token is replaced by ones. -/
inductive ScanWord where
  | nil
  | one (w : ScanWord)
  | packet (w : ScanWord)

def ScanWord.bits : ScanWord → List Bool
  | .nil => []
  | .one w => true::w.bits
  | .packet w => false::true::false::w.bits

def ScanWord.cells : ScanWord → Nat
  | .nil => 0
  | .one w => 1+w.cells
  | .packet w => 3+w.cells

theorem rep_add (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem scan (w : ScanWord) (L R : List Bool) :
    run0 table w.cells (B L (w.bits++R)) =
      some (B (rep [true] w.cells++L) R) := by
  induction w generalizing L with
  | nil => rfl
  | one w ih =>
    have h1 : run0 table 1 (B L (true::(w.bits++R))) =
        some (B (true::L) (w.bits++R)) := by rfl
    have h := join0 h1 (ih (true::L))
    change run0 table (1+w.cells) (B L (true::(w.bits++R))) =
      some (B (rep [true] (1+w.cells)++L) R)
    rw [Nat.add_comm 1 w.cells,rep_add]
    rw [Nat.add_comm w.cells 1]
    simpa only [rep,List.append_assoc,List.singleton_append,List.nil_append,List.cons_append] using h
  | packet w ih =>
    have h1 : run0 table 3 (B L (false::true::false::(w.bits++R))) =
        some (B (true::true::true::L) (w.bits++R)) := by rfl
    have h := join0 h1 (ih (true::true::true::L))
    change run0 table (3+w.cells) (B L (false::true::false::(w.bits++R))) =
      some (B (rep [true] (3+w.cells)++L) R)
    rw [Nat.add_comm 3 w.cells,rep_add]
    rw [Nat.add_comm w.cells 3]
    simpa only [rep,List.append_assoc,List.singleton_append,List.nil_append,List.cons_append] using h

/-- E1 erases an arbitrary run of ones; no finite return-length cap. -/
theorem erase (k : Nat) (v : Bool) (L R : List Bool) :
    run0 table (k+2) ⟨4,true::(rep [true] k++false::v::L),R⟩ =
      some ⟨4,v::L,true::(rep [false] (k+1)++R)⟩ := by
  have h0 : run0 table 1 ⟨4,true::(rep [true] k++false::v::L),R⟩ =
      some ⟨5,rep [true] k++false::v::L,false::R⟩ := by rfl
  have one (A C : List Bool) :
      run0 table 1 ⟨5,[]++[true]++A,[]++C⟩ =
        some ⟨5,[]++A,[]++[false]++C⟩ := by rfl
  have h1 := sweepL table 5 [] [] [true] [false] 1 one k (false::v::L) (false::R)
  simp only [List.nil_append,Nat.one_mul] at h1
  have h2 : run0 table 1 ⟨5,false::v::L,rep [false] k++false::R⟩ =
      some ⟨4,v::L,true::(rep [false] k++false::R)⟩ := by rfl
  have h := join0 (join0 h0 h1) h2
  rw [show k+2=1+k+1 by omega,rep_add]
  simpa only [rep,List.append_assoc,List.singleton_append,List.nil_append,List.cons_append] using h

/-- E0 scan terminating in 000. D makes two left moves and returns to E. -/
theorem scan_zero (w : ScanWord) (L R : List Bool) :
    run0 table (w.cells+6) ⟨4,false::L,w.bits++false::false::false::R⟩ =
      some ⟨4,true::false::(rep [true] w.cells++false::L),true::R⟩ := by
  have h0 : run0 table 1 ⟨4,false::L,w.bits++false::false::false::R⟩ =
      some (B (false::L) (w.bits++false::false::false::R)) := by rfl
  have h1 := scan w (false::L) (false::false::false::R)
  have h2 : run0 table 5 (B (rep [true] w.cells++false::L) (false::false::false::R)) =
      some ⟨4,true::false::(rep [true] w.cells++false::L),true::R⟩ := by rfl
  rw [show w.cells+6=1+w.cells+5 by omega]
  exact join0 (join0 h0 h1) h2

/-- E0 scan terminating in 001, with the next cell made explicit. -/
theorem scan_one (w : ScanWord) (v : Bool) (L R : List Bool) :
    run0 table (w.cells+4) ⟨4,false::L,w.bits++false::false::true::v::R⟩ =
      some ⟨4,v::false::false::true::(rep [true] w.cells++false::L),R⟩ := by
  have h0 : run0 table 1 ⟨4,false::L,w.bits++false::false::true::v::R⟩ =
      some (B (false::L) (w.bits++false::false::true::v::R)) := by rfl
  have h1 := scan w (false::L) (false::false::true::v::R)
  have h2 : run0 table 3 (B (rep [true] w.cells++false::L) (false::false::true::v::R)) =
      some ⟨4,v::false::false::true::(rep [true] w.cells++false::L),R⟩ := by rfl
  rw [show w.cells+4=1+w.cells+3 by omega]
  exact join0 (join0 h0 h1) h2

/-- A scan of 011 reaches precisely the missing A1 transition. This is the
only dangerous cap of the scan family. -/
theorem scan_bad (w : ScanWord) (L R : List Bool) :
    run0 table (w.cells+3) ⟨4,false::L,w.bits++false::true::true::R⟩ =
      some ⟨0,true::true::true::(rep [true] w.cells++false::L),R⟩ := by
  have h0 : run0 table 1 ⟨4,false::L,w.bits++false::true::true::R⟩ =
      some (B (false::L) (w.bits++false::true::true::R)) := by rfl
  have h1 := scan w (false::L) (false::true::true::R)
  have h2 : run0 table 2 (B (rep [true] w.cells++false::L) (false::true::true::R)) =
      some ⟨0,true::true::true::(rep [true] w.cells++false::L),R⟩ := by rfl
  rw [show w.cells+3=1+w.cells+2 by omega]
  exact join0 (join0 h0 h1) h2

#print axioms scan
#print axioms erase
#print axioms scan_zero
#print axioms scan_one
#print axioms scan_bad
end BB6.Agent9Raw55OLF1LE990
