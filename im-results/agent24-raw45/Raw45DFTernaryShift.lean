import Raw45DFCounter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45DFTernaryShift
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent24Raw45DFCounter (Digit Inc encode rank W Z P)

/-- The ternary counter with a one-cell shifted digit alignment.
F1 is unassigned and never queried. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

def E (R : List Bool) : Z0 := ⟨4,[false],[false]++R⟩
def A (n : Nat) : Z0 := ⟨0,rep W n++[false],[]⟩

private theorem enterA (R : List Bool) :
    run0 table 5 (E (W++R)) = some ⟨0,W++[true,false],R⟩ := by rfl
private theorem packetA (L R : List Bool) :
    run0 table 4 ⟨0,W++L,W++R⟩ = some ⟨0,W++W++L,R⟩ := by rfl
private theorem erase (L R : List Bool) :
    run0 table 4 ⟨4,W++L,R⟩ = some ⟨4,L,Z++R⟩ := by rfl
private theorem eraseOne (L R : List Bool) :
    run0 table 1 ⟨4,[true]++L,R⟩ = some ⟨4,L,[false]++R⟩ := by rfl

private theorem scanFull (k : Nat) (R : List Bool) :
    run0 table (4*(k+1)+1) (E (rep W (k+1)++R)) = some ⟨0,rep W (k+1)++[true,false],R⟩ := by
  have h1 : run0 table 5 (E (rep W (k+1)++R)) = some ⟨0,W++[true,false],rep W k++R⟩ := by
    simpa only [rep,List.append_assoc] using enterA (rep W k++R)
  have h2 : run0 table (4*k) ⟨0,W++[true,false],rep W k++R⟩ = some ⟨0,rep W (k+1)++[true,false],R⟩ := by
    simpa only [rep,List.nil_append,List.append_assoc] using sweepR table 0 W [] W W 4 packetA k [true,false] R
  simpa only [show 5+4*k=4*(k+1)+1 by omega] using join0 h1 h2

private theorem scanBit (b : Bool) (k : Nat) (R : List Bool) :
    run0 table (4*k+2) (E (rep W k++[b]++R)) = some ⟨0,[b]++rep W k++[true,false],R⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 := scanFull k ([b]++R)
    have h2 (L : List Bool) : run0 table 1 ⟨0,[true]++L,[b]++R⟩ = some ⟨0,[b,true]++L,R⟩ := by rfl
    have h2' : run0 table 1 ⟨0,rep W (k+1)++[true,false],[b]++R⟩ = some ⟨0,[b]++rep W (k+1)++[true,false],R⟩ := by
      simpa only [rep,W,List.cons_append,List.nil_append,List.append_assoc] using h2 ([true,true,true]++rep W k++[true,false])
    simpa only [List.append_assoc,show 4*(k+1)+1+1=4*(k+1)+2 by omega] using join0 (by simpa only [List.append_assoc] using h1) h2'

private theorem digit0 (L R : List Bool) :
    run0 table 9 ⟨0,[false]++L,[false,false,false]++R⟩ = some ⟨4,L,P++R⟩ := by rfl
private theorem digit1 (L R : List Bool) :
    run0 table 3 ⟨0,[false]++L,[true,true,true]++R⟩ = some ⟨4,L,W++R⟩ := by rfl
private theorem carryPacket (k j : Nat) (I O R : List Bool)
    (packet : ∀ L R, run0 table j ⟨0,[false]++L,I++R⟩ = some ⟨4,L,O++R⟩) :
    run0 table (8*k+3+j) (E (rep W k++[false]++I++R)) = some (E (rep Z k++O++R)) := by
  have h1 : run0 table (4*k+2) (E (rep W k++[false]++I++R)) = some ⟨0,[false]++rep W k++[true,false],I++R⟩ := by
    simpa only [List.append_assoc] using scanBit false k (I++R)
  have h2 := packet (rep W k++[true,false]) R
  have h3 : run0 table (4*k) ⟨4,rep W k++[true,false],O++R⟩ = some ⟨4,[true,false],rep Z k++O++R⟩ := by
    simpa only [List.nil_append,List.append_assoc] using sweepL table 4 [] [] W Z 4 erase k [true,false] (O++R)
  have h4 : run0 table 1 ⟨4,[true,false],rep Z k++O++R⟩ = some (E (rep Z k++O++R)) := by rfl
  have H := join0 (join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3) h4
  simpa only [show 4*k+2+j+4*k+1=8*k+3+j by omega] using H

def enc (ds : List Digit) : List Bool := encode ds++[true,true,true]
private theorem inc_rank {ds es : List Digit} (h : Inc ds es) : rank es+1=rank ds := by
  induction h <;> simp only [rank] <;> omega
private theorem inc_len {ds es : List Digit} (h : Inc ds es) : es.length=ds.length := by
  induction h <;> simp_all
private theorem inc_run (k : Nat) {ds es : List Digit} (h : Inc ds es) :
    ∃ t, 0<t ∧ run0 table t (E (rep W k++enc ds)) = some (E (rep Z k++enc es)) := by
  induction h generalizing k with
  | zero ds =>
    exact ⟨8*k+12,by omega,by simpa only [enc,encode,Z,List.append_assoc,List.cons_append,List.nil_append,show 8*k+3+9=8*k+12 by omega] using carryPacket k 9 [false,false,false] P (enc ds) digit0⟩
  | one ds =>
    exact ⟨8*k+6,by omega,by simpa only [enc,encode,P,List.append_assoc,List.cons_append,List.nil_append,show 8*k+3+3=8*k+6 by omega] using carryPacket k 3 [true,true,true] W (enc ds) digit1⟩
  | carry h ih =>
    obtain ⟨t,ht,hr⟩ := ih (k+1)
    exact ⟨t,ht,by simpa only [rep,enc,encode,List.append_assoc,← List.append_assoc (rep W k) W,← List.append_assoc (rep Z k) Z,rep_snoc] using hr⟩

private theorem full_or_inc (ds : List Digit) : encode ds=rep W ds.length ∨ ∃ es, Inc ds es := by
  induction ds with
  | nil => exact Or.inl rfl
  | cons d ds ih =>
    cases d with
    | zero => exact Or.inr ⟨_,Inc.zero ds⟩
    | one => exact Or.inr ⟨_,Inc.one ds⟩
    | two =>
      cases ih with
      | inl h => exact Or.inl (by simp only [encode,List.length_cons,rep,h])
      | inr h => obtain ⟨es,he⟩ := h; exact Or.inr ⟨_,Inc.carry he⟩

private theorem onesComm (k : Nat) : [true,true,true]++rep W k++[true,false] = rep W (k+1)++[false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : [true,true,true]++W= W++[true,true,true] := by rfl
    simp only [rep,List.append_assoc] at *
    rw [← List.append_assoc [true,true,true] W,he,List.append_assoc]
    exact congrArg (fun l => W++l) ih
private theorem finish (k : Nat) : run0 table (4*k+4) (E (rep W k++[true,true,true])) = some (A (k+1)) := by
  have h1 := scanBit true k [true,true]
  have h2 (L : List Bool) : run0 table 2 ⟨0,[true]++L,[true,true]⟩ = some ⟨0,[true,true,true]++L,[]⟩ := by rfl
  have h3 : run0 table 2 ⟨0,[true]++rep W k++[true,false],[true,true]⟩ = some (A (k+1)) := by
    have hx := h2 (rep W k++[true,false])
    rw [← List.append_assoc [true,true,true] (rep W k),onesComm] at hx
    simpa only [A,List.append_assoc] using hx
  simpa only [List.append_assoc,show 4*k+2+2=4*k+4 by omega] using join0 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1) h3

theorem complete (ds : List Digit) : ∃ t, 0<t ∧ run0 table t (E (enc ds)) = some (A (ds.length+1)) := by
  induction h : rank ds using Nat.strongRecOn generalizing ds with
  | ind r ih =>
    cases full_or_inc ds with
    | inl hfull => exact ⟨4*ds.length+4,by omega,by simpa only [enc,hfull] using finish ds.length⟩
    | inr hinc =>
      obtain ⟨es,he⟩ := hinc
      have hlt : rank es<r := by have := inc_rank he; omega
      have hlen := inc_len he
      obtain ⟨a,ha,hr⟩ := inc_run 0 he
      have hr' : run0 table a (E (enc ds)) = some (E (enc es)) := by simpa only [rep,List.nil_append] using hr
      obtain ⟨b,hb,hs⟩ := ih (rank es) hlt es rfl
      exact ⟨a+b,by omega,by simpa only [hlen] using join0 hr' hs⟩

private theorem encode_start (n : Nat) : encode (List.replicate n Digit.zero) = rep Z n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,encode,rep,ih]
private theorem zeroComm (n : Nat) : rep Z n++[false] = [false]++rep Z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : Z++[false]=[false]++Z := by rfl
    simp only [rep,List.append_assoc]
    rw [ih,← List.append_assoc,he,List.append_assoc]
private theorem outerPacket (L : List Bool) :
    run0 table 9 ⟨0,[true]++L,[]⟩ = some ⟨4,[true,true]++L,[true,true,true]⟩ := by rfl
private theorem outerStart (n : Nat) :
    run0 table (4*(n+1)+10) (A (n+1)) = some (E (rep Z (n+1)++[true,true,true])) := by
  have h1 : run0 table 9 (A (n+1)) = some ⟨4,[true]++rep W (n+1)++[false],[true,true,true]⟩ := by
    simpa only [A,rep,W,List.append_assoc,List.cons_append,List.nil_append] using outerPacket ([true,true,true]++rep W n++[false])
  have h2 := eraseOne (rep W (n+1)++[false]) [true,true,true]
  have h3 : run0 table (4*(n+1)) ⟨4,rep W (n+1)++[false],[false,true,true,true]⟩ = some (E (rep Z (n+1)++[true,true,true])) := by
    have he : rep Z (n+1)++[false,true,true,true]=[false]++(rep Z (n+1)++[true,true,true]) := by
      change rep Z (n+1)++([false]++[true,true,true])=[false]++(rep Z (n+1)++[true,true,true])
      rw [← List.append_assoc,zeroComm,List.append_assoc]
    simpa only [E,List.nil_append,he] using sweepL table 4 [] [] W Z 4 erase (n+1) [false] [false,true,true,true]
  have H := join0 (join0 h1 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)) h3
  simpa only [show 9+1+4*(n+1)=4*(n+1)+10 by omega] using H

def phase (n : Nat) : Z0 := A (n+1)
theorem entry : run0 table 13 ⟨0,[],[]⟩ = some (phase 0) := by rfl

theorem growthExists (n : Nat) : ∃ t, 0<t ∧ run0 table t (phase n) = some (phase (n+1)) := by
  obtain ⟨t,ht,hr⟩ := complete (List.replicate (n+1) Digit.zero)
  simp only [enc,encode_start,List.length_replicate] at hr
  exact ⟨4*(n+1)+10+t,by omega,by simpa only [phase] using join0 (outerStart n) hr⟩

noncomputable def cost (n : Nat) : Nat := Classical.choose (growthExists n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 13 cost entry
    (fun n => (Classical.choose_spec (growthExists n)).1)
    (fun n => (Classical.choose_spec (growthExists n)).2) m hm

#print axioms entry
#print axioms complete
#print axioms growthExists
#print axioms never
end BB6.Agent24Raw45DFTernaryShift
