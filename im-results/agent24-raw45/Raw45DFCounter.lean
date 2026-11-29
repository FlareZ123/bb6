import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45DFCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Raw45 B1=1LC C1=1LE: the formerly open F0-hole table. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def W : List Bool := [true,true,true,true]
def Z : List Bool := [false,false,false,false]
def P : List Bool := [false,true,true,true]

def E (R : List Bool) : Z0 := ⟨4,[false],R⟩
def F (n : Nat) : Z0 := ⟨5,rep W n++[false],[]⟩

private theorem enterF (R : List Bool) :
    run0 table 4 (E (W++R)) = some ⟨5,W++[false],R⟩ := by rfl
private theorem packetF (L R : List Bool) :
    run0 table 4 ⟨5,W++L,W++R⟩ = some ⟨5,W++W++L,R⟩ := by rfl
private theorem erase (L R : List Bool) :
    run0 table 4 ⟨4,W++L,R⟩ = some ⟨4,L,Z++R⟩ := by rfl
private theorem eraseOne (L R : List Bool) :
    run0 table 1 ⟨4,[true]++L,R⟩ = some ⟨4,L,[false]++R⟩ := by rfl

private theorem scanFull (k : Nat) (R : List Bool) :
    run0 table (4*(k+1)) (E (rep W (k+1)++R)) = some ⟨5,rep W (k+1)++[false],R⟩ := by
  have h1 : run0 table 4 (E (rep W (k+1)++R)) = some ⟨5,W++[false],rep W k++R⟩ := by
    simpa only [rep,List.append_assoc] using enterF (rep W k++R)
  have h2' : run0 table (4*k) ⟨5,W++[false],rep W k++R⟩ = some ⟨5,rep W (k+1)++[false],R⟩ := by
    simpa only [rep,List.nil_append,List.append_assoc] using sweepR table 5 W [] W W 4 packetF k [false] R
  simpa only [show 4+4*k=4*(k+1) by omega] using join0 h1 h2'

private theorem scanZero (k : Nat) (R : List Bool) :
    run0 table (4*k+1) (E (rep W k++[false]++R)) = some ⟨0,[false]++rep W k++[false],R⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 := scanFull k ([false]++R)
    have h2 (L : List Bool) : run0 table 1 ⟨5,[true]++L,[false]++R⟩ = some ⟨0,[false,true]++L,R⟩ := by rfl
    have h2' : run0 table 1 ⟨5,rep W (k+1)++[false],[false]++R⟩ = some ⟨0,[false]++rep W (k+1)++[false],R⟩ := by
      simpa only [rep,W,List.cons_append,List.nil_append,List.append_assoc] using h2 ([true,true,true]++rep W k++[false])
    simpa only [List.append_assoc] using join0 (by simpa only [List.append_assoc] using h1) h2'

private theorem digit0 (L R : List Bool) :
    run0 table 8 ⟨0,[false]++L,[false,false,false]++R⟩ = some ⟨4,[true]++L,[true,true,true]++R⟩ := by rfl
private theorem digit1 (L R : List Bool) :
    run0 table 3 ⟨0,[false]++L,[true,true,true]++R⟩ = some ⟨4,L,W++R⟩ := by rfl

private theorem carry0 (k : Nat) (R : List Bool) :
    run0 table (8*k+10) (E (rep W k++Z++R)) = some (E (rep Z k++P++R)) := by
  have h1 : run0 table (4*k+1) (E (rep W k++Z++R)) = some ⟨0,[false]++rep W k++[false],[false,false,false]++R⟩ := by
    simpa only [Z,List.append_assoc,List.cons_append,List.nil_append] using scanZero k ([false,false,false]++R)
  have h2 := digit0 (rep W k++[false]) R
  have h3 := eraseOne (rep W k++[false]) ([true,true,true]++R)
  have h4 : run0 table (4*k) ⟨4,rep W k++[false],P++R⟩ = some (E (rep Z k++P++R)) := by
    simpa only [E,List.nil_append,List.append_assoc] using sweepL table 4 [] [] W Z 4 erase k [false] (P++R)
  have H := join0 (join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) (by simpa only [P,List.append_assoc,List.cons_append,List.nil_append] using h3)) h4
  simpa only [show 4*k+1+8+1+4*k=8*k+10 by omega] using H

private theorem carry1 (k : Nat) (R : List Bool) :
    run0 table (8*k+4) (E (rep W k++P++R)) = some (E (rep Z k++W++R)) := by
  have h1 : run0 table (4*k+1) (E (rep W k++P++R)) = some ⟨0,[false]++rep W k++[false],[true,true,true]++R⟩ := by
    simpa only [P,List.append_assoc,List.cons_append,List.nil_append] using scanZero k ([true,true,true]++R)
  have h2 := digit1 (rep W k++[false]) R
  have h3 : run0 table (4*k) ⟨4,rep W k++[false],W++R⟩ = some (E (rep Z k++W++R)) := by
    simpa only [E,List.nil_append,List.append_assoc] using sweepL table 4 [] [] W Z 4 erase k [false] (W++R)
  have H := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3
  simpa only [show 4*k+1+3+4*k=8*k+4 by omega] using H

inductive Digit where | zero | one | two
  deriving DecidableEq, Repr

def encode : List Digit → List Bool
  | [] => []
  | .zero::ds => Z++encode ds
  | .one::ds => P++encode ds
  | .two::ds => W++encode ds

def rank : List Digit → Nat
  | [] => 0
  | .zero::ds => 2+3*rank ds
  | .one::ds => 1+3*rank ds
  | .two::ds => 3*rank ds

inductive Inc : List Digit → List Digit → Prop where
  | zero (ds) : Inc (.zero::ds) (.one::ds)
  | one (ds) : Inc (.one::ds) (.two::ds)
  | carry {ds es} : Inc ds es → Inc (.two::ds) (.zero::es)

private theorem inc_rank {ds es : List Digit} (h : Inc ds es) : rank es+1 = rank ds := by
  induction h <;> simp only [rank] <;> omega
private theorem inc_len {ds es : List Digit} (h : Inc ds es) : es.length=ds.length := by
  induction h <;> simp_all
private theorem inc_run (k : Nat) {ds es : List Digit} (h : Inc ds es) :
    ∃ t, 0<t ∧ run0 table t (E (rep W k++encode ds)) = some (E (rep Z k++encode es)) := by
  induction h generalizing k with
  | zero ds => exact ⟨8*k+10,by omega,by simpa only [encode,List.append_assoc] using carry0 k (encode ds)⟩
  | one ds => exact ⟨8*k+4,by omega,by simpa only [encode,List.append_assoc] using carry1 k (encode ds)⟩
  | carry h ih =>
    obtain ⟨t,ht,hr⟩ := ih (k+1)
    exact ⟨t,ht,by simpa only [rep,encode,List.append_assoc,← List.append_assoc (rep W k) W,← List.append_assoc (rep Z k) Z,rep_snoc] using hr⟩

private theorem full_or_inc (ds : List Digit) : encode ds = rep W ds.length ∨ ∃ es, Inc ds es := by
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

/-- The ternary counter on arbitrary nonempty four-cell digit words terminates
at the all-one frontier, using a rank that decreases exactly one per carry. -/
theorem complete (ds : List Digit) (hne : 0<ds.length) :
    ∃ t, 0<t ∧ run0 table t (E (encode ds)) = some (F ds.length) := by
  induction h : rank ds using Nat.strongRecOn generalizing ds with
  | ind r ih =>
    cases full_or_inc ds with
    | inl hfull =>
      obtain ⟨k,hk⟩ : ∃ k, ds.length=k+1 := ⟨ds.length-1,by omega⟩
      exact ⟨4*(k+1),by omega,by simpa only [hfull,hk,F,List.append_nil] using scanFull k []⟩
    | inr hinc =>
      obtain ⟨es,he⟩ := hinc
      have hlt : rank es<r := by have := inc_rank he; omega
      have hlen := inc_len he
      obtain ⟨a,ha,hr⟩ := inc_run 0 he
      have hr' : run0 table a (E (encode ds)) = some (E (encode es)) := by simpa only [rep,List.nil_append] using hr
      obtain ⟨b,hb,hs⟩ := ih (rank es) hlt es (by omega) rfl
      exact ⟨a+b,by omega,by simpa only [hlen] using join0 hr' hs⟩

private theorem encode_start (n : Nat) : encode (List.replicate n Digit.zero++[Digit.one]) = rep Z n++P := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,encode,rep,ih,List.append_assoc]

private theorem outerPacket (L : List Bool) :
    run0 table 9 ⟨5,[true]++L,[]⟩ = some ⟨4,[true,true]++L,[true,true,true]⟩ := by rfl
private theorem outerStart (n : Nat) :
    run0 table (4*(n+1)+10) (F (n+1)) = some (E (rep Z (n+1)++P)) := by
  have h1 : run0 table 9 (F (n+1)) = some ⟨4,[true]++rep W (n+1)++[false],[true,true,true]⟩ := by
    simpa only [F,rep,W,List.append_assoc,List.cons_append,List.nil_append] using outerPacket ([true,true,true]++rep W n++[false])
  have h2 := eraseOne (rep W (n+1)++[false]) [true,true,true]
  have h3 : run0 table (4*(n+1)) ⟨4,rep W (n+1)++[false],P⟩ = some (E (rep Z (n+1)++P)) := by
    simpa only [E,List.nil_append] using sweepL table 4 [] [] W Z 4 erase (n+1) [false] P
  have H := join0 (join0 h1 (by simpa only [P,List.append_assoc,List.cons_append,List.nil_append] using h2)) h3
  simpa only [show 9+1+4*(n+1)=4*(n+1)+10 by omega] using H

def phase (n : Nat) : Z0 := F (n+1)
theorem entry : run0 table 17 ⟨0,[],[]⟩ = some (phase 0) := by rfl

theorem growthExists (n : Nat) : ∃ t, 0<t ∧ run0 table t (phase n) = some (phase (n+1)) := by
  let ds := List.replicate (n+1) Digit.zero++[Digit.one]
  have hlen : ds.length=n+2 := by simp [ds]
  obtain ⟨t,ht,hr⟩ := complete ds (by omega)
  have henc : encode ds = rep Z (n+1)++P := encode_start (n+1)
  rw [henc,hlen] at hr
  exact ⟨4*(n+1)+10+t,by omega,by simpa only [phase,show n+1+1=n+2 by omega] using join0 (outerStart n) hr⟩

noncomputable def cost (n : Nat) : Nat := Classical.choose (growthExists n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 17 cost entry
    (fun n => (Classical.choose_spec (growthExists n)).1)
    (fun n => (Classical.choose_spec (growthExists n)).2) m hm

#print axioms entry
#print axioms complete
#print axioms growthExists
#print axioms never
end BB6.Agent24Raw45DFCounter
