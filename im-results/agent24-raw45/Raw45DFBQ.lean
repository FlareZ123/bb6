import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45DFBQ
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Two F1 variants of the expanding four-cell counter. False is binary;
true is quaternary. In both tables E0 remains unassigned. -/
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,if v then 4 else 5⟩)
  | _,_ => none

def W : List Bool := [true,true,true,true]
def Z : Bool → List Bool
  | true => [true,false,true,false]
  | false => [false,false,false,false]
def P : List Bool := [true,true,true,false]
def Q : List Bool := [true,false,true,true]
def F (R : List Bool) : Z0 := ⟨5,[false],R⟩
def A (n : Nat) : Z0 := ⟨0,rep W n++[false],[]⟩

private theorem enterA (v : Bool) (R : List Bool) :
    run0 (table v) 4 (F (W++R)) = some ⟨0,W++[false],R⟩ := by rfl
private theorem packetA (v : Bool) (L R : List Bool) :
    run0 (table v) 4 ⟨0,W++L,W++R⟩ = some ⟨0,W++W++L,R⟩ := by rfl
private theorem erase (v : Bool) (L R : List Bool) :
    run0 (table v) 4 ⟨5,W++L,R⟩ = some ⟨5,L,Z v++R⟩ := by cases v <;> rfl

private theorem scanFull (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (4*(k+1)) (F (rep W (k+1)++R)) = some ⟨0,rep W (k+1)++[false],R⟩ := by
  have h1 : run0 (table v) 4 (F (rep W (k+1)++R)) = some ⟨0,W++[false],rep W k++R⟩ := by
    simpa only [rep,List.append_assoc] using enterA v (rep W k++R)
  have h2 : run0 (table v) (4*k) ⟨0,W++[false],rep W k++R⟩ = some ⟨0,rep W (k+1)++[false],R⟩ := by
    simpa only [rep,List.nil_append,List.append_assoc] using sweepR (table v) 0 W [] W W 4 (packetA v) k [false] R
  simpa only [show 4+4*k=4*(k+1) by omega] using join0 h1 h2

private theorem scanBit (v b : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (4*k+1) (F (rep W k++[b]++R)) = some ⟨0,[b]++rep W k++[false],R⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 := scanFull v k ([b]++R)
    have h2 (L : List Bool) : run0 (table v) 1 ⟨0,[true]++L,[b]++R⟩ = some ⟨0,[b,true]++L,R⟩ := by rfl
    have h2' : run0 (table v) 1 ⟨0,rep W (k+1)++[false],[b]++R⟩ = some ⟨0,[b]++rep W (k+1)++[false],R⟩ := by
      simpa only [rep,W,List.cons_append,List.nil_append,List.append_assoc] using h2 ([true,true,true]++rep W k++[false])
    simpa only [List.append_assoc] using join0 (by simpa only [List.append_assoc] using h1) h2'

private theorem carryPacket (v b : Bool) (k j : Nat) (I O R : List Bool)
    (packet : ∀ L R, run0 (table v) j ⟨0,[b]++L,I++R⟩ = some ⟨5,L,O++R⟩) :
    run0 (table v) (8*k+1+j) (F (rep W k++[b]++I++R)) = some (F (rep (Z v) k++O++R)) := by
  have h1 : run0 (table v) (4*k+1) (F (rep W k++[b]++I++R)) = some ⟨0,[b]++rep W k++[false],I++R⟩ := by
    simpa only [List.append_assoc] using scanBit v b k (I++R)
  have h2 := packet (rep W k++[false]) R
  have h3 : run0 (table v) (4*k) ⟨5,rep W k++[false],O++R⟩ = some (F (rep (Z v) k++O++R)) := by
    simpa only [F,List.nil_append,List.append_assoc] using sweepL (table v) 5 [] [] W (Z v) 4 (erase v) k [false] (O++R)
  have H := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3
  simpa only [show 4*k+1+j+4*k=8*k+1+j by omega] using H

private theorem binaryPacket (L R : List Bool) :
    run0 (table false) 9 ⟨0,[false]++L,[false,false,false]++R⟩ = some ⟨5,L,W++R⟩ := by rfl
private theorem quad0Packet (L R : List Bool) :
    run0 (table true) 5 ⟨0,[true]++L,[false,true,false]++R⟩ = some ⟨5,L,P++R⟩ := by rfl
private theorem quad1Packet (L R : List Bool) :
    run0 (table true) 9 ⟨0,[true]++L,[true,true,false,true]++R⟩ = some ⟨5,L,(Q++[true])++R⟩ := by rfl
private theorem quad2Packet (L R : List Bool) :
    run0 (table true) 5 ⟨0,[true]++L,[false,true,true]++R⟩ = some ⟨5,L,W++R⟩ := by rfl

inductive Digit where | low | mid1 | mid2 | high
  deriving DecidableEq, Repr

def bits (v : Bool) : Digit → List Bool
  | .low => Z v
  | .mid1 => P
  | .mid2 => Q
  | .high => W

def encode (v : Bool) : List Digit → List Bool
  | [] => W
  | d::ds => bits v d++encode v ds

def rank : List Digit → Nat
  | [] => 0
  | .low::ds => 3+4*rank ds
  | .mid1::ds => 2+4*rank ds
  | .mid2::ds => 1+4*rank ds
  | .high::ds => 4*rank ds

def valid (v : Bool) : List Digit → Prop
  | [] => True
  | d::ds => (v=true ∨ d=.low ∨ d=.high) ∧ valid v ds

inductive Inc (v : Bool) : List Digit → List Digit → Prop where
  | binary (h : v=false) (ds) : Inc v (.low::ds) (.high::ds)
  | quad0 (h : v=true) (ds) : Inc v (.low::ds) (.mid1::ds)
  | quad1 (h : v=true) (ds) : Inc v (.mid1::ds) (.mid2::ds)
  | quad2 (h : v=true) (ds) : Inc v (.mid2::ds) (.high::ds)
  | carry {ds es} : Inc v ds es → Inc v (.high::ds) (.low::es)

private theorem inc_rank {v : Bool} {ds es : List Digit} (h : Inc v ds es) : rank es<rank ds := by
  induction h <;> simp only [rank] <;> omega
private theorem inc_len {v : Bool} {ds es : List Digit} (h : Inc v ds es) : es.length=ds.length := by
  induction h <;> simp_all
private theorem inc_valid {v : Bool} {ds es : List Digit} (h : Inc v ds es) (hv : valid v ds) : valid v es := by
  induction h <;> simp_all [valid]
private theorem quadTail (ds : List Digit) : ∃ R, encode true ds=[true]++R := by
  cases ds with
  | nil => exact ⟨_,rfl⟩
  | cons d ds => cases d <;> exact ⟨_,rfl⟩

private theorem inc_run (v : Bool) (k : Nat) {ds es : List Digit} (h : Inc v ds es) :
    ∃ t, 0<t ∧ run0 (table v) t (F (rep W k++encode v ds)) = some (F (rep (Z v) k++encode v es)) := by
  induction h generalizing k with
  | binary h ds =>
    subst v
    exact ⟨8*k+10,by omega,by simpa only [encode,bits,Z,List.append_assoc,List.cons_append,List.nil_append,show 8*k+1+9=8*k+10 by omega] using carryPacket false false k 9 [false,false,false] W (encode false ds) binaryPacket⟩
  | quad0 h ds =>
    subst v
    exact ⟨8*k+6,by omega,by simpa only [encode,bits,Z,List.append_assoc,List.cons_append,List.nil_append,show 8*k+1+5=8*k+6 by omega] using carryPacket true true k 5 [false,true,false] P (encode true ds) quad0Packet⟩
  | quad1 h ds =>
    subst v
    obtain ⟨R,hr⟩ := quadTail ds
    exact ⟨8*k+10,by omega,by simpa only [encode,bits,hr,P,List.append_assoc,List.cons_append,List.nil_append,show 8*k+1+9=8*k+10 by omega] using carryPacket true true k 9 [true,true,false,true] (Q++[true]) R quad1Packet⟩
  | quad2 h ds =>
    subst v
    exact ⟨8*k+6,by omega,by simpa only [encode,bits,Q,List.append_assoc,List.cons_append,List.nil_append,show 8*k+1+5=8*k+6 by omega] using carryPacket true true k 5 [false,true,true] W (encode true ds) quad2Packet⟩
  | carry h ih =>
    obtain ⟨t,ht,hr⟩ := ih (k+1)
    exact ⟨t,ht,by simpa only [rep,encode,bits,List.append_assoc,← List.append_assoc (rep W k) W,← List.append_assoc (rep (Z v) k) (Z v),rep_snoc] using hr⟩

private theorem full_or_inc (v : Bool) (ds : List Digit) (hv : valid v ds) :
    encode v ds=rep W (ds.length+1) ∨ ∃ es, Inc v ds es := by
  induction ds with
  | nil => exact Or.inl rfl
  | cons d ds ih =>
    have htail : valid v ds := hv.2
    cases d with
    | low => cases v with
      | false => exact Or.inr ⟨_,Inc.binary rfl ds⟩
      | true => exact Or.inr ⟨_,Inc.quad0 rfl ds⟩
    | mid1 =>
      have h : v=true := by simpa [valid] using hv.1
      exact Or.inr ⟨_,Inc.quad1 h ds⟩
    | mid2 =>
      have h : v=true := by simpa [valid] using hv.1
      exact Or.inr ⟨_,Inc.quad2 h ds⟩
    | high =>
      cases ih htail with
      | inl h => exact Or.inl (by simp only [encode,bits,List.length_cons,rep,h])
      | inr h => obtain ⟨es,he⟩ := h; exact Or.inr ⟨_,Inc.carry he⟩

theorem complete (v : Bool) (ds : List Digit) (hv : valid v ds) :
    ∃ t, 0<t ∧ run0 (table v) t (F (encode v ds)) = some (A (ds.length+1)) := by
  induction h : rank ds using Nat.strongRecOn generalizing ds with
  | ind r ih =>
    cases full_or_inc v ds hv with
    | inl hfull =>
      exact ⟨4*(ds.length+1),by omega,by simpa only [hfull,A,List.append_nil] using scanFull v ds.length []⟩
    | inr hinc =>
      obtain ⟨es,he⟩ := hinc
      have hlt : rank es<r := by have := inc_rank he; omega
      have hlen := inc_len he
      obtain ⟨a,ha,hr⟩ := inc_run v 0 he
      have hr' : run0 (table v) a (F (encode v ds)) = some (F (encode v es)) := by simpa only [rep,List.nil_append] using hr
      obtain ⟨b,hb,hs⟩ := ih (rank es) hlt es (inc_valid he hv) rfl
      exact ⟨a+b,by omega,by simpa only [hlen] using join0 hr' hs⟩

private theorem encode_start (v : Bool) (n : Nat) : encode v (List.replicate n Digit.low) = rep (Z v) n++W := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,encode,bits,rep,ih,List.append_assoc]
private theorem valid_start (v : Bool) (n : Nat) : valid v (List.replicate n Digit.low) := by
  induction n with
  | zero => trivial
  | succ n ih => simp [List.replicate_succ,valid,ih]

private theorem outerPacket (v : Bool) (L : List Bool) :
    run0 (table v) 10 ⟨0,[true]++L,[]⟩ = some ⟨5,[true]++L,W⟩ := by rfl
private theorem outerStart (v : Bool) (n : Nat) :
    run0 (table v) (4*(n+1)+10) (A (n+1)) = some (F (rep (Z v) (n+1)++W)) := by
  have h1 : run0 (table v) 10 (A (n+1)) = some ⟨5,rep W (n+1)++[false],W⟩ := by
    simpa only [A,rep,W,List.append_assoc,List.cons_append,List.nil_append] using outerPacket v ([true,true,true]++rep W n++[false])
  have h2 : run0 (table v) (4*(n+1)) ⟨5,rep W (n+1)++[false],W⟩ = some (F (rep (Z v) (n+1)++W)) := by
    simpa only [F,List.nil_append] using sweepL (table v) 5 [] [] W (Z v) 4 (erase v) (n+1) [false] W
  simpa only [show 10+4*(n+1)=4*(n+1)+10 by omega] using join0 h1 h2

def phase (n : Nat) : Z0 := A (n+1)
theorem entry (v : Bool) : run0 (table v) 13 ⟨0,[],[]⟩ = some (phase 0) := by rfl

theorem growthExists (v : Bool) (n : Nat) : ∃ t, 0<t ∧ run0 (table v) t (phase n) = some (phase (n+1)) := by
  obtain ⟨t,ht,hr⟩ := complete v (List.replicate (n+1) Digit.low) (valid_start v (n+1))
  rw [encode_start,List.length_replicate] at hr
  exact ⟨4*(n+1)+10+t,by omega,by simpa only [phase] using join0 (outerStart v n) hr⟩

noncomputable def cost (v : Bool) (n : Nat) : Nat := Classical.choose (growthExists v n)
theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) phase 13 (cost v) (entry v)
    (fun n => (Classical.choose_spec (growthExists v n)).1)
    (fun n => (Classical.choose_spec (growthExists v n)).2) m hm

theorem neverB : ∀ m, compatible (table false) m → NeverHalts m := never false
theorem neverQ : ∀ m, compatible (table true) m → NeverHalts m := never true
#print axioms complete
#print axioms growthExists
#print axioms neverB
#print axioms neverQ
end BB6.Agent24Raw45DFBQ
