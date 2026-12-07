import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneLF34119
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB0RC0LA---1LD0RE1LE0RF1LF0LE1RD1RA. -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev P : List Bool := [true,false,true,true,true,true,true,true,true,true,false,true,true,true,true]
abbrev Q : List Bool := [true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true]
abbrev L0 : List Bool := [false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true]
abbrev I : List Bool := [false,true,false,true,true,false,true]
abbrev O (n : Nat) : List Bool := rep [true] n
abbrev X : List Bool := O 6 ++ [false]
abbrev Y : List Bool := false::O 6
abbrev H (R : List Bool) : Z0 := ⟨5,[],R⟩
abbrev F0 (L R : List Bool) : Z0 := ⟨5,false::L,R⟩
abbrev F1 (L R : List Bool) : Z0 := ⟨5,true::L,true::false::R⟩

def Step (a b : Z0) : Prop := ∃ k : Nat, 0 < k ∧ run0 table k a = some b
theorem stepOf {k : Nat} {a b : Z0} (hp : 0 < k)
    (h : run0 table k a = some b) : Step a b := ⟨k,hp,h⟩
theorem Step.trans {a b c : Z0} (h : Step a b) (g : Step b c) : Step a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

theorem swap (R : List Bool) : Step (H (P++R)) (H (Q++R)) :=
  stepOf (k:=44) (by decide) (by rfl)
theorem startScan (R : List Bool) : Step (H (Q++false::R)) (F0 L0 R) :=
  stepOf (k:=28) (by decide) (by rfl)
theorem push (L R : List Bool) : Step (F0 L (X++R)) (F0 (I++L) R) :=
  stepOf (k:=11) (by decide) (by rfl)
theorem pop (L R : List Bool) : Step (F1 (I++L) R) (F1 L (Y++R)) :=
  stepOf (k:=19) (by decide) (by rfl)
theorem leave (R : List Bool) : Step (F1 L0 R) (H (P++Y++R)) :=
  stepOf (k:=56) (by decide) (by rfl)

inductive Tail where
  | k3 | k8 | k6 | k5
def size : Tail → Nat
  | .k3 => 3
  | .k8 => 8
  | .k6 => 6
  | .k5 => 5
def suffix : Tail → List Bool
  | .k3 => O 2
  | .k8 => Y
  | .k6 => false::O 5
  | .k5 => false::O 3
def next : Tail → Tail
  | .k3 => .k8
  | .k8 => .k6
  | .k6 => .k5
  | .k5 => .k3
def extra : Tail → Nat
  | .k3 => 0
  | _ => 1

theorem terminal (k : Tail) (L : List Bool) :
    Step (F0 L (O (size k))) (F1 L (suffix k)) := by
  cases k
  · exact stepOf (k:=8) (by decide) (by rfl)
  · exact stepOf (k:=30) (by decide) (by rfl)
  · exact stepOf (k:=28) (by decide) (by rfl)
  · exact stepOf (k:=20) (by decide) (by rfl)

/-- All n repeated seven-cell blocks are traversed and restored. -/
theorem scan (n : Nat) (k : Tail) (L : List Bool) :
    Step (F0 L (rep X n++O (size k))) (F1 L (rep Y n++suffix k)) := by
  induction n generalizing L with
  | zero => simpa only [rep,List.nil_append] using terminal k L
  | succ n ih =>
    have h0 := push L (rep X n++O (size k))
    have h1 := ih (I++L)
    have h2 := pop L (rep Y n++suffix k)
    simpa only [rep,List.append_assoc] using h0.trans (h1.trans h2)

def word (n : Nat) (k : Tail) : List Bool := rep Y n++false::O (size k)
def home (n : Nat) (k : Tail) : Z0 := H (P++word n k)
def mid (n : Nat) (k : Tail) : Z0 := H (Q++word n k)

theorem word_rotate (n : Nat) (k : Tail) :
    word n k = false::(rep X n++O (size k)) := by
  have h := congrArg (fun w => w ++ O (size k)) (rotate false (O 6) n).symm
  simpa only [word,List.append_assoc,List.cons_append,List.nil_append] using h

theorem output (n : Nat) (k : Tail) :
    Y++rep Y n++suffix k = word (n+extra k) (next k) := by
  cases k
  · simp only [word,extra,next,size,suffix,Nat.add_zero]
    rw [← rep_snoc Y n]
    simp only [List.append_assoc]
    rfl
  · simp only [word,extra,next,size,suffix,rep,List.append_assoc]
    rfl
  · simp only [word,extra,next,size,suffix,rep,List.append_assoc]
  · simp only [word,extra,next,size,suffix,rep,List.append_assoc]

theorem advance (n : Nat) (k : Tail) :
    Step (home n k) (home (n+extra k) (next k)) := by
  have h0 : Step (home n k) (mid n k) := swap (word n k)
  have h1 : Step (mid n k) (F0 L0 (rep X n++O (size k))) := by
    unfold mid
    rw [word_rotate]
    exact startScan _
  have h2 := scan n k L0
  have h3 := leave (rep Y n++suffix k)
  have hh := h0.trans (h1.trans (h2.trans h3))
  change Step (home n k) (H (P++(Y++rep Y n++suffix k))) at hh
  rw [output] at hh
  exact hh

theorem first : run0 table 192 ⟨0,[],[]⟩ = some (home 0 .k3) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t n d, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (home n d) := by
    intro k
    induction k with
    | zero => exact ⟨192,0,.k3,by omega,first⟩
    | succ k ih =>
      obtain ⟨t,n,d,ht,hr⟩ := ih
      obtain ⟨c,hc,he⟩ := advance n d
      exact ⟨t+c,n+extra d,next d,by omega,join0 hr he⟩
  intro n
  obtain ⟨t,k,d,ht,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home k d) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have HH := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at HH
    rw [show t=n+(t-n) by omega,run_append] at HH
    cases he : run m n blank with
    | none => simp [he] at HH
    | some c => rfl

#print axioms scan
#print axioms advance
#print axioms never
end BB6.Agent50OneLF34119
