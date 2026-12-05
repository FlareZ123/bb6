import Lean

namespace ChecksumCore
abbrev F4 := Fin 4
def add (a b : F4) : F4 := ⟨(Nat.xor a.val b.val) % 4, Nat.mod_lt _ (by decide)⟩
def w (a : F4) : F4 := match a.val with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 1
def wi (a : F4) : F4 := w (w a)
def bit (a : Bool) : F4 := if a then 1 else 0
def pot (q : Fin 6) : F4 := match q.val with
  | 0 | 1 | 5 => 2
  | 2 => 1
  | _ => 0
def left : List Bool → F4
  | [] => 0
  | b::bs => add (bit b) (wi (left bs))
def right : List Bool → F4
  | [] => 0
  | b::bs => add (bit b) (w (right bs))
structure Move where
  write : Bool
  right : Bool
  next : Fin 6
structure Z where
  q : Fin 6
  l : List Bool
  r : List Bool
def move (m : Move) (z : Z) : Z :=
  if m.right then ⟨m.next,z.r.headD false::m.write::z.l.tail,z.r.tail⟩
  else ⟨m.next,z.l.tail,m.write::z.r⟩
def table (lc : Bool) (q : Fin 6) (a : Bool) : Option Move :=
  match q.val,a with
  | 0,false => some ⟨true,true,1⟩
  | 0,true => some ⟨false,false,2⟩
  | 1,false => some ⟨false,true,2⟩
  | 1,true => some ⟨false,true,1⟩
  | 2,false => some ⟨true,false,3⟩
  | 2,true => some ⟨false,true,4⟩
  | 3,false => some ⟨false,false,4⟩
  | 3,true => some ⟨false,false,5⟩
  | 4,false => some ⟨true,false,0⟩
  | 4,true => some ⟨false,false,1⟩
  | 5,false => if lc then some ⟨true,false,2⟩ else some ⟨true,true,0⟩
  | _,_ => none
def localLaw (q : Fin 6) (a : Bool) (m : Move) : Prop :=
  add (add (bit a) (bit m.write))
    (add (pot q) ((if m.right then w else wi) (pot m.next))) = 0

instance (q : Fin 6) (a : Bool) (m : Move) : Decidable (localLaw q a m) := by unfold localLaw; infer_instance

def check (lc : Bool) (q : Fin 6) (a : Bool) : Bool :=
  match table lc q a with
  | none => true
  | some m => decide (localLaw q a m)

theorem tableCheck : ∀ (lc : Bool) (q : Fin 6) (a : Bool), check lc q a = true := by decide

def rel (z : Z) : F4 := add (add (left z.l) (w (right z.r))) (pot z.q)
theorem leftSplit (l : List Bool) :
  left l = add (bit (l.headD false)) (wi (left l.tail)) := by cases l <;> rfl
theorem rightSplit (r : List Bool) :
  right r = add (bit (r.headD false)) (w (right r.tail)) := by cases r <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rightLaw : ∀ (a b wr : Bool) (L R c c' : F4),
    add (add (bit a) (bit wr)) (add c (w c')) = 0 →
    add (add (add (bit b) (wi (add (bit wr) (wi L)))) (w R)) c'
    = wi (add (add (add (bit a) (wi L)) (w (add (bit b) (w R)))) c) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leftLaw : ∀ (a wr : Bool) (L R c c' : F4),
    add (add (bit a) (bit wr)) (add c (wi c')) = 0 →
    add (add L (w (add (bit wr) (w R)))) c'
    = w (add (add (add (bit a) (wi L)) (w R)) c) := by decide

theorem transfer (z : Z) (m : Move) (h : localLaw z.q (z.l.headD false) m) :
    rel (move m z) = (if m.right then wi else w) (rel z) := by
  cases hd : m.right
  · simp only [move, hd, Bool.false_eq_true, ite_false, rel, right]
    rw [leftSplit z.l]
    exact leftLaw _ _ _ _ _ _ (by simpa [localLaw,hd] using h)
  · simp only [move, hd, ite_true, rel, left]
    rw [leftSplit z.l, rightSplit z.r]
    exact rightLaw _ _ _ _ _ _ _ (by simpa [localLaw,hd] using h)

def step (lc : Bool) (z : Z) : Option Z :=
  (table lc z.q (z.l.headD false)).map (fun m => move m z)
theorem stepNonzero (lc : Bool) (z z' : Z) (h : step lc z = some z') (hn : rel z ≠ 0) : rel z' ≠ 0 := by
  unfold step at h
  cases ht : table lc z.q (z.l.headD false) with
  | none => rw [ht] at h; contradiction
  | some m =>
    rw [ht] at h
    have he : move m z = z' := Option.some.inj h
    have hc := tableCheck lc z.q (z.l.headD false)
    have hl : localLaw z.q (z.l.headD false) m := by unfold check at hc; rw [ht] at hc; exact of_decide_eq_true hc
    rw [← he, transfer z m hl]
    have hfin : ∀ (d : Bool) (x : F4), x ≠ 0 → (if d then wi else w) x ≠ 0 := by decide
    exact hfin _ _ hn

def run (lc : Bool) : Nat → Z → Option Z
  | 0,z => some z
  | n+1,z => (step lc z).bind (run lc n)
theorem runNonzero (lc : Bool) (n : Nat) (z z' : Z) (h : run lc n z = some z') (hn : rel z ≠ 0) : rel z' ≠ 0 := by
  induction n generalizing z z' with
  | zero =>
    simp [run] at h
    subst z'
    exact hn
  | succ n ih =>
    cases hs : step lc z with
    | none => simp [run,hs] at h
    | some u =>
      apply ih u z'
      · simpa [run,hs] using h
      · exact stepNonzero lc z u hs hn

def blank : Z := ⟨0,[],[]⟩
theorem blankNonzero (lc : Bool) (n : Nat) (z : Z) (h : run lc n blank = some z) : rel z ≠ 0 :=
  runNonzero lc n blank z h (by decide)

#print axioms blankNonzero

def gap (g : Nat) : List Bool := List.replicate g false ++ [true]
def gaps : List Nat → List Bool
  | [] => []
  | g::G => gap g ++ gaps G
def powi : Nat → F4 → F4
  | 0,x => x
  | n+1,x => wi (powi n x)
def hash : List Nat → F4
  | [] => 0
  | g::G => powi (g+1) (add 1 (hash G))
theorem wiPow (n : Nat) (x : F4) : wi (powi n x) = powi n (wi x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powi,ih]
theorem leftZeros (n : Nat) (L : List Bool) :
    left (List.replicate n false ++ L) = powi n (left L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,left,ih,powi]
    have h : ∀ x : F4, add (bit false) x = x := by decide
    rw [h]
theorem hashEq (G : List Nat) : wi (left (gaps G)) = hash G := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    simp only [gaps,gap,List.append_assoc,List.singleton_append,leftZeros,left,hash,← ih]
    change wi (powi g (add 1 (wi (left (gaps G))))) = powi (g+1) (add 1 (wi (left (gaps G))))
    rfl
def canonical (G : List Nat) : Z := ⟨0,true::gaps G,[true,false,true]⟩
theorem canonRel (G : List Nat) : rel (canonical G) = hash G := by
  rw [← hashEq]
  change add (add (add 1 (wi (left (gaps G)))) (w (right [true,false,true]))) (pot 0) = wi (left (gaps G))
  exact (by decide : ∀ x : F4, add (add (add 1 (wi x)) (w (right [true,false,true]))) (pot 0) = wi x) _
theorem blankCanonicalNonzero (lc : Bool) (n : Nat) (G : List Nat)
    (h : run lc n blank = some (canonical G)) : hash G ≠ 0 := by
  rw [← canonRel]
  exact blankNonzero lc n _ h
#print axioms blankCanonicalNonzero
end ChecksumCore
