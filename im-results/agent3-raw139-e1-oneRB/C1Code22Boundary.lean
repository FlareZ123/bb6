import ExcursionCounterSource
namespace BB6.Agent3C1Code22
open BB6Coverage BB6Coverage.FAR
open BB6.Agent3ExcursionCounter (ZConfig zstep zrun)
def machine : PartialMachine := fromCodes [7,17,11,21,14,22,24,16,3,7,18,8]
def cfg (q : Fin 6) (l r : List Bool) : ZConfig := ⟨q,l,r⟩
def back (q : Fin 6) (l r : List Bool) : ZConfig := cfg q l.tail (l.headD false::r)
inductive Good : List Bool → Prop
  | nil : Good []
  | one {l} : Good l → Good (true::l)
  | zeroOne {l} : Good l → Good (false::true::l)

theorem Good.tail {l : List Bool} (h : Good l) : Good l.tail := by
  cases h with
  | nil => exact .nil
  | one h => exact h
  | zeroOne h => exact .one h

structure Outcome where
  steps : Nat
  config : ZConfig
  hole : Bool

def ret (n : Nat) (l r : List Bool) : Outcome := ⟨n,cfg 4 l r,false⟩
def bad (n : Nat) (l r : List Bool) : Outcome := ⟨n,cfg 3 l r,true⟩
def add (n : Nat) (o : Outcome) : Outcome := {o with steps := n+o.steps}
def sweep : Bool → List Bool → List Bool → Outcome
  | f,[],r => if f then ret 1 [] (false::true::r) else bad 1 [] (false::true::r)
  | f,false::l,r =>
    if f then ret 1 l.tail (l.headD false::true::r)
    else if l.headD false then ret 2 l.tail.tail (l.tail.headD false::false::true::r)
    else bad 1 l.tail (l.headD false::true::r)
  | f,true::l,r => add 1 (sweep (!f) l ((if f then false else true)::r))

theorem run_add (p : PartialMachine) (n m : Nat) (z : ZConfig) :
    zrun p (n+m) z = (zrun p n z).bind (zrun p m) := by
  induction m with
  | zero => cases h : zrun p n z <;> simp [zrun,h]
  | succ m ih => rw [Nat.add_succ,zrun,ih]; cases h : zrun p n z <;> simp [zrun,h]

theorem sweep_sound (f : Bool) (l r : List Bool) :
    zrun machine (sweep f l r).steps (back (if f then 5 else 2) l r) =
      some (sweep f l r).config := by
  induction l generalizing f r with
  | nil => cases f <;> rfl
  | cons b l ih =>
    cases b with
    | false => cases l with
      | nil => cases f <;> rfl
      | cons b l => cases b <;> cases f <;> rfl
    | true =>
      cases f <;> simp only [sweep,add] <;> rw [run_add] <;>
        change (zrun machine _ (back _ l (_::r))) = _ <;>
        exact ih _ _

theorem sweep_good (f : Bool) {l : List Bool} (h : Good l) (r : List Bool) :
    (sweep f l r).hole = false → Good (sweep f l r).config.left := by
  induction h generalizing f r with
  | nil => cases f <;> simp [sweep,ret,bad,cfg,Good.nil]
  | one h ih => cases f <;> exact ih _ _
  | zeroOne h =>
    cases f <;> intro _
    · exact h.tail
    · exact h

def pureOnes : List Bool → Bool
  | [] => true
  | b::l => b && pureOnes l

theorem sweep_hole (f : Bool) {l : List Bool} (h : Good l) (r : List Bool) :
    (sweep f l r).hole = (pureOnes l && (f == (l.length % 2 == 1))) := by
  induction h generalizing f r with
  | nil => cases f <;> rfl
  | zeroOne h => cases f <;> rfl
  | @one l h ih =>
    have hp : l.length % 2 = 0 ∨ l.length % 2 = 1 := by omega
    have hp' : (l.length+1)%2 = 1 - l.length%2 := by omega
    cases f <;> simp only [sweep,add,Bool.not_false,Bool.not_true,pureOnes,Bool.true_and,List.length_cons] <;>
      rw [ih,hp'] <;> rcases hp with hp|hp <;> simp [hp]

theorem sweep_positive (f : Bool) (l r : List Bool) : 0 < (sweep f l r).steps := by
  induction l generalizing f r with
  | nil => cases f <;> simp [sweep,ret,bad]
  | cons b l ih =>
    cases b <;> cases f <;> simp [sweep,add,ret,bad] <;> try omega
    split <;> simp

theorem sweep_bound (f : Bool) (l r : List Bool) : (sweep f l r).steps ≤ l.length+2 := by
  induction l generalizing f r with
  | nil => cases f <;> simp [sweep,ret,bad]
  | cons b l ih =>
    cases b <;> cases f <;> simp [sweep,add,ret,bad] <;> try omega
    · split <;> simp <;> omega
    · have h := ih true (true::r); omega
    · have h := ih false (false::r); omega

-- The nine cylinders partition right rays after padding with four zeros.
inductive Case : List Bool → Type where
  | a (r) : Case (false::true::r)
  | b (r) : Case (false::false::false::false::r)
  | c (r) : Case (false::false::true::false::r)
  | d (r) : Case (false::false::true::true::r)
  | e (r) : Case (true::false::false::r)
  | f (r) : Case (true::true::false::r)
  | g (r) : Case (true::true::true::r)
  | h (r) : Case (true::false::true::r)
  | i (r) : Case (false::false::false::true::r)

def returnStep (l : List Bool) : {r : List Bool} → Case r → Outcome
  | _, .a r => ret 2 (false::true::l) r
  | _, .b r => ret 5 (true::l) (true::false::true::r)
  | _, .c r => ret 4 (true::true::l) (false::true::r)
  | _, .d r => ret 6 l (true::false::true::false::r)
  | _, .e r => ret 4 l (true::false::true::r)
  | _, .f r => ret 3 (true::l) (false::true::r)
  | _, .g r => ret 5 l.tail (l.headD false::false::true::false::r)
  | _, .h r => add 5 (sweep true l (true::false::true::r))
  | _, .i r => add 7 (sweep false l (false::true::false::true::r))

theorem macro_sound (l : List Bool) {r : List Bool} (c : Case r) :
    zrun machine (returnStep l c).steps (cfg 4 l r) = some (returnStep l c).config := by
  cases c with
  | a r => rfl
  | b r => rfl
  | c r => rfl
  | d r => rfl
  | e r => rfl
  | f r => rfl
  | g r => rfl
  | h r => simp only [returnStep,add]; rw [run_add]; exact sweep_sound true l _
  | i r => simp only [returnStep,add]; rw [run_add]; exact sweep_sound false l _

theorem macro_good {l : List Bool} (h : Good l) {r : List Bool} (c : Case r) :
    (returnStep l c).hole = false → Good (returnStep l c).config.left := by
  cases c with
  | a r => intro _; exact .zeroOne h
  | b r => intro _; exact .one h
  | c r => intro _; exact .one (.one h)
  | d r => intro _; exact h
  | e r => intro _; exact h
  | f r => intro _; exact .one h
  | g r => intro _; exact h.tail
  | h r => exact sweep_good true h _
  | i r => exact sweep_good false h _

def dangerous (l : List Bool) : {r : List Bool} → Case r → Bool
  | _, .h _ => pureOnes l && (l.length%2 == 1)
  | _, .i _ => pureOnes l && (l.length%2 == 0)
  | _, _ => false

theorem macro_hole {l : List Bool} (h : Good l) {r : List Bool} (c : Case r) :
    (returnStep l c).hole = dangerous l c := by
  cases c <;> try rfl
  · rename_i s
    simpa [returnStep,add,dangerous] using sweep_hole true h (true::false::true::s)
  · have hp : l.length%2 = 0 ∨ l.length%2 = 1 := by omega
    rw [returnStep,add,sweep_hole false h]; rcases hp with hp|hp <;> simp [dangerous,hp]

theorem macro_positive (l : List Bool) {r : List Bool} (c : Case r) :
    0 < (returnStep l c).steps := by
  cases c <;> simp [returnStep,ret,add] <;> omega

theorem macro_bound (l : List Bool) {r : List Bool} (c : Case r) :
    (returnStep l c).steps ≤ l.length+9 := by
  cases c <;> simp [returnStep,ret,add] <;> try omega
  · rename_i s
    have h := sweep_bound true l (true::false::true::s); omega
  · rename_i s
    have h := sweep_bound false l (false::true::false::true::s); omega

theorem root : zrun machine 4 (cfg 0 [] []) = some (cfg 4 [] [true,false,true]) := rfl

def pad (r : List Bool) : List Bool := r ++ [false,false,false,false]

def classify : (r : List Bool) → 4 ≤ r.length → Case r
  | false::true::r, _ => .a r
  | false::false::false::false::r, _ => .b r
  | false::false::true::false::r, _ => .c r
  | false::false::true::true::r, _ => .d r
  | true::false::false::r, _ => .e r
  | true::true::false::r, _ => .f r
  | true::true::true::r, _ => .g r
  | true::false::true::r, _ => .h r
  | false::false::false::true::r, _ => .i r
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_,_], h => by simp at h
  | [_,_,_], h => by simp at h

def nextCase (r : List Bool) : Case (pad r) := classify (pad r) (by simp [pad])

theorem sweep_state (f : Bool) (l r : List Bool) :
    (sweep f l r).config.state = (if (sweep f l r).hole then 3 else 4) := by
  induction l generalizing f r with
  | nil => cases f <;> rfl
  | cons b l ih =>
    cases b <;> cases f <;> simp [sweep,add,ret,bad,cfg] <;> try rfl
    · split <;> rfl
    · exact ih true _
    · exact ih false _

theorem sweep_bad_read (f : Bool) (l r : List Bool) :
    (sweep f l r).hole = true → (sweep f l r).config.right.headD false = false := by
  induction l generalizing f r with
  | nil => cases f <;> simp [sweep,ret,bad,cfg]
  | cons b l ih =>
    cases b <;> cases f <;> simp [sweep,add,ret,bad,cfg]
    · split <;> simp_all
    · simpa using ih true (true::r)
    · simpa using ih false (false::r)

theorem macro_state (l : List Bool) {r : List Bool} (c : Case r) :
    (returnStep l c).config.state = (if (returnStep l c).hole then 3 else 4) := by
  cases c <;> try rfl
  · exact sweep_state true l _
  · exact sweep_state false l _

theorem macro_bad_read (l : List Bool) {r : List Bool} (c : Case r) :
    (returnStep l c).hole = true → (returnStep l c).config.right.headD false = false := by
  cases c <;> simp [returnStep,ret,add]
  · simpa using sweep_bad_read true l (true::false::true::‹List Bool›)
  · simpa using sweep_bad_read false l (false::true::false::true::‹List Bool›)

#print axioms macro_sound
#print axioms macro_good
#print axioms macro_hole
#print axioms macro_bound
#print axioms macro_state
#print axioms macro_bad_read
#print axioms root
end BB6.Agent3C1Code22
