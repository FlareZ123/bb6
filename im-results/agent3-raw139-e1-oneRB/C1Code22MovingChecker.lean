import C1Code22MovingRoot

namespace BB6.Agent3C1Code22MovingRoot
open C9Pair
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Local instruction: write bit, direction right?, arrival state. -/
def instr (q : Q) (a : Bool) : Option (Bool × Bool × Q) :=
  match q,a with
  | .A,false => some (true,true,.B)
  | .A,true => some (false,true,.E)
  | .B,false => some (true,true,.C)
  | .B,true => some (false,true,.F)
  | .C,false => some (true,false,.D)
  | .C,true => some (true,false,.F)
  | .D,false => none
  | .D,true => some (false,false,.E)
  | .E,false => some (true,true,.A)
  | .E,true => some (true,true,.B)
  | .F,false => some (true,false,.E)
  | .F,true => some (false,false,.C)

theorem instr_left (q : Q) (a b : Bool) (p : Q)
    (h : instr q a = some (b,false,p)) (l w : Stream) :
    run 1 (atR q l (push a w)) = some ⟨p,pop l,l 0,push b w⟩ := by
  cases q <;> cases a <;> simp [instr] at h <;> rcases h with ⟨rfl,rfl⟩ <;> rfl

theorem instr_right (q : Q) (a b : Bool) (p : Q)
    (h : instr q a = some (b,true,p)) (l w : Stream) :
    run 1 (atR q l (push a w)) = some (atR p (push b l) w) := by
  cases q <;> cases a <;> simp [instr] at h <;> rcases h with ⟨rfl,rfl⟩ <;> rfl

/-- Execute a single parent-cell excursion; a right move consumes exactly
    one completed child excursion. Structural recursion on child history. -/
def cellRun (q : Q) (a : Bool) (r : List (Q × Q)) :
    Option (Q × Bool × List (Q × Q)) :=
  match instr q a with
  | none => none
  | some (b,false,p) => some (p,b,r)
  | some (b,true,p) =>
    match r with
    | [] => none
    | (u,v)::s => if u=p then cellRun v b s else none

theorem cellRun_sound (r : List (Q × Q)) (q p : Q) (a b : Bool)
    (s : List (Q × Q)) (w z : Stream)
    (hc : cellRun q a r = some (p,b,s)) (hr : RChain r w z) :
    ∃ mid n, 0 < n ∧
      (∀ l : Stream, run n (atR q l (push a w)) =
        some ⟨p,pop l,l 0,push b mid⟩) ∧ RChain s mid z := by
  induction r generalizing q p a b s w z with
  | nil =>
    cases hi : instr q a with
    | none => simp [cellRun,hi] at hc
    | some v =>
      rcases v with ⟨c,d,t⟩
      cases d
      · simp [cellRun,hi] at hc
        rcases hc with ⟨rfl,rfl,rfl⟩
        exact ⟨w,1,by decide,(fun l => instr_left q a c t hi l w),hr⟩
      · simp [cellRun,hi] at hc
  | cons v r ih =>
    rcases v with ⟨u,v⟩
    cases hi : instr q a with
    | none => simp [cellRun,hi] at hc
    | some x =>
      rcases x with ⟨c,d,t⟩
      cases d
      · simp [cellRun,hi] at hc
        rcases hc with ⟨rfl,rfl,rfl⟩
        exact ⟨w,1,by decide,(fun l => instr_left q a c t hi l w),hr⟩
      · by_cases he : u=t
        · subst u
          rw [cellRun,hi] at hc
          simp only [if_pos rfl] at hc
          rcases hr with ⟨w1,n1,hn1,h1,hr⟩
          obtain ⟨mid,n2,hn2,h2,hs⟩ := ih v p c b s w1 z hc hr
          refine ⟨mid,1+(n1+n2),by omega,?_,hs⟩
          intro l
          have hleft : run n1 (atR t (push c l) w) = some (atR v l (push c w1)) :=
            h1 (push c l)
          exact join (instr_right q a c t hi l w) (join hleft (h2 l))
        · simp [cellRun,hi,he] at hc

/-- All parent excursions must finish, and the entire child history must
    be consumed. No bounded-time claim about the actual right ray is used. -/
def localCheck (p r : List (Q × Q)) (a b : Bool) : Bool :=
  match p with
  | [] => r.isEmpty && (a==b)
  | (u,v)::p' =>
    match cellRun u a r with
    | none => false
    | some (q,c,r') => decide (q=v) && localCheck p' r' c b

theorem localCheck_sound (p r : List (Q × Q)) (a b : Bool)
    (w z : Stream) (hc : localCheck p r a b = true) (hr : RChain r w z) :
    RChain p (push a w) (push b z) := by
  induction p generalizing r a b w z with
  | nil =>
    simp [localCheck] at hc
    rcases hc with ⟨rfl,rfl⟩
    change w = z at hr
    subst z
    rfl
  | cons v p ih =>
    rcases v with ⟨u,v⟩
    cases he : cellRun u a r with
    | none => simp [localCheck,he] at hc
    | some x =>
      rcases x with ⟨q,c,r'⟩
      simp [localCheck,he] at hc
      obtain ⟨hq,hc⟩ := hc
      subst q
      obtain ⟨mid,n,hn,h,hs⟩ := cellRun_sound r u v a c r' w z he hr
      exact ⟨push c mid,n,hn,h,ih r' c b mid z hc hs⟩

/-- A finite word path through a family of crossing histories. -/
inductive Path (H : Nat → List (Q × Q)) :
    Nat → Nat → List Bool → List Bool → Prop
  | nil (t : Nat) : Path H t t [] []
  | cons {t u v : Nat} {a b : Bool} {w z : List Bool} :
      localCheck (H t) (H u) a b = true →
      Path H u v w z → Path H t v (a::w) (b::z)

theorem Path.append {H : Nat → List (Q × Q)} {t u v : Nat}
    {w z w' z' : List Bool} (h : Path H t u w z) (h' : Path H u v w' z') :
    Path H t v (w++w') (z++z') := by
  induction h with
  | nil => exact h'
  | cons he hp ih => exact .cons he (ih h')

def repeatWord (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ repeatWord w n

theorem Path.repeat {H : Nat → List (Q × Q)} {t : Nat} {w z : List Bool}
    (h : Path H t t w z) (n : Nat) :
    Path H t t (repeatWord w n) (repeatWord z n) := by
  induction n with
  | zero => exact .nil t
  | succ n ih => exact h.append ih

theorem Path.sound {H : Nat → List (Q × Q)} {t u : Nat} {w z : List Bool}
    (h : Path H t u w z) (s s' : Stream) (hr : RChain (H u) s s') :
    RChain (H t) (pre w s) (pre z s') := by
  induction h with
  | nil => exact hr
  | cons he hp ih => exact localCheck_sound _ _ _ _ _ _ he (ih hr)

/-- Explicit path witness: one destination history ID per scanned cell. -/
def checkPath (H : Nat → List (Q × Q)) (t u : Nat)
    (w z : List Bool) (ids : List Nat) : Bool :=
  match w,z,ids with
  | [],[],[] => t==u
  | a::w,b::z,v::ids => localCheck (H t) (H v) a b && checkPath H v u w z ids
  | _,_,_ => false

theorem checkPath_sound (H : Nat → List (Q × Q)) (w z : List Bool)
    (t u : Nat) (ids : List Nat) (h : checkPath H t u w z ids = true) :
    Path H t u w z := by
  induction w generalizing z t ids with
  | nil =>
    cases z <;> cases ids <;> simp [checkPath] at h
    subst u
    exact .nil t
  | cons a w ih =>
    cases z with
    | nil => simp [checkPath] at h
    | cons b z =>
      cases ids with
      | nil => simp [checkPath] at h
      | cons v ids =>
        simp [checkPath] at h
        exact .cons h.1 (ih z v ids h.2)

theorem repeat_slide (u v a : List Bool) (h : u++a=a++v) (n : Nat) :
    repeatWord u n ++ a = a ++ repeatWord v n := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    simp only [repeatWord,List.append_assoc,ih]
    rw [← List.append_assoc,h,List.append_assoc]

theorem pre_zero_pad (w : List Bool) (n : Nat) :
    bits (w ++ List.replicate n false) = bits w := by
  have h : pre (List.replicate n false) BB6.Agent13.Box33BinaryCounter.zeros =
      BB6.Agent13.Box33BinaryCounter.zeros := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,pre,ih]
  simp only [bits,pre_append,h]

#print axioms localCheck_sound
#print axioms checkPath_sound
#print axioms Path.sound
end BB6.Agent3C1Code22MovingRoot
