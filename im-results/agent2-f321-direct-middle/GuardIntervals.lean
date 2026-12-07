import WordAffine
namespace BB6.Agent2F321WordAffine
structure Interval where
  lo : Int
  hi : Int
  deriving Repr

def Interval.Contains (I : Interval) (B : Int) : Prop := I.lo≤B ∧ B≤I.hi

def K (c : Coeff) (W : Int) : Int := (c.p+c.q)*W-c.offset

def GuardOK (l : Letter) (z : Int×Int) : Prop :=
  match l with
  | .high => z.2+1≤z.1
  | .far => 3*z.1≤z.2

def constrain (W : Int) (I : Interval) (c : Coeff) (l : Letter) : Interval :=
  match l with
  | .high =>
    let d := 2*c.p-1
    ⟨max I.lo ((2*K c W+c.cost+1+d-1)/d), I.hi⟩
  | .far => ⟨I.lo,min I.hi ((4*K c W+c.cost)/(4*c.p-1))⟩

theorem ceil_le_iff (a d b : Int) (hd : 0<d) :
    (a+d-1)/d≤b ↔ a≤d*b := by
  rw [Int.ediv_le_iff_le_mul hd]
  rw [Int.mul_comm b d]
  omega

theorem constrain_iff (W B : Int) (I : Interval) (c : Coeff) (l : Letter) (hp : 1≤c.p) :
    (constrain W I c l).Contains B ↔
      I.Contains B ∧ GuardOK l (eval c (B-W) W) := by
  have he : (eval c (B-W) W).1=c.p*B-K c W := by
    simp [eval,K,Int.mul_sub,Int.add_mul]
    omega
  have he' : (eval c (B-W) W).2=B+c.cost-(c.p*B-K c W) := by
    simp [eval,K,Int.mul_sub,Int.add_mul]
    omega
  cases l
  · simp only [constrain,Interval.Contains,GuardOK, Int.max_le]
    rw [ceil_le_iff _ _ _ (by omega : 0<2*c.p-1),he,he']
    simp only [Int.sub_mul,Int.mul_assoc,Int.one_mul]
    omega
  · simp only [constrain,Interval.Contains,GuardOK,Int.le_min]
    rw [Int.le_ediv_iff_mul_le (by omega : 0<4*c.p-1),he,he']
    simp only [Int.mul_sub,Int.mul_one]
    rw [show B*(4*c.p)=4*(c.p*B) by ac_rfl]
    omega

def IntGuarded : List Letter → Int×Int → Prop
  | [],_ => True
  | l::w,z => GuardOK l z ∧ IntGuarded w (step l z)

def guardBounds (W : Int) : List Letter → Coeff → Interval → Interval
  | [],_,I => I
  | l::w,c,I => guardBounds W w (advance c l) (constrain W I c l)

theorem advance_p_pos (c : Coeff) (l : Letter) (hp : 1≤c.p) :
    1≤(advance c l).p := by
  cases l <;> simp [advance] <;> omega

theorem bounds_iff (w : List Letter) (W B : Int) (c : Coeff) (I : Interval) (hp : 1≤c.p) :
    (guardBounds W w c I).Contains B ↔ I.Contains B ∧ IntGuarded w (eval c (B-W) W) := by
  induction w generalizing c I with
  | nil => simp [guardBounds,IntGuarded]
  | cons l w ih =>
    rw [guardBounds,ih _ _ (advance_p_pos c l hp),constrain_iff _ _ _ _ _ hp,advance_eval,IntGuarded]
    exact and_assoc

theorem initial_eval (B W : Int) : eval initial (B-W) W=(B-W,W) := by
  simp [eval,initial] <;> omega

theorem initial_bounds_iff (w : List Letter) (W B : Int) (I : Interval) :
    (guardBounds W w initial I).Contains B ↔ I.Contains B ∧ IntGuarded w (B-W,W) := by
  rw [bounds_iff _ _ _ _ _ (by decide),initial_eval]

#print axioms constrain_iff
#print axioms bounds_iff
#print axioms initial_bounds_iff
end BB6.Agent2F321WordAffine
