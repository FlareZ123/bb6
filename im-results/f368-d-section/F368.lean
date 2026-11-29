import Std
set_option linter.unusedSimpArgs false

namespace F368

/-- Both stacks are little-endian natural numbers, with implicit infinite zeros. -/
structure Cfg where
  q : Nat
  l : Nat
  b : Nat
  r : Nat
  deriving DecidableEq, Repr

def mvR (c : Cfg) (w q : Nat) : Cfg := ⟨q, 2*c.l+w, c.r%2, c.r/2⟩
def mvL (c : Cfg) (w q : Nat) : Cfg := ⟨q, c.l/2, c.l%2, 2*c.r+w⟩

/-- Literal table 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD. -/
def step (c : Cfg) : Option Cfg :=
  match c.q, c.b with
  | 0, 0 => some (mvR c 1 1)
  | 0, 1 => some (mvR c 0 2)
  | 1, 0 => some (mvL c 0 0)
  | 1, 1 => some (mvR c 0 0)
  | 2, 0 => some (mvL c 0 3)
  | 2, 1 => some (mvR c 0 0)
  | 3, 0 => some (mvL c 1 4)
  | 4, 0 => some (mvL c 0 5)
  | 4, 1 => some (mvL c 1 1)
  | 5, 0 => some (mvL c 1 0)
  | 5, 1 => some (mvL c 1 3)
  | _, _ => none

def run : Nat → Cfg → Option Cfg
  | 0, c => some c
  | n+1, c => (step c).bind (run n)

def D (l r : Nat) : Cfg := ⟨3,l,0,r⟩
def A (l r : Nat) : Cfg := ⟨0,l,r%2,r/2⟩

theorem run_add (m n : Nat) (c : Cfg) :
    run (m+n) c = (run m c).bind (run n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]
    simp only [run]
    cases step c with
    | none => rfl
    | some d => exact ih d

/-- A scanning two cells advances exactly two transitions if the second is one. -/
theorem a_pair (l r : Nat) (h : r/2%2 = 1) :
    run 2 (A l r) = some (A (4*l+2*(1-r%2)) (r/4)) := by
  have hb : r%2 = 0 ∨ r%2 = 1 := by omega
  rcases hb with hb|hb <;> simp [run, step, A, mvR, mvL, hb, h] <;> congr 2 <;> omega

/-- Otherwise A returns to D, after two or four live transitions. -/
theorem a_stop (l r : Nat) (h : r/2%2 = 0) :
    run (if r%2 = 0 then 4 else 2) (A l r) = some (D l (r/2)) := by
  have hb : r%2 = 0 ∨ r%2 = 1 := by omega
  rcases hb with hb|hb <;> simp [run, step, A, D, mvR, mvL, hb, h] <;> congr 2 <;> omega

private theorem div8 (u i : Nat) : (8*u+i)/2 = 4*u+i/2 := by omega
private theorem mod8 (u i : Nat) : (8*u+i)%2 = i%2 := by omega
private theorem div4 (u i : Nat) : (4*u+i)/2 = 2*u+i/2 := by omega
private theorem mod4 (u i : Nat) : (4*u+i)%2 = i%2 := by omega
private theorem div2 (u i : Nat) : (2*u+i)/2 = u+i/2 := by omega
private theorem mod2 (u i : Nat) : (2*u+i)%2 = i%2 := by omega
private theorem div8z (u : Nat) : (8*u)/2 = 4*u := by omega
private theorem mod8z (u : Nat) : (8*u)%2 = 0 := by omega
private theorem div4z (u : Nat) : (4*u)/2 = 2*u := by omega
private theorem mod4z (u : Nat) : (4*u)%2 = 0 := by omega
private theorem div2z (u : Nat) : (2*u)/2 = u := by omega
private theorem mod2z (u : Nat) : (2*u)%2 = 0 := by omega

/-- A return from D on 010 (nearest-left cell first). -/
theorem d010 (u r : Nat) : run 3 (D (8*u+2) r) = some (D u (8*r+5)) := by
  simp [run,step,D,mvR,mvL,div8,mod8,div4,mod4,div2,mod2,div8z,mod8z,div4z,mod4z,div2z,mod2z] <;> congr 2 <;> omega

/-- The unique terminal pattern at a D-section. D1 is reached in 3 live steps. -/
theorem d011 (u r : Nat) : run 3 (D (8*u+6) r) = some ⟨3,u,1,8*r+5⟩ := by
  simp [run,step,D,mvR,mvL,div8,mod8,div4,mod4,div2,mod2,div8z,mod8z,div4z,mod4z,div2z,mod2z] <;> congr 2 <;> omega

theorem d100 (u r : Nat) : run 7 (D (8*u+1) r) = some (D u (8*r+6)) := by
  simp [run,step,D,mvR,mvL,div8,mod8,div4,mod4,div2,mod2,div8z,mod8z,div4z,mod4z,div2z,mod2z] <;> congr 2 <;> omega

theorem d101 (u r : Nat) : run 5 (D (8*u+5) r) = some (D u (8*r+6)) := by
  simp [run,step,D,mvR,mvL,div8,mod8,div4,mod4,div2,mod2,div8z,mod8z,div4z,mod4z,div2z,mod2z] <;> congr 2 <;> omega

theorem d11 (u r : Nat) : run 5 (D (4*u+3) r) = some (A (8*u) r) := by
  simp [run,step,D,A,mvR,mvL,div8,mod8,div4,mod4,div2,mod2,div8z,mod8z,div4z,mod4z,div2z,mod2z] <;> omega

theorem d000 (u r : Nat) : run 7 (D (8*u) r) = some (A (16*u+10) r) := by
  simp [run,step,D,A,mvR,mvL,div8,mod8,div4,mod4,div2,mod2,div8z,mod8z,div4z,mod4z,div2z,mod2z] <;> congr 2 <;> omega

theorem d001 (u r : Nat) : run 7 (D (8*u+4) r) = some (A (16*u+2) r) := by
  simp [run,step,D,A,mvR,mvL,div8,mod8,div4,mod4,div2,mod2,div8z,mod8z,div4z,mod4z,div2z,mod2z] <;> congr 2 <;> omega

theorem blank_to_d : run 4 ⟨0,0,0,0⟩ = some (D 0 0) := by decide

def sweep (l r : Nat) : Nat × Nat × Nat :=
  if h : r/2%2 = 1 then
    let (l',r',n) := sweep (4*l+2*(1-r%2)) (r/4)
    (l',r',n+2)
  else (l,r/2,if r%2 = 0 then 4 else 2)
termination_by r
decreasing_by omega

theorem sweep_correct (l r : Nat) :
    run (sweep l r).2.2 (A l r) = some (D (sweep l r).1 (sweep l r).2.1) := by
  rw [sweep]
  split
  next h =>
    have hdec : r/4 < r := by omega
    let l' := 4*l+2*(1-r%2)
    have ih := sweep_correct l' (r/4)
    cases he : sweep l' (r/4) with
    | mk x p =>
      rcases p with ⟨y,n⟩
      simp [he,l'] at ih ⊢
      rw [show n+2=2+n by omega, run_add, a_pair l r h]
      exact ih
  next h =>
    have h0 : r/2%2=0 := by omega
    exact a_stop l r h0
termination_by r


/-- Attach the cost of the initial left excursion to the returning A sweep. -/
def swept (l r k : Nat) : Nat × Nat × Nat :=
  let (l',r',n) := sweep l r
  (l',r',k+n)

/-- A total computable D-section map. None represents a D1 query after three
live transitions; a successful return carries the exact primitive cost. -/
def sectionStep (l r : Nat) : Option (Nat × Nat × Nat) :=
  match l%8 with
  | 0 => some (swept (16*(l/8)+10) r 7)
  | 1 => some (l/8,8*r+6,7)
  | 2 => some (l/8,8*r+5,3)
  | 3 => some (swept (8*(l/4)) r 5)
  | 4 => some (swept (16*(l/8)+2) r 7)
  | 5 => some (l/8,8*r+6,5)
  | 6 => none
  | _ => some (swept (8*(l/4)) r 5)

theorem swept_correct (c : Cfg) (l r k : Nat)
    (h : run k c = some (A l r)) :
    run (swept l r k).2.2 c = some (D (swept l r k).1 (swept l r k).2.1) := by
  have hs := sweep_correct l r
  cases he : sweep l r with
  | mk x p =>
    rcases p with ⟨y,n⟩
    simp [swept,he] at hs ⊢
    rw [run_add,h]
    exact hs

theorem sweep_pos (l r : Nat) : 0 < (sweep l r).2.2 := by
  rw [sweep]
  split
  next h =>
    generalize sweep (4*l+2*(1-r%2)) (r/4) = t
    rcases t with ⟨x,y,n⟩
    simp
  next h => split <;> simp

theorem swept_pos (l r k : Nat) : k ≤ (swept l r k).2.2 := by
  unfold swept
  generalize sweep l r = t
  rcases t with ⟨x,y,n⟩
  simp

theorem macro_cases (l : Nat) : l%8=0 ∨ l%8=1 ∨ l%8=2 ∨ l%8=3 ∨ l%8=4 ∨ l%8=5 ∨ l%8=6 ∨ l%8=7 := by omega

theorem macro_correct (l r : Nat) (t : Nat × Nat × Nat) (h : sectionStep l r = some t) :
    run t.2.2 (D l r) = some (D t.1 t.2.1) ∧ 0 < t.2.2 := by
  rcases macro_cases l with h0|h1|h2|h3|h4|h5|h6|h7
  · have hl : l = 8*(l/8) := by omega
    simp [sectionStep,h0] at h
    subst t
    constructor
    · apply swept_correct
      conv => lhs; arg 2; arg 1; rw [hl]
      exact d000 (l/8) r
    · have := swept_pos (16*(l/8)+10) r 7
      omega
  · have hl : l = 8*(l/8)+1 := by omega
    simp [sectionStep,h1] at h
    subst t
    constructor
    · conv => lhs; arg 2; arg 1; rw [hl]
      exact d100 (l/8) r
    · simp
  · have hl : l = 8*(l/8)+2 := by omega
    simp [sectionStep,h2] at h
    subst t
    constructor
    · conv => lhs; arg 2; arg 1; rw [hl]
      exact d010 (l/8) r
    · simp
  · have hl : l = 4*(l/4)+3 := by omega
    simp [sectionStep,h3] at h
    subst t
    constructor
    · apply swept_correct
      conv => lhs; arg 2; arg 1; rw [hl]
      exact d11 (l/4) r
    · have := swept_pos (8*(l/4)) r 5
      omega
  · have hl : l = 8*(l/8)+4 := by omega
    simp [sectionStep,h4] at h
    subst t
    constructor
    · apply swept_correct
      conv => lhs; arg 2; arg 1; rw [hl]
      exact d001 (l/8) r
    · have := swept_pos (16*(l/8)+2) r 7
      omega
  · have hl : l = 8*(l/8)+5 := by omega
    simp [sectionStep,h5] at h
    subst t
    constructor
    · conv => lhs; arg 2; arg 1; rw [hl]
      exact d101 (l/8) r
    · simp
  · simp [sectionStep,h6] at h
  · have hl : l = 4*(l/4)+3 := by omega
    simp [sectionStep,h7] at h
    subst t
    constructor
    · apply swept_correct
      conv => lhs; arg 2; arg 1; rw [hl]
      exact d11 (l/4) r
    · have := swept_pos (8*(l/4)) r 5
      omega

theorem macro_none_iff (l r : Nat) : sectionStep l r = none ↔ l%8=6 := by
  rcases macro_cases l with h|h|h|h|h|h|h|h <;> simp [sectionStep,h]

theorem macro_stop (l r : Nat) (h : sectionStep l r = none) : run 4 (D l r) = none := by
  have hr := (macro_none_iff l r).mp h
  have hl : l = 8*(l/8)+6 := by omega
  rw [show 4=3+1 by decide,run_add]
  have h3 : run 3 (D l r) = some ⟨3,l/8,1,8*r+5⟩ := by
    conv => lhs; arg 2; arg 1; rw [hl]
    exact d011 (l/8) r
  rw [h3]
  rfl

/-- Iterate the section map, dropping only the exact time annotation. -/
def sections : Nat → Nat → Nat → Option (Nat × Nat)
  | 0,l,r => some (l,r)
  | n+1,l,r => (sectionStep l r).bind (fun t => sections n t.1 t.2.1)

theorem sections_none (n l r : Nat) (h : sections n l r = none) :
    ∃ k, run k (D l r) = none := by
  induction n generalizing l r with
  | zero => simp [sections] at h
  | succ n ih =>
    simp only [sections] at h
    cases he : sectionStep l r with
    | none => exact ⟨4,macro_stop l r he⟩
    | some t =>
      rw [he] at h
      obtain ⟨k,hk⟩ := ih t.1 t.2.1 h
      refine ⟨t.2.2+k,?_⟩
      rw [run_add,(macro_correct l r t he).1]
      exact hk

theorem sections_some (n l r x y : Nat) (h : sections n l r = some (x,y)) :
    ∃ k, n ≤ k ∧ run k (D l r) = some (D x y) := by
  induction n generalizing l r with
  | zero =>
    simp [sections] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    simp only [sections] at h
    cases he : sectionStep l r with
    | none => simp [he] at h
    | some t =>
      rw [he] at h
      obtain ⟨k,hle,hk⟩ := ih t.1 t.2.1 h
      have hc := macro_correct l r t he
      refine ⟨t.2.2+k,by omega,?_⟩
      rw [run_add,hc.1]
      exact hk

theorem run_none_mono (c : Cfg) (n k : Nat) (h : run n c = none) (hle : n ≤ k) :
    run k c = none := by
  rw [show k=n+(k-n) by omega,run_add,h]
  rfl

theorem d_halts_iff (l r : Nat) : (∃ k, run k (D l r) = none) ↔
    ∃ n, sections n l r = none := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    cases hs : sections k l r with
    | none => rfl
    | some t =>
      rcases t with ⟨x,y⟩
      obtain ⟨j,hkj,hj⟩ := sections_some k l r x y hs
      rw [run_none_mono _ _ _ hk hkj] at hj
      contradiction
  · rintro ⟨n,hn⟩
    exact sections_none n l r hn

/-- The actual blank run halts iff the total integer-section orbit hits its
unique terminal residue. This is a reduction, not a nonhalting verdict. -/
theorem blank_halts_iff : (∃ k, run k ⟨0,0,0,0⟩ = none) ↔
    ∃ n, sections n 0 0 = none := by
  rw [←d_halts_iff]
  constructor
  · rintro ⟨k,hk⟩
    have hle : 4 ≤ k := by
      by_cases hn : 4 ≤ k
      · exact hn
      · have hh : k ≤ 4 := by omega
        have h4 := run_none_mono _ _ _ hk hh
        rw [blank_to_d] at h4
        contradiction
    refine ⟨k-4,?_⟩
    rw [show k=4+(k-4) by omega,run_add,blank_to_d] at hk
    exact hk
  · rintro ⟨k,hk⟩
    refine ⟨4+k,?_⟩
    rw [run_add,blank_to_d]
    exact hk

#print axioms macro_correct
#print axioms macro_stop
#print axioms blank_halts_iff

end F368
