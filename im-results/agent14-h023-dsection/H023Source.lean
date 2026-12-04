import H023
import SparseBlankDelay

set_option linter.unusedSimpArgs false
namespace H023.Source
open BB6Coverage
open BB6.Agent13BlankDelay

/-- Literal in the November 29 roster (H023 member 1, Raw9). -/
def representative : Machine := fun (q,b) =>
  match q.val,b with
  | 0,false => some ⟨true,true,1⟩
  | 0,true  => some ⟨true,true,4⟩
  | 1,false => some ⟨false,true,2⟩
  | 1,true  => none
  | 2,false => some ⟨true,true,3⟩
  | 2,true  => some ⟨false,true,3⟩
  | 3,false => some ⟨true,false,4⟩
  | 3,true  => some ⟨false,false,5⟩
  | 4,false => some ⟨true,true,0⟩
  | 4,true  => some ⟨false,false,3⟩
  | 5,false => some ⟨true,false,2⟩
  | _,_     => some ⟨true,true,1⟩

/-- Selected weighted premise (H023 member 2, Raw10). -/
def selected : Machine := fun (q,b) =>
  match q.val,b with
  | 0,false => some ⟨true,true,1⟩
  | 0,true  => some ⟨true,false,3⟩
  | 1,false => some ⟨true,false,2⟩
  | 1,true  => some ⟨false,false,2⟩
  | 2,false => some ⟨true,true,4⟩
  | 2,true  => some ⟨false,true,0⟩
  | 3,false => some ⟨false,false,1⟩
  | 3,true  => none
  | 4,false => some ⟨true,false,5⟩
  | 4,true  => some ⟨false,true,2⟩
  | 5,false => some ⟨true,false,3⟩
  | _,_     => some ⟨true,false,4⟩

def repQ (q : Fin 6) : Q := match q.val with
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def selQ (q : Fin 6) : Q := match q.val with
  | 0 => .F | 1 => .C | 2 => .D | 3 => .B | 4 => .E | _ => .A

/-- Ignore absolute head location, preserving *both entire infinite rays*.
    The representative uses reflection; the selected literal does not. -/
def project (f : Fin 6 → Q) (flip : Bool) (c : Config) : Cfg :=
  ⟨f c.state,
   fun n => c.tape (if flip then c.head + (n:Int)+1 else c.head-(n:Int)-1),
   c.tape c.head,
   fun n => c.tape (if flip then c.head-(n:Int)-1 else c.head+(n:Int)+1)⟩

def moveRelative (q : Q) (w r : Bool) (c : Cfg) : Cfg :=
  if r then H023.right q w c else H023.left q w c

theorem project_move (f : Fin 6 → Q) (flip : Bool) (c : Config) (mv : Move) :
    project f flip (applyMove c mv) =
      moveRelative (f mv.next) mv.write (mv.right != flip) (project f flip c) := by
  rcases c with ⟨q,h,t⟩
  rcases mv with ⟨w,r,p⟩
  cases flip <;> cases r <;>
    simp only [project,applyMove,moveRelative,Bool.bne_false,Bool.bne_true,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,H023.left,H023.right,hd]
  all_goals congr 1
  all_goals try (funext n; cases n)
  all_goals try simp only [tl,cons]
  all_goals split <;> first | omega | rfl | congr 1 <;> omega

/-- State/write/direction action of the reflected H023 machine. -/
def action (q : Q) (b : Bool) : Option (Q × Bool × Bool) :=
  match q,b with
  | .A,false => some (.B,true,false)
  | .A,true  => some (.E,true,false)
  | .B,false => some (.C,false,false)
  | .B,true  => none
  | .C,false => some (.D,true,false)
  | .C,true  => some (.D,false,false)
  | .D,false => some (.E,true,true)
  | .D,true  => some (.F,false,true)
  | .E,false => some (.A,true,false)
  | .E,true  => some (.D,false,true)
  | .F,false => some (.C,true,true)
  | .F,true  => some (.B,true,false)

theorem action_step (c : Cfg) :
    H023.step c = (action c.q c.a).map (fun (q,w,r) => moveRelative q w r c) := by
  rcases c with ⟨q,l,a,r⟩
  cases q <;> cases a <;> rfl

def conjugates (m : Machine) (f : Fin 6 → Q) (flip : Bool) : Prop :=
  ∀ q b, (m (q,b)).map (fun mv => (f mv.next,mv.write,mv.right != flip)) =
    action (f q) b

theorem rep_conjugates : conjugates representative repQ true := by unfold conjugates; decide
theorem sel_conjugates : conjugates selected selQ false := by unfold conjugates; decide

theorem project_step (m : Machine) (f : Fin 6 → Q) (flip : Bool)
    (h : conjugates m f flip) (c : Config) :
    (rawStep m c).map (project f flip) = H023.step (project f flip c) := by
  rw [action_step]
  have he := h c.state (c.tape c.head)
  change _ = (action (f c.state) (c.tape c.head)).map _ 
  rw [← he]
  unfold rawStep
  cases hm : m (readSlot c) with
  | none => change m (c.state,c.tape c.head) = none at hm; simp [hm]
  | some mv =>
    change m (c.state,c.tape c.head) = some mv at hm
    simp only [readSlot,hm,Option.map_some]
    exact congrArg some (project_move f flip c mv)

theorem project_run (m : Machine) (f : Fin 6 → Q) (flip : Bool)
    (h : conjugates m f flip) (n : Nat) (c : Config) :
    (BB6Coverage.run m n c).map (project f flip) =
      H023.run n (project f flip c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega,run_append]
    change ((rawStep m c).bind (BB6Coverage.run m n)).map _ =
      H023.run (1+n) (project f flip c)
    rw [show 1+n=n+1 by omega,H023.run,← project_step m f flip h c]
    cases hs : rawStep m c with
    | none => rfl
    | some c' => exact ih c'

theorem rep_prefix :
    (BB6Coverage.run representative 3 BB6Coverage.blank).map (project repQ true) =
      some H023.seed := by
  rw [project_run _ _ _ rep_conjugates]
  exact H023.entry

theorem sel_prefix :
    (BB6Coverage.run selected 6 BB6Coverage.blank).map (project selQ false) =
      some H023.seed := by
  rw [project_run _ _ _ sel_conjugates]
  rfl

theorem projection_suffix (m : Machine) (f : Fin 6 → Q) (flip : Bool)
    (h : conjugates m f flip) (a : Nat)
    (hp : (BB6Coverage.run m a BB6Coverage.blank).map (project f flip) =
      some H023.seed) (n : Nat) :
    (BB6Coverage.run m (a+n) BB6Coverage.blank).map (project f flip) =
      H023.run n H023.seed := by
  rw [run_append]
  cases he : BB6Coverage.run m a BB6Coverage.blank with
  | none => simp [he] at hp
  | some c =>
    have hc : project f flip c = H023.seed := by simpa [he] using hp
    simpa only [Option.bind_some,hc] using project_run m f flip h n c

theorem rep_suffix (n : Nat) :
    (BB6Coverage.run representative (3+n) BB6Coverage.blank).map (project repQ true) =
      H023.run n H023.seed :=
  projection_suffix _ _ _ rep_conjugates 3 rep_prefix n

theorem sel_suffix (n : Nat) :
    (BB6Coverage.run selected (6+n) BB6Coverage.blank).map (project selQ false) =
      H023.run n H023.seed :=
  projection_suffix _ _ _ sel_conjugates 6 sel_prefix n

def SeedHaltsAfter (n : Nat) : Prop :=
  (H023.run n H023.seed).isSome = true ∧ H023.run (n+1) H023.seed = none

theorem status_map {α β : Type} (f : α → β) (o : Option α) :
    (o.map f).isSome = o.isSome := by cases o <;> rfl

theorem none_map {α β : Type} (f : α → β) (o : Option α) :
    o.map f = none ↔ o = none := by cases o <;> simp

theorem rep_halt (n : Nat) : HaltsAfter representative (3+n) ↔ SeedHaltsAfter n := by
  unfold HaltsAfter SeedHaltsAfter
  rw [← status_map (project repQ true),rep_suffix,
      ← none_map (project repQ true),Nat.add_assoc,rep_suffix]

theorem sel_halt (n : Nat) : HaltsAfter selected (6+n) ↔ SeedHaltsAfter n := by
  unfold HaltsAfter SeedHaltsAfter
  rw [← status_map (project selQ false),sel_suffix,
      ← none_map (project selQ false),Nat.add_assoc,sel_suffix]

/-- A proven live prefix excludes every earlier failed query. -/
theorem halt_after_prefix (m : Machine) (a n : Nat)
    (hp : (BB6Coverage.run m a BB6Coverage.blank).isSome = true)
    (hh : HaltsAfter m n) : a ≤ n := by
  by_cases h : a ≤ n
  · exact h
  · have he : a = (n+1)+(a-(n+1)) := by omega
    rw [he,run_append,hh.2] at hp
    contradiction

theorem rep_halt_min (n : Nat) (h : HaltsAfter representative n) : 3 ≤ n := by
  apply halt_after_prefix representative 3 n _ h
  rw [← status_map (project repQ true),rep_prefix]
  rfl

theorem sel_halt_min (n : Nat) (h : HaltsAfter selected n) : 6 ≤ n := by
  apply halt_after_prefix selected 6 n _ h
  rw [← status_map (project selQ false),sel_prefix]
  rfl

theorem exact_offset (n : Nat) :
    HaltsAfter representative n ↔ HaltsAfter selected (n+3) := by
  constructor
  · intro h
    have hm := rep_halt_min n h
    have he : n = 3+(n-3) := by omega
    have hs : n+3 = 6+(n-3) := by omega
    rw [hs,sel_halt,← rep_halt,← he]
    exact h
  · intro h
    have hm := sel_halt_min (n+3) h
    have he : n = 3+(n-3) := by omega
    have hs : n+3 = 6+(n-3) := by omega
    rw [hs,sel_halt] at h
    rw [he,rep_halt]
    exact h

theorem rep_delays : delays (zeroNext representative) 0 = [0] := by decide
theorem sel_delays : delays (zeroNext selected) 0 = [0] := by decide

/-- Exact primitive-score transfer in the previously missing direction:
    a representative bound gives a selected bound with a three-step offset. -/
theorem selected_bound_iff (B : Nat) :
    WeightedBound B selected ↔
      ∀ n, SeedHaltsAfter n → n+7 ≤ B := by
  constructor
  · intro h n hn
    have hb := h (6+n) 0 ((sel_halt n).mpr hn) (by rw [sel_delays]; simp)
    omega
  · intro h n d hn hd
    rw [sel_delays] at hd
    simp at hd
    have hm := sel_halt_min n hn
    have he : n = 6+(n-6) := by omega
    have hs : SeedHaltsAfter (n-6) := by
      apply (sel_halt _).mp
      rw [← he]
      exact hn
    have hb := h (n-6) hs
    omega

theorem representative_bound_iff (B : Nat) :
    WeightedBound B representative ↔
      ∀ n, SeedHaltsAfter n → n+4 ≤ B := by
  constructor
  · intro h n hn
    have hb := h (3+n) 0 ((rep_halt n).mpr hn) (by rw [rep_delays]; simp)
    omega
  · intro h n d hn hd
    rw [rep_delays] at hd
    simp at hd
    have hm := rep_halt_min n hn
    have he : n = 3+(n-3) := by omega
    have hs : SeedHaltsAfter (n-3) := by
      apply (rep_halt _).mp
      rw [← he]
      exact hn
    have hb := h (n-3) hs
    omega

theorem weighted_offset (B : Nat) :
    WeightedBound B representative → WeightedBound (B+3) selected := by
  intro h
  rw [selected_bound_iff]
  intro n hn
  have hr := (representative_bound_iff B).mp h n hn
  omega

#print axioms project_move
#print axioms rep_conjugates
#print axioms sel_conjugates
#print axioms exact_offset
#print axioms selected_bound_iff
#print axioms representative_bound_iff
#print axioms weighted_offset
end H023.Source
