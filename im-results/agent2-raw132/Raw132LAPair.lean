import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LAPair
open BB6Coverage BB6Coverage.Agent31Pump

def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,if v then 3 else 0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none

abbrev W := List Bool
abbrev A (l r : W) : Z0 := ⟨0,l,r⟩
abbrev z (n : Nat) : W := List.replicate n false
abbrev o (n : Nat) : W := List.replicate n true
abbrev P (n : Nat) : W := rep [false,true,true] n
abbrev Q (n : Nat) : W := rep [true,true,false] n
abbrev U (n : Nat) : W := rep [true,true,true] n

def Path (v : Bool) (a b : Z0) : Prop := ∃ k, run0 (table v) k a = some b

theorem path_refl (v : Bool) (a : Z0) : Path v a a := ⟨0,rfl⟩
theorem path_trans {v : Bool} {a b c : Z0} (h : Path v a b) (g : Path v b c) : Path v a c := by
  obtain ⟨k,h⟩ := h; obtain ⟨j,g⟩ := g; exact ⟨k+j,join0 h g⟩

-- Each finite computation is uniform in both opaque tails.
theorem c (v : Bool) (L R : W) : Path v (A ([false]++L) ([false,false,true]++R)) (A ([false,true,true]++L) ([false]++R)) := ⟨4,by cases v <;> rfl⟩
theorem d (v : Bool) (L R : W) : Path v (A ([false]++L) ([false,true,true,true]++R)) (A ([false,false,true,true]++L) ([false]++R)) := ⟨5,by cases v <;> rfl⟩
theorem g0 (v : Bool) (L R : W) : Path v (A ([false]++L) (z 4++R)) (A L (z 2++o 3++R)) := ⟨15,by cases v <;> rfl⟩
theorem g1 (v : Bool) (L R : W) : Path v (A ([false]++L) ([false,false,false,true]++R)) (A L (z 2++o 3++R)) := ⟨13,by cases v <;> rfl⟩
theorem gb (v : Bool) (L : W) : Path v (A ([false]++L) [false]) (A L (z 2++o 3)) := ⟨15,by cases v <;> rfl⟩
theorem h3 (v : Bool) (L R : W) : Path v (A ([false]++L) (z 2++o 3++z 2++R)) (A (o 4++L) (o 4++R)) := ⟨21,by cases v <;> rfl⟩
theorem h3b (v : Bool) (L : W) : Path v (A ([false]++L) (z 2++o 3)) (A (o 4++L) (o 4)) := ⟨21,by cases v <;> rfl⟩
theorem h6 (v : Bool) (L R : W) : Path v (A ([false]++L) (z 2++o 6++z 2++R)) (A ([false]++o 4++L) (z 2++o 4++R)) := ⟨28,by cases v <;> rfl⟩
theorem h6b (v : Bool) (L : W) : Path v (A ([false]++L) (z 2++o 6)) (A ([false]++o 4++L) (z 2++o 4)) := ⟨28,by cases v <;> rfl⟩
theorem h4 (v : Bool) (L R : W) : Path v (A ([false]++L) (z 2++o 4++z 3++R)) (A ([false]++o 4++L) (z 2++o 3++R)) := ⟨24,by cases v <;> rfl⟩
theorem h4b (v : Bool) (L : W) : Path v (A ([false]++L) (z 2++o 4)) (A ([false]++o 4++L) (z 2++o 3)) := ⟨24,by cases v <;> rfl⟩
theorem pop2 (v : Bool) (L R : W) : Path v (A (o 2++L) R) (A L (z 2++R)) := ⟨2,by cases v <;> rfl⟩
theorem pump (v : Bool) (L R : W) : Path v (A ([true,true,false]++L) (z 2++R)) (A L (z 2++o 3++R)) := ⟨17,by cases v <;> rfl⟩

-- A few constant-length compositions, stated in the forms used below.
theorem pop6 (v : Bool) (L R : W) : Path v (A (o 6++L) R) (A L (z 6++R)) := ⟨6,by cases v <;> rfl⟩
theorem pop10 (v : Bool) (L R : W) : Path v (A (o 10++L) R) (A L (z 10++R)) := ⟨10,by cases v <;> rfl⟩
theorem pop14 (v : Bool) (L R : W) : Path v (A (o 14++L) R) (A L (z 14++R)) := ⟨14,by cases v <;> rfl⟩
theorem pop4 (v : Bool) (L R : W) : Path v (A (o 4++L) R) (A L (z 4++R)) := ⟨4,by cases v <;> rfl⟩

-- For the zipper, an absent scanned cell behaves exactly like a single zero.
theorem empty_left (v : Bool) (r b : W) (k : Nat) (h : run0 (table v) (k+1) (A [false] r) = some (A [] b)) : run0 (table v) (k+1) (A [] r) = some (A [] b) := h

-- Scanning triples: push 011 onto left, leave initial zero on right.
theorem scan3 (v : Bool) (n : Nat) (L R : W) : Path v (A ([false]++L) ([false]++U n++R)) (A ([false]++P n++L) ([false]++R)) := by
  induction n generalizing L with
  | zero => exact path_refl v _
  | succ n ih =>
    have h := path_trans (d v L (U n++R)) (ih ([false,true,true]++L))
    rw [List.append_assoc [false] (P n), ← List.append_assoc (P n) [false,true,true] L, rep_snoc] at h
    simpa only [P,U,rep, List.append_assoc, List.cons_append, List.nil_append] using h

theorem rotate_frames (n : Nat) (L : W) : o 2++P n++L = Q n++o 2++L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc,List.cons_append,List.nil_append] at *
    exact congrArg (fun x => true::true::false::x) ih

theorem unwind (v : Bool) (n : Nat) (L R : W) : Path v (A (Q n++L) (z 2++R)) (A L (z 2++U n++R)) := by
  induction n generalizing R with
  | zero => exact path_refl v _
  | succ n ih =>
    have h := path_trans (pump v (Q n++L) R) (ih (o 3++R))
    have eq := rep_snoc [true,true,true] n
    change U n ++ o 3 = o 3 ++ U n at eq
    rw [List.append_assoc (z 2) (U n), ← List.append_assoc (U n) (o 3) R, eq] at h
    simpa only [Q,U,rep,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using h

-- Suffix grammar. Both constructors 'large' and 'marked' are closed by next.
inductive Tail where
  | nil
  | marker
  | large10 (m : Nat) (t : Tail)
  | large12 (m : Nat) (t : Tail)
  | marked5 (m : Nat) (t : Tail)
  | marked7 (m : Nat) (t : Tail)
  deriving Repr

def M : W := z 2++o 4

def encode : Tail → W
  | .nil => []
  | .marker => M
  | .large10 m t => z 10++o 4++U m++encode t
  | .large12 m t => z 12++o 3++U m++encode t
  | .marked5 m t => M++z 5++o 4++U m++encode t
  | .marked7 m t => M++z 7++o 3++U m++encode t

def next : Tail → Tail
  | .nil => .marker
  | .marker => .large10 0 .nil
  | .large10 m t => .marked5 m t
  | .large12 m t => .marked7 m t
  | .marked7 m t => .large10 (m+1) t
  | .marked5 m t => .large12 m (next t)

-- After the first right scan, one 011 frame per triple is available.
theorem init_scan (v : Bool) (n : Nat) (L R : W) : Path v (A ([false]++L) (z 2++o 7++U n++R)) (A ([false]++P (n+2)++o 2++L) ([false]++R)) := by
  have h := path_trans (c v L (o 6++U n++R)) (scan3 v (n+2) (o 2++L) R)
  simpa only [P,U,rep,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using h

abbrev frames : W := [false,true,true,false,true,true]
abbrev frame : W := [false,true,true]

theorem base_branch (v : Bool) (X R : W) : Path v (A (frames++X) (z 2++o 3++z 2++R)) (A (o 2++X) (z 2++o 3++M++R)) := ⟨42,by cases v <;> rfl⟩
theorem base_blank (v : Bool) (X : W) : Path v (A (frames++X) (z 2++o 3)) (A (o 2++X) (z 2++o 3++M)) := ⟨42,by cases v <;> rfl⟩
theorem carry_prefix (v : Bool) (X R : W) : Path v (A (frames++X) (z 2++o 6++z 5++R)) (A ([false]++o 10++frame++X) (z 2++o 3++R)) := ⟨52,by cases v <;> rfl⟩
theorem carry_suffix (v : Bool) (X R : W) : Path v (A (o 10++frame++X) (z 6++R)) (A (o 2++X) (z 2++o 3++z 12++R)) := ⟨25,by cases v <;> rfl⟩
theorem marked7_branch (v : Bool) (X R : W) : Path v (A (frames++X) (z 2++o 6++z 7++R)) (A (o 2++X) (z 2++o 3++z 10++o 4++R)) := ⟨102,by cases v <;> rfl⟩
theorem marker_branch (v : Bool) (X : W) : Path v (A (frames++X) (z 2++o 6)) (A (o 2++X) (z 2++o 3++z 10++o 4)) := ⟨102,by cases v <;> rfl⟩

-- Use the primitive frame rotation to unwind all unused triples.
theorem finish (v : Bool) (n : Nat) (L R : W) : Path v (A (o 2++P n++o 2++L) (z 2++o 3++R)) (A L (z 6++o 3++U n++R)) := by
  have a := rotate_frames n (o 2++L)
  have h := unwind v n (o 4++L) (o 3++R)
  have eq := rep_snoc [true,true,true] n
  change U n ++ o 3 = o 3 ++ U n at eq
  rw [List.append_assoc (z 2) (U n), ← List.append_assoc (U n) (o 3) R,eq] at h
  have j := path_trans h (pop4 v L (z 2++(o 3++U n++R)))
  rw [List.append_assoc (o 2++P n) (o 2) L,a]
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using j

-- A gate after scanning; expose exactly two fixed frames and leave the rest opaque.
theorem scan_gate0 (v : Bool) (n : Nat) (L R : W) : Path v (A ([false]++L) (z 2++o 7++U n++z 3++R)) (A (frames++P n++o 2++L) (z 2++o 3++R)) := by
  have h := path_trans (init_scan v n L (z 3++R)) (g0 v (P (n+2)++o 2++L) R)
  simpa only [P,rep,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using h

theorem scan_gate1 (v : Bool) (n : Nat) (L R : W) : Path v (A ([false]++L) (z 2++o 7++U n++M++R)) (A (frames++P n++o 2++L) (z 2++o 6++R)) := by
  have h := path_trans (init_scan v n L (M++R)) (g1 v (P (n+2)++o 2++L) (o 3++R))
  simpa only [P,rep,M,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using h

theorem scan_gateb (v : Bool) (n : Nat) (L : W) : Path v (A ([false]++L) (z 2++o 7++U n)) (A (frames++P n++o 2++L) (z 2++o 3)) := by
  have h := path_trans (init_scan v n L []) (gb v (P (n+2)++o 2++L))
  simpa only [P,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,List.replicate_succ,List.replicate_zero] using h

-- Structural induction on the suffix, not on a bounded simulation horizon.
theorem core (v : Bool) (t : Tail) (n : Nat) (L : W) :
    Path v (A ([false]++L) (z 2++o 7++U n++encode t)) (A L (z 6++o 3++U n++encode (next t))) := by
  induction t generalizing n L with
  | nil =>
    have h := path_trans (scan_gateb v n L) (base_blank v (P n++o 2++L))
    simpa only [encode,next,List.append_nil] using path_trans h (finish v n L M)
  | marker =>
    have h := path_trans (scan_gate1 v n L []) (marker_branch v (P n++o 2++L))
    simpa only [encode,next,rep,List.append_nil] using path_trans h (finish v n L (z 10++o 4))
  | large10 m t ih =>
    have h := path_trans (scan_gate0 v n L (z 7++o 4++U m++encode t)) (base_branch v (P n++o 2++L) (z 5++o 4++U m++encode t))
    have j := path_trans h (finish v n L (M++z 5++o 4++U m++encode t))
    simpa only [encode,next,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using j
  | large12 m t ih =>
    have h := path_trans (scan_gate0 v n L (z 9++o 3++U m++encode t)) (base_branch v (P n++o 2++L) (z 7++o 3++U m++encode t))
    have j := path_trans h (finish v n L (M++z 7++o 3++U m++encode t))
    simpa only [encode,next,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using j
  | marked7 m t ih =>
    have h := path_trans (scan_gate1 v n L (z 7++o 3++U m++encode t)) (marked7_branch v (P n++o 2++L) (o 3++U m++encode t))
    have j := path_trans h (finish v n L (z 10++o 4++o 3++U m++encode t))
    simpa only [encode,next,U,rep,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using j
  | marked5 m t ih =>
    have h := path_trans (scan_gate1 v n L (z 5++o 4++U m++encode t)) (carry_prefix v (P n++o 2++L) (o 4++U m++encode t))
    have j := path_trans h (ih m (o 10++frame++P n++o 2++L))
    have k := path_trans j (carry_suffix v (P n++o 2++L) (o 3++U m++encode (next t)))
    have r := path_trans k (finish v n L (z 12++o 3++U m++encode (next t)))
    simpa only [encode,next,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using r

def hub (n : Nat) (t : Tail) : Z0 := A [] (z 2++o 7++U n++encode t)

theorem close_core (v : Bool) (n : Nat) (t : Tail) :
    ∃ k, run0 (table v) k (hub n t) = some (A [] (z 6++o 3++U n++encode (next t))) := by
  obtain ⟨k,h⟩ := core v t n []
  cases k with
  | zero => cases h
  | succ k => exact ⟨k+1,empty_left v _ _ k h⟩

theorem hub_step (v : Bool) (n : Nat) (t : Tail) :
    ∃ k, 0 < k ∧ run0 (table v) k (hub n t) = some (hub (n+1) (next t)) := by
  obtain ⟨k,h⟩ := close_core v n t
  have g : run0 (table v) 55 (A [] (z 6++o 3++U n++encode (next t))) = some (hub (n+1) (next t)) := by
    cases v <;> rfl
  exact ⟨k+55,by omega,join0 h g⟩

def suffix : Nat → Tail
  | 0 => .nil
  | n+1 => next (suffix n)

def family (n : Nat) : Z0 := hub n (suffix n)

theorem first (v : Bool) : run0 (table v) 55 (A [] []) = some (family 0) := by cases v <;> rfl

theorem grow (v : Bool) (n : Nat) : ∃ k, 0 < k ∧ run0 (table v) k (family n) = some (family (n+1)) := hub_step v n (suffix n)

noncomputable def cost (v : Bool) (n : Nat) : Nat := Classical.choose (grow v n)
theorem cost_positive (v : Bool) (n : Nat) : 0 < cost v n := (Classical.choose_spec (grow v n)).1
theorem growth (v : Bool) (n : Nat) : run0 (table v) (cost v n) (family n) = some (family (n+1)) := (Classical.choose_spec (grow v n)).2

#print axioms core
#print axioms grow
#print axioms growth
theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 55 (cost v) (first v) (cost_positive v) (growth v) m hm

#print axioms never
end BB6.Agent2Raw132LAPair
