import FARCheck
import WeightedTNF
import RootShift
namespace BB6.Agent43Raw54ZeroRAC1
open BB6Coverage

inductive V | vc

def p : V → PartialMachine
| .vc => FAR.fromCodes [7,13,11,23,13,24,14,16,1,0,18,3]

structure O where
  q : Fin 6
  l : List Bool
  r : List Bool
abbrev A (l r : List Bool) : O := ⟨0,l,r⟩
def move (w : O) (t : Move) : O :=
  if t.right then ⟨t.next,t.write::w.l,w.r.tail⟩
  else ⟨t.next,w.l.tail,w.l.headD false::t.write::w.r.tail⟩
def step (v : V) (w : O) : Option O :=
  match p v (w.q,w.r.headD false) with
  | some (some t) => some (move w t)
  | _ => none
def runO (v : V) : Nat → O → Option O
| 0,w => some w
| n+1,w => (step v w).bind (runO v n)
theorem joinO (v : V) (n m : Nat) (a b c : O) (h : runO v n a = some b)
    (j : runO v m b = some c) : runO v (n+m) a = some c := by
  induction n generalizing a with
  | zero => simp [runO] at h; subst b; simpa only [Nat.zero_add] using j
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega,runO]
    cases e : step v a with
    | none => simp [runO,e] at h
    | some a' => simp [runO,e] at h ⊢; exact ih a' h

def Match (w : O) (c : Config) : Prop := c.state=w.q ∧ FAR.Represents c w.l w.r

theorem step_sound (v : V) (m : Machine) (hm : compatible (p v) m) (a b : O) (c : Config)
    (h : Match a c) (e : step v a = some b) : ∃ d, rawStep m c=some d ∧ Match b d := by
  unfold step at e
  cases hp : p v (a.q,a.r.headD false) with
  | none => simp only [hp] at e; contradiction
  | some tr =>
    cases tr with
    | none => simp only [hp] at e; contradiction
    | some t =>
      have hs : readSlot c = (a.q,a.r.headD false) := by
        exact Prod.ext h.1 (FAR.rep_read h.2)
      have ht := hm _ _ hp
      refine ⟨applyMove c t,by rw [rawStep,hs,ht]; rfl,?_⟩
      simp only [hp,Option.some.injEq] at e
      subst b
      cases he : t.right with
      | false => exact ⟨by simp [move,he,applyMove],by simpa [move,he] using FAR.rep_left h.2 t he⟩
      | true => exact ⟨by simp [move,he,applyMove],by simpa [move,he] using FAR.rep_right h.2 t he⟩

theorem run_sound (v : V) (m : Machine) (hm : compatible (p v) m) (n : Nat)
    (a b : O) (c : Config) (h : Match a c) (e : runO v n a = some b) :
    ∃ d, run m n c=some d ∧ Match b d := by
  induction n generalizing a c with
  | zero => simp [runO] at e; subst b; exact ⟨c,rfl,h⟩
  | succ n ih =>
    cases hs : step v a with
    | none => simp [runO,hs] at e
    | some a' =>
      obtain ⟨d,hd,hm'⟩ := step_sound v m hm a a' c h hs
      obtain ⟨f,hf,hf'⟩ := ih a' d hm' (by simpa [runO,hs] using e)
      refine ⟨f,?_,hf'⟩
      rw [show n+1=1+n by omega,run_append]
      simpa [run,hd] using hf

def Reach (v : V) (a b : O) : Prop := ∀ m, compatible (p v) m → ∀ c, Match a c →
    ∃ n d, 0<n ∧ run m n c=some d ∧ Match b d

theorem exact_reach {v : V} {n : Nat} {a b : O} (h : 0<n) (e : runO v n a=some b) : Reach v a b := by
  intro m hm c hc
  obtain ⟨d,hd,hd'⟩ := run_sound v m hm n a b c hc e
  exact ⟨n,d,h,hd,hd'⟩
theorem Reach.trans {v : V} {a b c : O} (h : Reach v a b) (j : Reach v b c) : Reach v a c := by
  intro m hm x hx
  obtain ⟨n,y,hn,hy,hy'⟩ := h m hm x hx
  obtain ⟨k,z,hk,hz,hz'⟩ := j m hm y hy'
  refine ⟨n+k,z,by omega,?_,hz'⟩
  rw [run_append,hy]; exact hz

-- Fixed blocks and transfer through arbitrary suffixes.
abbrev v : V := .vc
abbrev z : Bool := false
abbrev o : Bool := true
abbrev w2 : List Bool := [z,o,o]
abbrev w6 : List Bool := [z,o,o,o,o,o,o]
abbrev B : List Bool := [z,o,o,o,o,o,o,o,o,o,o]
abbrev Q : List Bool := [z,o,o,o,z,o,o,o,o,o,o]
abbrev D : List Bool := [o,o,o,o,o,o,o,o,z,o,o]
abbrev t3 : List Bool := [o,o,o]
abbrev t5 : List Bool := [o,o,o,o,o]
abbrev pre : List Bool := [o,z,z,o,o]
def blocks (w : List Bool) : Nat → List Bool → List Bool
| 0,R => R
| n+1,R => w ++ blocks w n R

theorem blocks_snoc (w : List Bool) (n : Nat) (R : List Bool) :
    blocks w n (w++R)=blocks w (n+1) R := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [blocks, ih]

theorem scan_one (L R : List Bool) :
    runO v 15 (A (t3++L) (B++R)) = some (A (t3++Q++L) R) := by rfl

theorem scan (n : Nat) (L R : List Bool) :
    runO v (15*n) (A (t3++L) (blocks B n R)) = some (A (t3++blocks Q n L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := scan_one L (blocks B n R)
    have j := ih (Q++L)
    have h' := joinO v 15 (15*n) _ _ _ h j
    rw [blocks_snoc] at h'
    rw [show 15*(n+1)=15+15*n by omega]
    exact h'

theorem turn (L : List Bool) :
    runO v 10 (A (t3++L) w2) = some (A (t5++L) pre) := by rfl

theorem unwind_one (L R : List Bool) :
    runO v 45 (A (t5++Q++L) (pre++R)) = some (A (t5++L) (pre++D++R)) := by rfl

theorem unwind (n : Nat) (L R : List Bool) :
    runO v (45*n) (A (t5++blocks Q n L) (pre++R)) = some (A (t5++L) (pre++blocks D n R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := unwind_one (blocks Q n L) R
    have j := ih (D++R)
    have h' := joinO v 45 (45*n) _ _ _ h j
    rw [blocks_snoc] at h'
    rw [show 45*(n+1)=45+45*n by omega]
    exact h'

theorem convert (n : Nat) (R : List Bool) : w2++blocks D n R = blocks B n (w2++R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change w2++(D++blocks D n R)=B++blocks B n (w2++R)
    rw [← ih]
    rfl

abbrev first (n : Nat) : O := A [z] (w2++w6++blocks B n w2)
abbrev middle (n : Nat) : O := A [] ([z,z,z,o,o]++w2++w6++blocks B n w2)
abbrev second (n : Nat) : O := A [] ([z,z,z,o,o,o]++blocks B n w2)

theorem start1 (R : List Bool) :
    runO v 12 (A [z] (w2++w6++R)) = some (A (t3++w6++[z]) R) := by rfl

theorem end1 (R : List Bool) :
    runO v 35 (A (t5++w6++[z]) (pre++R)) = some (A [] ([z,z,z,o,o]++w2++w6++w2++R)) := by rfl

theorem round1 (n : Nat) : runO v (57+60*n) (first n) = some (middle n) := by
  have a := start1 (blocks B n w2)
  have b := scan n (w6++[z]) w2
  have c := turn (blocks Q n (w6++[z]))
  have d := unwind n (w6++[z]) []
  have e := end1 (blocks D n [])
  have h := joinO v _ _ _ _ _ (joinO v _ _ _ _ _ (joinO v _ _ _ _ _ (joinO v _ _ _ _ _ a b) c) d) e
  rw [show 12+15*n+10+45*n+35=57+60*n by omega] at h
  -- convert the right-side stream of D blocks back into B blocks.
  simpa only [first,middle,List.append_assoc,convert,List.append_nil] using h

theorem mid (R : List Bool) :
    runO v 42 (A [] ([z,z,z,o,o]++w2++w6++R)) = some (A [] ([z,z,z,o,o,o]++B++R)) := by rfl

theorem start2 (R : List Bool) :
    runO v 8 (A [] ([z,z,z,o,o,o]++R)) = some (A (t3++w2) R) := by rfl

theorem end2 (R : List Bool) :
    runO v 30 (A (t5++w2) (pre++R)) = some (A [z] (w2++w6++w2++R)) := by rfl

theorem round2 (n : Nat) : runO v (48+60*n) (second n) = some (first n) := by
  have a := start2 (blocks B n w2)
  have b := scan n w2 w2
  have c := turn (blocks Q n w2)
  have d := unwind n w2 []
  have e := end2 (blocks D n [])
  have h := joinO v _ _ _ _ _ (joinO v _ _ _ _ _ (joinO v _ _ _ _ _ (joinO v _ _ _ _ _ a b) c) d) e
  rw [show 8+15*n+10+45*n+30=48+60*n by omega] at h
  simpa only [first,second,List.append_assoc,convert,List.append_nil] using h

theorem growth (n : Nat) : runO v (207+120*n) (first n) = some (first (n+1)) := by
  have a := round1 n
  have b := mid (blocks B n w2)
  have c := round2 (n+1)
  have h := joinO v _ _ _ _ _ (joinO v _ _ _ _ _ a b) c
  rw [show 57+60*n+42+(48+60*(n+1))=207+120*n by omega] at h
  exact h

theorem seed : runO v 89 (A [] []) = some (first 0) := by rfl

theorem iterate (n : Nat) (m : Machine) (hm : compatible (p v) m) :
    ∃ k c, n ≤ k ∧ run m k blank = some c ∧ Match (first n) c := by
  induction n with
  | zero =>
    obtain ⟨c,h,j⟩ := run_sound v m hm 89 (A [] []) (first 0) blank ⟨rfl,FAR.rep_blank⟩ seed
    exact ⟨89,c,by omega,h,j⟩
  | succ n ih =>
    obtain ⟨k,c,hk,h,j⟩ := ih
    obtain ⟨d,e,f⟩ := run_sound v m hm _ _ _ c j (growth n)
    refine ⟨k+(207+120*n),d,by omega,?_,f⟩
    rw [run_append,h]; exact e

theorem never (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  intro n
  obtain ⟨k,c,hk,h,_⟩ := iterate n m hm
  rw [show k=n+(k-n) by omega,run_append] at h
  cases e : run m n blank with
  | none => simp [e] at h
  | some d => rfl

theorem cover (N : Nat) : Cover (BB6.Agent13BlankDelay.WeightedBound N) (p v) :=
  Cover.leaf _ (fun m hm => BB6.Agent13BlankDelay.weighted_never N m (never m hm))
#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent43Raw54ZeroRAC1
