import A28PackedAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent28Packed
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent50SideCycle BB6Coverage.Agent31Pump
open BB6Coverage.Agent10ZipAudit BB6.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent50TNFPilot BB6.Agent29FastZipWeight BB6.Agent29CanonicalFast BB6.Agent29CanonicalPrefix BB6.Agent48PrefixAudit

def ed : Option Transition → Nat
  | none => 0
  | some none => 1
  | some (some mv) => 2 + 12*mv.write.toNat + 6*mv.right.toNat + mv.next.val

def dd (x : Nat) : Option Transition :=
  if x = 0 then none else if x = 1 then some none else
    some (some ⟨(x-2)/12 == 1, ((x-2)/6)%2 == 1, ⟨(x-2)%6,Nat.mod_lt _ (by decide)⟩⟩)

theorem ed_lt (x : Option Transition) : ed x < 32 := by
  cases x with
  | none => decide
  | some x => cases x with
    | none => decide
    | some mv => rcases mv with ⟨w,r,q⟩; cases w <;> cases r <;> simp [ed,Bool.toNat] <;> omega

theorem dd_ed (x : Option Transition) : dd (ed x) = x := by
  cases x with
  | none => rfl
  | some x => cases x with
    | none => rfl
    | some mv =>
      rcases mv with ⟨w,r,q⟩
      have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r <;> rfl

def index (s : Slot) := 2*s.1.val + s.2.toNat

theorem index_inj (s t : Slot) (h : index s = index t) : s = t := by
  obtain ⟨q,b⟩ := s; obtain ⟨r,a⟩ := t
  cases b <;> cases a <;> simp [index,Bool.toNat] at h ⊢ <;> first | omega | (apply Fin.ext; omega)

def digits : List Nat → Nat
  | [] => 0
  | x::xs => x + 32 * digits xs

def digit (c : Nat) : Nat → Nat
  | 0 => c % 32
  | i+1 => digit (c/32) i

theorem digit_digits (xs : List Nat) (h : ∀ x ∈ xs, x < 32) (i : Nat) : digit (digits xs) i = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => induction i with
    | zero => rfl
    | succ i ih => simpa [digit,digits] using ih
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y < 32 := fun y hy => h y (by simp [hy])
    cases i with
    | zero => simp only [digit,digits,List.getElem?_cons_zero,Option.getD_some]; omega
    | succ i =>
      have he : (x + 32 * digits xs)/32 = digits xs := by omega
      simp only [digit,digits,he,List.getElem?_cons_succ]
      exact ih ht i

def setDigit : Nat → Nat → Nat → Nat
  | c,0,d => d+32*(c/32)
  | c,i+1,d => c%32+32*setDigit (c/32) i d

theorem digit_set (c i j d : Nat) (hd : d < 32) : digit (setDigit c i d) j = if i=j then d else digit c j := by
  induction i generalizing c j with
  | zero => cases j with
    | zero => simp [setDigit,digit]; omega
    | succ j =>
      have he : (d+32*(c/32))/32 = c/32 := by omega
      simp [setDigit,digit,he]
  | succ i ih => cases j with
    | zero => simp only [setDigit,digit,Nat.succ_ne_zero,if_false]; omega
    | succ j =>
      have he : (c%32+32*setDigit (c/32) i d)/32 = setDigit (c/32) i d := by omega
      simp only [setDigit,digit,he,Nat.succ.injEq]
      exact ih _ _

def encodeN (p : PartialMachine) : Nat := digits [ed (p (0,false)), ed (p (0,true)), ed (p (1,false)), ed (p (1,true)), ed (p (2,false)), ed (p (2,true)), ed (p (3,false)), ed (p (3,true)), ed (p (4,false)), ed (p (4,true)), ed (p (5,false)), ed (p (5,true))]
def decodeN (c : Nat) : PartialMachine := fun s => dd (digit c (index s))

theorem decode_encodeN (p : PartialMachine) : decodeN (encodeN p) = p := by
  funext s
  obtain ⟨q,b⟩ := s
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  unfold decodeN encodeN
  rw [digit_digits]
  · rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> exact dd_ed _
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ed_lt _

def setN (c : Nat) (s : Slot) (mv : Move) := setDigit c (index s) (ed (some (some mv)))

theorem decode_setN (c : Nat) (s : Slot) (mv : Move) : decodeN (setN c s mv) = refine (decodeN c) s (some mv) := by
  funext t
  unfold decodeN setN refine
  rw [digit_set _ _ _ _ (ed_lt _)]
  by_cases h : s=t
  · subst t; simp [dd_ed]
  · have hn : index s ≠ index t := fun he => h (index_inj s t he)
    have ht : t ≠ s := Ne.symm h
    simp [hn,ht]

def checkN (B c cut t : Nat) (z : PZ) : (a : Audit) → Bool
  | .last n s => match advanceP (decodeN c) t z n with
    | none => false
    | some zz => queryP B (decodeN c) n s zz && restOK (decodeN c) s
  | .cycle e k r b => decide (0 < k) && cycleP (decodeN c) t z e k r b
  | .far rev _ C => C.fastValid (if rev then FAR.reflectPartial (decodeN c) else decodeN c)
  | .proven q _ => tableOK (decodeN c) q
  | .split n s kids => match advanceP (decodeN c) t z n with
    | none => false
    | some zz => queryP B (decodeN c) n s zz && allMoves (fun mv => if mv.next.val ≤ cut then
        checkN B (setN c s mv) (max cut (mv.next.val+1)) n zz (kids mv) else true)
termination_by structural a => a

theorem checkN_eq (B c cut t : Nat) (z : PZ) (a : Audit) : checkN B c cut t z a = checkP B (decodeN c) cut t z a := by
  induction a generalizing c cut t z with
  | last n s => rfl
  | cycle e k r b => rfl
  | far rev d C => rfl
  | proven q safe => rfl
  | split n s kids ih =>
    rw [checkN,checkP]
    cases h : advanceP (decodeN c) t z n with
    | none => rfl
    | some zz =>
      apply congrArg (fun x => queryP B (decodeN c) n s zz && x)
      apply congrArg allMoves
      funext mv
      split
      · rw [ih mv,decode_setN]
      · rfl

def digitCheck (B : Nat) (p : PartialMachine) (cut : Nat) (a : Audit) : Bool := checkN B (encodeN p) cut 0 pstart a

theorem digitCheck_eq (B : Nat) (p : PartialMachine) (cut : Nat) (a : Audit) :
    digitCheck B p cut a = BB6.Agent29CanonicalFast.check B p cut a := by
  unfold digitCheck
  rw [checkN_eq,decode_encodeN]
  exact packedCheck_eq B p cut a
#print axioms digitCheck_eq
end BB6.Agent28Packed
