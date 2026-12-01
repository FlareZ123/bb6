import F126HeadLift

namespace BB6.Agent26F126RunModel
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126RightPass BB6.Agent26F126LeftPass
open BB6.Agent26F126Section BB6.Agent26F126Normalized BB6.Agent26F126FreshBlocks
open BB6.Agent26F126HeadArithmetic

abbrev Runs := List (Nat × Nat)

def tapeTail : Runs → List Bool
  | [] => []
  | (g,x)::rs => zeros g ++ (ones x ++ tapeTail rs)

def encode (y : Nat) (rs : Runs) : List Bool := ones y ++ tapeTail rs

private theorem ones_add (a b : Nat) : ones (a+b) = ones a++ones b := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::ones (a+b) = (true::ones a)++ones b
    rw [ih]
    rfl

private theorem zeros_add (a b : Nat) : zeros (a+b) = zeros a++zeros b := by
  induction a with
  | zero => simp [zeros,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change false::zeros (a+b) = (false::zeros a)++zeros b
    rw [ih]
    rfl

private theorem pair_ones (k : Nat) : rep pair k = ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,ih,show 2*(k+1)=2*k+2 by omega]
    rfl

def right (phase : Bool) (buf : List Nat) (y : Nat) (rs : Runs) : Nat × Runs :=
  match buf with
  | [] => (y,rs)
  | n::ns =>
    if phase then
      if n=2 then right false ns (y+4) rs
      else right false ns 3 ((n-2,y+1)::rs)
    else right true ns (n+y) rs

/-- This evaluator never unfolds a unary block to execute a right scan. -/
theorem right_sound (phase : Bool) (buf : List Nat) (y : Nat) (rs : Runs)
    (hy : 0<y) (hb : ∀ n ∈ buf, 2≤n) :
    BB6.Agent26F126RightPass.Pass phase buf (encode y rs)
      (encode (right phase buf y rs).1 (right phase buf y rs).2) := by
  induction buf generalizing phase y rs with
  | nil =>
    cases phase
    · cases y with
      | zero => omega
      | succ y => exact .aNil _
    · exact .bNil _
  | cons n ns ih =>
    have hn : 2≤n := hb n (by simp)
    have hs : ∀ m ∈ ns, 2≤m := by
      intro m hm
      exact hb m (by simp [hm])
    cases phase
    · have h := ih true (n+y) rs (by omega) hs
      have hw : encode (n+y) rs = ones n ++ encode y rs := by
        simp only [encode,ones_add,List.append_assoc]
      rw [hw] at h
      simp only [right, Bool.false_eq_true, if_false]
      cases y with
      | zero => omega
      | succ y => exact .aCons n ns _ _ h
    · by_cases he : n=2
      · subst n
        have h := ih false (y+4) rs (by omega) hs
        have hw : encode (y+4) rs = one3++zeros 0++true::encode y rs := by
          rw [show y+4=4+y by omega]
          simp only [encode,ones_add,List.append_assoc]
          rfl
        rw [hw] at h
        simp only [right, if_true]
        exact .bCons 0 ns _ _ h
      · have h := ih false 3 ((n-2,y+1)::rs) (by omega) hs
        have hw : encode 3 ((n-2,y+1)::rs) = one3++zeros (n-2)++true::encode y rs := by
          rw [show y+1=1+y by omega]
          simp only [encode,tapeTail,ones_add,List.append_assoc]
          rfl
        rw [hw] at h
        simp only [right, if_true, if_neg he]
        rw [show n=n-2+2 by omega] at ⊢
        exact .bCons (n-2) ns _ _ (by simpa only [show n-2+2-2=n-2 by omega] using h)

def gapLen : Gap → Nat
  | .a1 => 1
  | .a2 | .f2 => 2
  | .a3 | .f3 => 3

def need : Gap → Nat
  | .a1 => 3
  | .a2 | .f2 => 4
  | .a3 | .f3 => 2

def pick : Bool → Nat → Option Gap
  | false,1 => some .a1
  | false,2 => some .a2
  | false,3 => some .a3
  | true,2 => some .f2
  | true,3 => some .f3
  | _,_ => none

private theorem pick_spec {m : Bool} {g : Nat} {a : Gap} (h : pick m g = some a) :
    m=a.mode ∧ g=gapLen a := by
  cases m <;> rcases g with _|_|_|_|g <;> simp [pick] at h
  all_goals subst a <;> decide

private theorem cross_word (a : Gap) (k : Nat) (odd : Bool) (L : List Bool) :
    zeros (gapLen a) ++ (ones (need a+2*k+(if odd then 1 else 0)) ++ L) =
    a.prefix++rep pair k++(if odd then [true] else [])++L := by
  rw [ones_add,ones_add,←pair_ones]
  cases a <;> cases odd <;> simp [gapLen,need,Gap.prefix,ones,zeros,rep,List.append_assoc]

structure Turn where
  phase : Bool
  buf : List Nat
  y : Nat
  rs : Runs
  deriving Repr

def turnSize (m : Bool) : Nat := if m then 5 else 6

def turnBuf (m : Bool) (n : Nat) (ns : List Nat) : List Nat :=
  if m then n::ns else (n+1)::ns

def wideTurn (m : Bool) (n : Nat) (ns : List Nat) (g x : Nat) (rs : Runs) : Turn :=
  if g=4 then ⟨m,turnBuf m n ns,turnSize m+x,rs⟩
  else ⟨m,turnBuf m n ns,turnSize m,(g-4,x)::rs⟩

private theorem wide_input (g x : Nat) (rs : Runs) (hg : 4≤g) :
    tapeTail ((g,x)::rs) = zero4++(zeros (g-4)++(ones x++tapeTail rs)) := by
  have hz : zeros g=zero4++zeros (g-4) := by
    calc
      zeros g = zeros (4+(g-4)) := congrArg zeros (by omega)
      _ = _ := by rw [zeros_add]; rfl
  simp only [tapeTail,hz,List.append_assoc]

private theorem wide_output (m : Bool) (n : Nat) (ns : List Nat)
    (g x : Nat) (rs : Runs) :
    encode (wideTurn m n ns g x rs).y (wideTurn m n ns g x rs).rs =
    ones (turnSize m)++(zeros (g-4)++(ones x++tapeTail rs)) := by
  by_cases h : g=4
  · subst g
    simp [wideTurn,encode,ones_add,zeros,rep,List.append_assoc]
  · simp [wideTurn,h,encode,tapeTail]

private theorem wide_sound (m : Bool) (n : Nat) (ns : List Nat)
    (g x : Nat) (rs : Runs) (hg : 4≤g) :
    BB6.Agent26F126LeftPass.Pass m (tapeTail ((g,x)::rs)) (n::ns)
      (wideTurn m n ns g x rs).phase
      (encode (wideTurn m n ns g x rs).y (wideTurn m n ns g x rs).rs)
      (wideTurn m n ns g x rs).buf := by
  rw [wide_input g x rs hg,wide_output]
  have hp : (wideTurn m n ns g x rs).phase=m := by simp [wideTurn]; split <;> rfl
  have hb : (wideTurn m n ns g x rs).buf=turnBuf m n ns := by simp [wideTurn]; split <;> rfl
  rw [hp,hb]
  cases m
  · exact .aTurn _ n ns
  · exact .fTurn _ (n::ns)

def scan (m : Bool) (n : Nat) (ns : List Nat) : Runs → Option Turn
  | [] => some ⟨m,turnBuf m n ns,turnSize m,[]⟩
  | (g,x)::rs =>
    if 4≤g then some (wideTurn m n ns g x rs)
    else if m && g==1 then
      if 2≤x then some ⟨false,n::ns,3,(1,x-1)::rs⟩ else none
    else
      match pick m g with
      | none => none
      | some a =>
        if need a≤x then
          let k := (x-need a)/2
          let odd := (x-need a)%2==1
          scan (!odd) (2*k+a.base) (a.extra++n::ns) rs
        else none

/-- Every successful compact left evaluation supplies the original left-pass
    relation, including the exact untouched suffix and buffer. -/
theorem scan_sound (m : Bool) (n : Nat) (ns : List Nat) (rs : Runs)
    (t : Turn) (h : scan m n ns rs = some t) :
    BB6.Agent26F126LeftPass.Pass m (tapeTail rs) (n::ns)
      t.phase (encode t.y t.rs) t.buf := by
  induction rs generalizing m n ns with
  | nil =>
    cases m <;> simp [scan] at h <;> subst t
    · exact .aBlank n ns
    · exact .fBlank (n::ns)
  | cons gx rs ih =>
    rcases gx with ⟨g,x⟩
    simp only [scan] at h
    split at h
    next hg =>
      have he : wideTurn m n ns g x rs=t := Option.some.inj h
      subst t
      exact wide_sound m n ns g x rs hg
    next hg =>
      split at h
      next hm =>
        have hm' : m=true ∧ g=1 := by simpa using hm
        obtain ⟨rfl,rfl⟩ := hm'
        split at h
        next hx =>
          simp only [Option.some.injEq] at h
          subst t
          have hw : tapeTail ((1,x)::rs)=[false,true]++(ones (x-1)++tapeTail rs) := by
            have he : ones x=ones 1++ones (x-1) := by
              calc
                ones x = ones (1+(x-1)) := congrArg ones (by omega)
                _ = _ := ones_add _ _
            simp only [tapeTail,he,List.append_assoc]
            rfl
          rw [hw]
          exact .fOne _ (n::ns)
        next hx => simp at h
      next hm =>
        split at h
        next hp => simp at h
        next a hp =>
          obtain ⟨hmode,hgap⟩ := pick_spec hp
          split at h
          next hx =>
            let k := (x-need a)/2
            let odd := (x-need a)%2==1
            have hr := ih (!odd) (2*k+a.base) (a.extra++n::ns) h
            have he : x=need a+2*k+(if odd then 1 else 0) := by
              dsimp [k,odd]
              split <;> simp_all <;> omega
            have hw : tapeTail ((g,x)::rs)=a.prefix++rep pair k++(if odd then [true] else [])++tapeTail rs := by
              change zeros g++(ones x++tapeTail rs)=_
              rw [hgap,he,cross_word]
            rw [hw,hmode]
            exact .step a k odd _ n ns _ _ _ hr
          next hx => simp at h

#print axioms right_sound
#print axioms scan_sound
end BB6.Agent26F126RunModel
