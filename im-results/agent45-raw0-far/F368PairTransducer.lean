import F368Round
namespace F368

/-- Exact one-round result on finite pair data.  The output tape is
    P(front) ++ [defect] ++ P(back), followed by infinite zeros.
    `ticks` includes the return A sweep, but excludes the initial A->D. -/
structure ScanResult where
  ticks : Nat
  front : List Bool
  defect : Bool
  back : List Bool

def ScanResult.left (s : ScanResult) : Tape :=
  pairs s.front (cons s.defect (pairs s.back blank))

def ScanResult.extend (s : ScanResult) (out : List Bool) (c : Nat) : ScanResult :=
  ⟨(c+s.ticks)+2*out.length, out++s.front, s.defect,s.back⟩

def scanNil : ScanResult := ⟨7,[true,true],false,[]⟩
def scanDouble : ScanResult := scanNil.extend [true,false,true] 10
def scanSingle : ScanResult := scanDouble.extend [true] 12

/-- A total length-decreasing transducer. No machine simulation or fuel is
    needed: two or three input data bits determine every recursive branch. -/
def pairScan (xs : List Bool) : ScanResult :=
  match xs with
  | [] => scanNil
  | [false] => scanNil
  | [true] => scanSingle
  | false::x::ys => ⟨7,[true,true],x,ys⟩
  | [true,false] => scanSingle
  | [true,true] => scanDouble
  | true::false::x::ys => (pairScan (true::(!x)::ys)).extend [true] 12
  | true::true::x::ys => (pairScan ys).extend [true,false,true] (if x then 8 else 10)
termination_by xs.length

def ScanSound (xs : List Bool) (s : ScanResult) : Prop :=
  ∀ r : Tape, run s.ticks (d (pairs xs blank) r) = some (a s.left r)

theorem scanExtend_sound {xs ys : List Bool} {out : List Bool} {c : Nat} {s : ScanResult}
    (h : ∀ r : Tape, run c (d (pairs xs blank) r) = some (d (pairs ys blank) (emit out r)))
    (hs : ScanSound ys s) : ScanSound xs (s.extend out c) := by
  intro r
  have h' := run_comp (run_comp (h r) (hs (emit out r))) (Aemit out s.left r)
  exact (by simpa only [ScanResult.extend,ScanResult.left,pairs_append] using h')

theorem scanNil_sound : ScanSound [] scanNil := by
  intro r
  have h := Dpair0 blank r false
  change run 7 (d (pairs ([false,false] : List Bool) blank) r) = _ at h
  rw [show ([false,false] : List Bool) = [] ++ List.replicate 2 false by rfl,pairs_pad] at h
  exact h

theorem scanDouble_sound : ScanSound [true,true] scanDouble := by
  apply scanExtend_sound (ys := [])
  · intro r
    have h := Dpair11 blank r false
    change run 10 (d (pairs ([true,true,false] : List Bool) blank) r) = _ at h
    rw [show ([true,true,false] : List Bool) = [true,true] ++ List.replicate 1 false by rfl,pairs_pad] at h
    exact h
  · exact scanNil_sound

theorem scanSingle_sound : ScanSound [true] scanSingle := by
  apply scanExtend_sound (ys := [true,true])
  · intro r
    have h := Dpair10 blank r false
    change run 12 (d (pairs ([true,false,false] : List Bool) blank) r) = _ at h
    rw [show ([true,false,false] : List Bool) = [true] ++ List.replicate 2 false by rfl,pairs_pad] at h
    exact h
  · exact scanDouble_sound

theorem pairScan_sound (xs : List Bool) : ScanSound xs (pairScan xs) := by
  cases xs with
  | nil => rw [pairScan]; exact scanNil_sound
  | cons x xs =>
    cases x with
    | false =>
      cases xs with
      | nil =>
        rw [pairScan]
        intro r
        rw [pair_zero_blank]
        exact scanNil_sound r
      | cons y ys =>
        rw [pairScan]
        intro r
        exact Dpair0 (pairs ys blank) r y
    | true =>
      cases xs with
      | nil => rw [pairScan]; exact scanSingle_sound
      | cons y ys =>
        cases ys with
        | nil =>
          cases y with
          | false =>
            rw [pairScan]
            intro r
            rw [show ([true,false] : List Bool) = [true] ++ List.replicate 1 false by rfl,pairs_pad]
            exact scanSingle_sound r
          | true => rw [pairScan]; exact scanDouble_sound
        | cons z zs =>
          cases y with
          | false =>
            rw [pairScan]
            apply scanExtend_sound (ys := true::(!z)::zs)
            · intro r
              exact Dpair10 (pairs zs blank) r z
            · exact pairScan_sound (true::(!z)::zs)
          | true =>
            rw [pairScan]
            apply scanExtend_sound (ys := zs)
            · intro r
              exact Dpair11 (pairs zs blank) r z
            · exact pairScan_sound zs
termination_by xs.length

-- If the caller supplies a right-end configuration, the same finite
-- transducer computes the next A-at-right-end tape, not merely a safe time.
theorem pairScan_round (xs : List Bool) :
    run (4+(pairScan xs).ticks) (a (pairs xs blank) blank) =
      some (a (pairScan xs).left blank) := by
  have hzero : cons false blank = blank := by funext i; cases i <;> rfl
  have h := A00 (pairs xs blank) blank
  change run 4 (a (pairs xs blank) (cons false (cons false blank))) = some (d (pairs xs blank) (cons false blank)) at h
  simp only [hzero] at h
  exact run_comp h (pairScan_sound xs blank)

#print axioms pairScan_sound
#print axioms pairScan_round
end F368
