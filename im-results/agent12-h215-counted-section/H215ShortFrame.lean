import H215CorridorBoundary
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Exact fixed-suffix table for the small marked-terminal frame cases. -/
structure ShortFrameSpec where
  clock : Nat
  lead : Nat
  tailBits : List Bool
  triples : Nat

def shortFrameSpec (b marker : Nat) : ShortFrameSpec :=
  match b,marker with
  | 0,0 => ⟨117,6,[false,false,true],1⟩
  | 0,1 => ⟨125,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true],0⟩
  | 1,0 => ⟨49,1,[false,false,true],3⟩
  | 1,1 => ⟨71,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true],0⟩
  | 2,0 => ⟨42,2,[],2⟩
  | 2,1 => ⟨132,1,[false,false,true],5⟩
  | 3,0 => ⟨74,1,[false,false,true],4⟩
  | 3,1 => ⟨228,0,[false,false,true,true,true,true,false,true,false,false,true],5⟩
  | 4,0 => ⟨75,3,[],3⟩
  | 4,1 => ⟨97,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true],0⟩
  | 5,0 => ⟨126,0,[false,false,true,true,true,true,false,true,false,false,true],4⟩
  | 5,1 => ⟨229,3,[true,true,true,false,true,false,false,true],4⟩
  | 6,0 => ⟨120,3,[true],4⟩
  | 6,1 => ⟨541,3,[true,true,true],8⟩
  | _,_ => ⟨0,0,[],0⟩

def shortFrameInput (b marker : Nat) (w : Tape) : Config :=
  B1 (P b markTail) (cons false (if marker=0 then Z 2 w else pre [true,false,false] (Z 2 w)))
def shortFrameOutput (b marker : Nat) (w : Tape) : Config :=
  let s := shortFrameSpec b marker
  A0 (pre [true,true] (P s.lead (pre s.tailBits blank))) (cons true (Z s.triples w))

private theorem short_zero_blank : cons false blank = blank := by
  funext i; cases i <;> rfl

private theorem short_frame_0_0_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,false,true] blank), cons true (pre [false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [true,true,false,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_0_0_1 (w : Tape) :
  run 40 (⟨Q.D, (pre [true,true,false,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.B, blank, cons true (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_0_0_2 (w : Tape) :
  run 37 (⟨Q.B, blank, cons true (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_0_0 (w : Tape) :
  run 117 (shortFrameInput 0 0 w) = some (shortFrameOutput 0 0 w) := by
  have h := chain (chain (short_frame_0_0_0 w) (short_frame_0_0_1 w)) (short_frame_0_0_2 w)
  change run 117 (shortFrameInput 0 0 w) = some (⟨Q.A, (pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true] w)⟩ : Config) at h
  exact h

private theorem short_frame_0_1_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,false,true] blank), cons true (pre [false,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [true,true,false,true,false,true,false,false,true] blank), cons false (pre [true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_0_1_1 (w : Tape) :
  run 40 (⟨Q.D, (pre [true,true,false,true,false,true,false,false,true] blank), cons false (pre [true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.B, blank, cons true (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_0_1_2 (w : Tape) :
  run 40 (⟨Q.B, blank, cons true (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.E, (pre [false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_0_1_3 (w : Tape) :
  run 5 (⟨Q.E, (pre [false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons false (pre [true] w)⟩ : Config) := rfl

private theorem short_frame_0_1 (w : Tape) :
  run 125 (shortFrameInput 0 1 w) = some (shortFrameOutput 0 1 w) := by
  have h := chain (chain (chain (short_frame_0_1_0 w) (short_frame_0_1_1 w)) (short_frame_0_1_2 w)) (short_frame_0_1_3 w)
  change run 125 (shortFrameInput 0 1 w) = some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons false (pre [true] w)⟩ : Config) at h
  exact h

private theorem short_frame_1_0_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,false,true] blank), cons true (pre [false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.E, (pre [false,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_1_0_1 (w : Tape) :
  run 9 (⟨Q.E, (pre [false,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_1_0 (w : Tape) :
  run 49 (shortFrameInput 1 0 w) = some (shortFrameOutput 1 0 w) := by
  have h := chain (short_frame_1_0_0 w) (short_frame_1_0_1 w)
  change run 49 (shortFrameInput 1 0 w) = some (⟨Q.A, (pre [true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) at h
  exact h

private theorem short_frame_1_1_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,false,true] blank), cons true (pre [false,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.E, (pre [false,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_1_1_1 (w : Tape) :
  run 31 (⟨Q.E, (pre [false,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons false (pre [true] w)⟩ : Config) := rfl

private theorem short_frame_1_1 (w : Tape) :
  run 71 (shortFrameInput 1 1 w) = some (shortFrameOutput 1 1 w) := by
  have h := chain (short_frame_1_1_0 w) (short_frame_1_1_1 w)
  change run 71 (shortFrameInput 1 1 w) = some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons false (pre [true] w)⟩ : Config) at h
  exact h

private theorem short_frame_2_0_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.E, (pre [false,true,false,true,false] blank), cons true (pre [true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_2_0_1 (w : Tape) :
  run 2 (⟨Q.E, (pre [false,true,false,true,false] blank), cons true (pre [true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,true,false] blank), cons false (pre [true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_2_0 (w : Tape) :
  run 42 (shortFrameInput 2 0 w) = some (shortFrameOutput 2 0 w) := by
  have h := chain (short_frame_2_0_0 w) (short_frame_2_0_1 w)
  change run 42 (shortFrameInput 2 0 w) = some (⟨Q.A, (pre [true,true,false,true,false,true,false] blank), cons false (pre [true,true,false,true,true,false,true] w)⟩ : Config) at h
  have he : (⟨Q.A, (pre [true,true,false,true,false,true,false] blank), cons false (pre [true,true,false,true,true,false,true] w)⟩ : Config) = shortFrameOutput 2 0 w := by
    simp only [shortFrameOutput,shortFrameSpec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_zero_blank]
  rw [he] at h
  exact h

private theorem short_frame_2_1_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.E, (pre [false,true,false,true,false] blank), cons true (pre [true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_2_1_1 (w : Tape) :
  run 40 (⟨Q.E, (pre [false,true,false,true,false] blank), cons true (pre [true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.B, (pre [true,false,true,false,true,false,false,true] blank), cons true (pre [true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_2_1_2 (w : Tape) :
  run 40 (⟨Q.B, (pre [true,false,true,false,true,false,false,true] blank), cons true (pre [true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, blank, cons false (pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_2_1_3 (w : Tape) :
  run 12 (⟨Q.D, blank, cons false (pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_2_1 (w : Tape) :
  run 132 (shortFrameInput 2 1 w) = some (shortFrameOutput 2 1 w) := by
  have h := chain (chain (chain (short_frame_2_1_0 w) (short_frame_2_1_1 w)) (short_frame_2_1_2 w)) (short_frame_2_1_3 w)
  change run 132 (shortFrameInput 2 1 w) = some (⟨Q.A, (pre [true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) at h
  exact h

private theorem short_frame_3_0_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [false,false,true,true,true] blank), cons true (pre [false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_3_0_1 (w : Tape) :
  run 34 (⟨Q.D, (pre [false,false,true,true,true] blank), cons true (pre [false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_3_0 (w : Tape) :
  run 74 (shortFrameInput 3 0 w) = some (shortFrameOutput 3 0 w) := by
  have h := chain (short_frame_3_0_0 w) (short_frame_3_0_1 w)
  change run 74 (shortFrameInput 3 0 w) = some (⟨Q.A, (pre [true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) at h
  exact h

private theorem short_frame_3_1_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [false,false,true,true,true] blank), cons true (pre [false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_3_1_1 (w : Tape) :
  run 40 (⟨Q.D, (pre [false,false,true,true,true] blank), cons true (pre [false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [true,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_3_1_2 (w : Tape) :
  run 40 (⟨Q.D, (pre [true,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.F, (pre [true,false,false,true,true] blank), cons false (pre [true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_3_1_3 (w : Tape) :
  run 40 (⟨Q.F, (pre [true,false,false,true,true] blank), cons false (pre [true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [true,true,false,true,false,false,true,true,true] blank), cons true (pre [false,false,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_3_1_4 (w : Tape) :
  run 40 (⟨Q.D, (pre [true,true,false,true,false,false,true,true,true] blank), cons true (pre [false,false,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, blank, cons false (pre [false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_3_1_5 (w : Tape) :
  run 28 (⟨Q.D, blank, cons false (pre [false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_3_1 (w : Tape) :
  run 228 (shortFrameInput 3 1 w) = some (shortFrameOutput 3 1 w) := by
  have h := chain (chain (chain (chain (chain (short_frame_3_1_0 w) (short_frame_3_1_1 w)) (short_frame_3_1_2 w)) (short_frame_3_1_3 w)) (short_frame_3_1_4 w)) (short_frame_3_1_5 w)
  change run 228 (shortFrameInput 3 1 w) = some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) at h
  exact h

private theorem short_frame_4_0_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.C, (pre [true,true,true] blank), cons true (pre [false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_4_0_1 (w : Tape) :
  run 35 (⟨Q.C, (pre [true,true,true] blank), cons true (pre [false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,true,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_4_0 (w : Tape) :
  run 75 (shortFrameInput 4 0 w) = some (shortFrameOutput 4 0 w) := by
  have h := chain (short_frame_4_0_0 w) (short_frame_4_0_1 w)
  change run 75 (shortFrameInput 4 0 w) = some (⟨Q.A, (pre [true,true,false,true,false,true,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) at h
  exact h

private theorem short_frame_4_1_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.C, (pre [true,true,true] blank), cons true (pre [false,true,false,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_4_1_1 (w : Tape) :
  run 40 (⟨Q.C, (pre [true,true,true] blank), cons true (pre [false,true,false,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.F, (pre [true,false,true,false,true,false,true,false,true] blank), cons false (pre [true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_4_1_2 (w : Tape) :
  run 17 (⟨Q.F, (pre [true,false,true,false,true,false,true,false,true] blank), cons false (pre [true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true] blank), cons false (pre [true] w)⟩ : Config) := rfl

private theorem short_frame_4_1 (w : Tape) :
  run 97 (shortFrameInput 4 1 w) = some (shortFrameOutput 4 1 w) := by
  have h := chain (chain (short_frame_4_1_0 w) (short_frame_4_1_1 w)) (short_frame_4_1_2 w)
  change run 97 (shortFrameInput 4 1 w) = some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true] blank), cons false (pre [true] w)⟩ : Config) at h
  exact h

private theorem short_frame_5_0_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [true,false,true,false,true,false,false,true,true] blank), cons false (pre [false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_0_1 (w : Tape) :
  run 40 (⟨Q.D, (pre [true,false,true,false,true,false,false,true,true] blank), cons false (pre [false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.C, (pre [false,true,true,true,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_0_2 (w : Tape) :
  run 40 (⟨Q.C, (pre [false,true,true,true,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.C, (pre [true,true,true,true,false,true,false,false,true] blank), cons true (pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_0_3 (w : Tape) :
  run 6 (⟨Q.C, (pre [true,true,true,true,false,true,false,false,true] blank), cons true (pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_0 (w : Tape) :
  run 126 (shortFrameInput 5 0 w) = some (shortFrameOutput 5 0 w) := by
  have h := chain (chain (chain (short_frame_5_0_0 w) (short_frame_5_0_1 w)) (short_frame_5_0_2 w)) (short_frame_5_0_3 w)
  change run 126 (shortFrameInput 5 0 w) = some (⟨Q.A, (pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) at h
  exact h

private theorem short_frame_5_1_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [true,false,true,false,true,false,false,true,true] blank), cons false (pre [false,false,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_1_1 (w : Tape) :
  run 40 (⟨Q.D, (pre [true,false,true,false,true,false,false,true,true] blank), cons false (pre [false,false,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.C, (pre [false,true,true,true,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_1_2 (w : Tape) :
  run 40 (⟨Q.C, (pre [false,true,true,true,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.C, (pre [true,true,true,true,false,true,false,false,true] blank), cons true (pre [false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_1_3 (w : Tape) :
  run 40 (⟨Q.C, (pre [true,true,true,true,false,true,false,false,true] blank), cons true (pre [false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.B, (pre [false,true,false,false,true,true,true,true,false,true,false,false,true] blank), cons true (pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_1_4 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,false,true,true,true,true,false,true,false,false,true] blank), cons true (pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [true,true,false,false,true,true,true,true,true,true,false,true,false,false,true] blank), cons true (pre [false,false,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_1_5 (w : Tape) :
  run 29 (⟨Q.D, (pre [true,true,false,false,true,true,true,true,true,true,false,true,false,false,true] blank), cons true (pre [false,false,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_5_1 (w : Tape) :
  run 229 (shortFrameInput 5 1 w) = some (shortFrameOutput 5 1 w) := by
  have h := chain (chain (chain (chain (chain (short_frame_5_1_0 w) (short_frame_5_1_1 w)) (short_frame_5_1_2 w)) (short_frame_5_1_3 w)) (short_frame_5_1_4 w)) (short_frame_5_1_5 w)
  change run 229 (shortFrameInput 5 1 w) = some (⟨Q.A, (pre [true,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) at h
  exact h

private theorem short_frame_6_0_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.F, (pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank), cons false (pre [false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_0_1 (w : Tape) :
  run 40 (⟨Q.F, (pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank), cons false (pre [false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.B, (pre [false,true,false,false,true,true,true] blank), cons true (pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_0_2 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,false,true,true,true] blank), cons true (pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,true,false,true,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_0 (w : Tape) :
  run 120 (shortFrameInput 6 0 w) = some (shortFrameOutput 6 0 w) := by
  have h := chain (chain (short_frame_6_0_0 w) (short_frame_6_0_1 w)) (short_frame_6_0_2 w)
  change run 120 (shortFrameInput 6 0 w) = some (⟨Q.A, (pre [true,true,false,true,false,true,false,true,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) at h
  exact h

private theorem short_frame_6_1_0 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons true (pre [false,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.F, (pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank), cons false (pre [false,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_1 (w : Tape) :
  run 40 (⟨Q.F, (pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank), cons false (pre [false,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.B, (pre [false,true,false,false,true,true,true] blank), cons true (pre [true,false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_2 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,false,false,true,true,true] blank), cons true (pre [true,false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,true,false,true,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_3 (w : Tape) :
  run 40 (⟨Q.A, (pre [true,true,false,true,false,true,false,true,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.B, (pre [false,true,true] blank), cons true (pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_4 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,true,true] blank), cons true (pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.B, (pre [false,false,true] blank), cons true (pre [true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_5 (w : Tape) :
  run 40 (⟨Q.B, (pre [false,false,true] blank), cons true (pre [true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.C, (pre [false,true] blank), cons true (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_6 (w : Tape) :
  run 40 (⟨Q.C, (pre [false,true] blank), cons true (pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.C, (pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons true (pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_7 (w : Tape) :
  run 40 (⟨Q.C, (pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank), cons true (pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [true,false,true,true] blank), cons true (pre [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_8 (w : Tape) :
  run 40 (⟨Q.D, (pre [true,false,true,true] blank), cons true (pre [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.D, (pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_9 (w : Tape) :
  run 40 (⟨Q.D, (pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank), cons false (pre [true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.F, (pre [true,false,true,false,true,false,true,false,false,true,true,true] blank), cons false (pre [true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_10 (w : Tape) :
  run 40 (⟨Q.F, (pre [true,false,true,false,true,false,true,false,false,true,true,true] blank), cons false (pre [true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.E, (pre [false,false,true,true,true,true] blank), cons true (pre [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_11 (w : Tape) :
  run 40 (⟨Q.E, (pre [false,false,true,true,true,true] blank), cons true (pre [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.C, (pre [false,true,true,true,true,true] blank), cons true (pre [true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_12 (w : Tape) :
  run 40 (⟨Q.C, (pre [false,true,true,true,true,true] blank), cons true (pre [true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.B, (pre [false,false,true,true,true,true,true,true] blank), cons true (pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1_13 (w : Tape) :
  run 21 (⟨Q.B, (pre [false,false,true,true,true,true,true,true] blank), cons true (pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) =
    some (⟨Q.A, (pre [true,true,false,true,false,true,false,true,true,true,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) := rfl

private theorem short_frame_6_1 (w : Tape) :
  run 541 (shortFrameInput 6 1 w) = some (shortFrameOutput 6 1 w) := by
  have h := chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (short_frame_6_1_0 w) (short_frame_6_1_1 w)) (short_frame_6_1_2 w)) (short_frame_6_1_3 w)) (short_frame_6_1_4 w)) (short_frame_6_1_5 w)) (short_frame_6_1_6 w)) (short_frame_6_1_7 w)) (short_frame_6_1_8 w)) (short_frame_6_1_9 w)) (short_frame_6_1_10 w)) (short_frame_6_1_11 w)) (short_frame_6_1_12 w)) (short_frame_6_1_13 w)
  change run 541 (shortFrameInput 6 1 w) = some (⟨Q.A, (pre [true,true,false,true,false,true,false,true,true,true,true] blank), cons false (pre [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w)⟩ : Config) at h
  exact h

attribute [local irreducible] run

theorem short_frame_fixed (b marker : Nat) (hb : b≤6) (hm : marker≤1) (w : Tape) :
    run (shortFrameSpec b marker).clock (shortFrameInput b marker w) = some (shortFrameOutput b marker w) := by
  have h : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  have hmk : marker=0 ∨ marker=1 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hmk with rfl|rfl
  · exact short_frame_0_0 w
  · exact short_frame_0_1 w
  · exact short_frame_1_0 w
  · exact short_frame_1_1 w
  · exact short_frame_2_0 w
  · exact short_frame_2_1 w
  · exact short_frame_3_0 w
  · exact short_frame_3_1 w
  · exact short_frame_4_0 w
  · exact short_frame_4_1 w
  · exact short_frame_5_0 w
  · exact short_frame_5_1 w
  · exact short_frame_6_0 w
  · exact short_frame_6_1 w

/-- Absorb the untouched remainder of the triple stack. This proves
    the entire small-frame family, not a finite scan in z. -/
theorem short_frame_return (b marker z : Nat) (hb : b≤6) (hm : marker≤1) (hz : 2≤z) :
    let s := shortFrameSpec b marker
    let total := s.triples+(z-2)
    run (s.clock+14*(total/2)) (payloadFrame b 0 z marker 1) =
      some (A0 (pre [true,true] (P (s.lead+3*(total/2)) (pre s.tailBits blank)))
        (cons true (Z (total%2) blank))) := by
  dsimp only
  let s := shortFrameSpec b marker
  let w := Z (z-2) blank
  let total := s.triples+(z-2)
  have hZ : Z 2 w=Z z blank := by
    dsimp [w]
    rw [show Z 2 (Z (z-2) blank)=Z (2+(z-2)) blank from rep_add [true,false,true] 2 (z-2) blank]
    congr 1; omega
  have hsrc : shortFrameInput b marker w=payloadFrame b 0 z marker 1 := by
    unfold shortFrameInput payloadFrame frameTail
    rw [hZ]
    rfl
  have h := short_frame_fixed b marker hb hm w
  rw [hsrc] at h
  change run s.clock _ = some (A0 (pre [true,true] (P s.lead (pre s.tailBits blank))) (cons true (Z s.triples w))) at h
  have hR : Z s.triples w = Z (2*(total/2)) (Z (total%2) blank) := by
    dsimp only [w,total]
    rw [show Z s.triples (Z (z-2) blank)=Z (s.triples+(z-2)) blank from rep_add [true,false,true] s.triples (z-2) blank,
        show Z (2*((s.triples+(z-2))/2)) (Z ((s.triples+(z-2))%2) blank)=Z (2*((s.triples+(z-2))/2)+(s.triples+(z-2))%2) blank from rep_add [true,false,true] _ _ blank]
    congr 1; omega
  rw [hR,z_align] at h
  exact chain h (a_sweep s.lead (total/2) (pre s.tailBits blank) (cons true (Z (total%2) blank)))

/-- Explicit nominal mass may decrease by at most three in the small
    marked-terminal frame family. The leading exponent is at least
    three times half of the untouched triples. -/
theorem short_frame_mass (b marker z : Nat) (hb : b≤6) (hm : marker≤1) (hz : 2≤z) :
    let s := shortFrameSpec b marker
    let total := s.triples+(z-2)
    2*b+3*z+3*marker ≤ 2*(s.lead+3*(total/2))+s.tailBits.length+3*(total%2) ∧
    3*((z-2)/2) ≤ s.lead+3*(total/2) := by
  dsimp only
  have h : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  have hmk : marker=0 ∨ marker=1 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hmk with rfl|rfl <;>
    simp only [shortFrameSpec,List.length_cons,List.length_nil] <;> omega

#print axioms short_frame_fixed
#print axioms short_frame_return
#print axioms short_frame_mass
end H215
