import H215Balanced
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- Counted C0 exit for a bounded inner alternating block. The prefix of
two right triples is sufficient; the untouched suffix is arbitrary. -/
structure ShortC0Spec where
  clock : Nat
  lead : Nat
  tailBits : List Bool
  triples : Nat

def shortC0Spec (b tag s : Nat) : ShortC0Spec :=
  match b,tag,s with
  | 2,0,0 => ⟨35,0,[false,false,true,true,true,true,false,true,false,false,true],0⟩
  | 2,0,1 => ⟨139,6,[false,false,true],2⟩
  | 2,0,2 => ⟨63,0,[false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true],0⟩
  | 2,1,0 => ⟨131,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true],0⟩
  | 2,1,1 => ⟨43,2,[],2⟩
  | 2,1,2 => ⟨75,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true],0⟩
  | 3,0,0 => ⟨65,0,[false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true],0⟩
  | 3,0,1 => ⟨77,1,[false,false,true],4⟩
  | 3,0,2 => ⟨331,1,[false,false,true],8⟩
  | 3,1,0 => ⟨77,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true],0⟩
  | 3,1,1 => ⟨75,1,[false,false,true],4⟩
  | 3,1,2 => ⟨136,1,[false,false,true],5⟩
  | 4,0,0 => ⟨333,1,[false,false,true],8⟩
  | 4,0,1 => ⟨76,2,[],3⟩
  | 4,0,2 => ⟨234,0,[false,false,true,true,true,true,false,true,false,false,true],5⟩
  | 4,1,0 => ⟨138,1,[false,false,true],5⟩
  | 4,1,1 => ⟨76,3,[],3⟩
  | 4,1,2 => ⟨232,0,[false,false,true,true,true,true,false,true,false,false,true],5⟩
  | 5,0,0 => ⟨236,0,[false,false,true,true,true,true,false,true,false,false,true],5⟩
  | 5,0,1 => ⟨114,1,[false,false,true],5⟩
  | 5,0,2 => ⟨101,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true],0⟩
  | 5,1,0 => ⟨234,0,[false,false,true,true,true,true,false,true,false,false,true],5⟩
  | 5,1,1 => ⟨127,0,[false,false,true,true,true,true,false,true,false,false,true],4⟩
  | 5,1,2 => ⟨101,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true],0⟩
  | 6,0,0 => ⟨103,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true],0⟩
  | 6,0,1 => ⟨121,3,[],4⟩
  | 6,0,2 => ⟨153,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true],0⟩
  | 6,1,0 => ⟨103,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true],0⟩
  | 6,1,1 => ⟨121,3,[true],4⟩
  | 6,1,2 => ⟨233,3,[true,true,true,false,true,false,false,true],4⟩
  | 7,0,0 => ⟨155,0,[false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true],0⟩
  | 7,0,1 => ⟨178,0,[false,false,true,true,true,true,false,true,false,false,true],5⟩
  | 7,0,2 => ⟨329,0,[false,false,true,true,true,true,false,true,false,false,true],6⟩
  | 7,1,0 => ⟨235,3,[true,true,true,false,true,false,false,true],4⟩
  | 7,1,1 => ⟨176,1,[false,false,true],7⟩
  | 7,1,2 => ⟨545,3,[true,true,true],8⟩
  | _,_,_ => ⟨0,0,[],0⟩

def shortC0Input (b tag s : Nat) (w : Tape) : Config :=
  C0 (Ones s (P b (terminalTail tag))) (Z 2 w)

def shortC0Output (b tag s : Nat) (w : Tape) : Config :=
  let v := shortC0Spec b tag s
  A0 (pre [true,true] (P v.lead (pre v.tailBits blank))) (cons true (Z v.triples w))

private theorem short_c0_zero_blank : cons false blank = blank := by
  funext i; cases i <;> rfl

private theorem short_c0_2_0_0_0 (w : Tape) :
  run 35 (⟨Q.C, pre [false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_2_0_0 (w : Tape) :
  run 35 (shortC0Input 2 0 0 w) = some (shortC0Output 2 0 0 w) := by
  have h := (short_c0_2_0_0_0 w)
  change run 35 (shortC0Input 2 0 0 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 2 0 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_2_0_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true] blank, pre [false,true,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_0_1_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true] blank, pre [false,true,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [false,true,true] blank, pre [false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_0_1_2 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,true] blank, pre [false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_0_1_3 (w : Tape) :
  run 19 (⟨Q.F, pre [true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_0_1 (w : Tape) :
  run 139 (shortC0Input 2 0 1 w) = some (shortC0Output 2 0 1 w) := by
  have h := (chain (chain (chain (short_c0_2_0_1_0 w) (short_c0_2_0_1_1 w)) (short_c0_2_0_1_2 w)) (short_c0_2_0_1_3 w))
  change run 139 (shortC0Input 2 0 1 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 2 0 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_2_0_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [false,true] blank, pre [true,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_0_2_1 (w : Tape) :
  run 23 (⟨Q.C, pre [false,true] blank, pre [true,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_2_0_2 (w : Tape) :
  run 63 (shortC0Input 2 0 2 w) = some (shortC0Output 2 0 2 w) := by
  have h := (chain (short_c0_2_0_2_0 w) (short_c0_2_0_2_1 w))
  change run 63 (shortC0Input 2 0 2 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 2 0 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_2_1_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_1_0_1 (w : Tape) :
  run 40 (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_1_0_2 (w : Tape) :
  run 40 (⟨Q.B, pre [] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_1_0_3 (w : Tape) :
  run 11 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_2_1_0 (w : Tape) :
  run 131 (shortC0Input 2 1 0 w) = some (shortC0Output 2 1 0 w) := by
  have h := (chain (chain (chain (short_c0_2_1_0_0 w) (short_c0_2_1_0_1 w)) (short_c0_2_1_0_2 w)) (short_c0_2_1_0_3 w))
  change run 131 (shortC0Input 2 1 0 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 2 1 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_2_1_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false] blank, pre [true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_1_1_1 (w : Tape) :
  run 3 (⟨Q.C, pre [true,false,true,false] blank, pre [true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false] blank, pre [false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_1_1 (w : Tape) :
  run 43 (shortC0Input 2 1 1 w) = some (shortC0Output 2 1 1 w) := by
  have h := (chain (short_c0_2_1_1_0 w) (short_c0_2_1_1_1 w))
  change run 43 (shortC0Input 2 1 1 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false] blank, pre [false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false] blank, pre [false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 2 1 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_2_1_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_2_1_2_1 (w : Tape) :
  run 35 (⟨Q.B, pre [] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_2_1_2 (w : Tape) :
  run 75 (shortC0Input 2 1 2 w) = some (shortC0Output 2 1 2 w) := by
  have h := (chain (short_c0_2_1_2_0 w) (short_c0_2_1_2_1 w))
  change run 75 (shortC0Input 2 1 2 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 2 1 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_3_0_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,true] blank, pre [false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_0_1 (w : Tape) :
  run 25 (⟨Q.E, pre [false,true] blank, pre [false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_0 (w : Tape) :
  run 65 (shortC0Input 3 0 0 w) = some (shortC0Output 3 0 0 w) := by
  have h := (chain (short_c0_3_0_0_0 w) (short_c0_3_0_0_1 w))
  change run 65 (shortC0Input 3 0 0 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 3 0 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_3_0_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,false,false,true,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_1_1 (w : Tape) :
  run 37 (⟨Q.B, pre [true,false,false,true,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_1 (w : Tape) :
  run 77 (shortC0Input 3 0 1 w) = some (shortC0Output 3 0 1 w) := by
  have h := (chain (short_c0_3_0_1_0 w) (short_c0_3_0_1_1 w))
  change run 77 (shortC0Input 3 0 1 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 3 0 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_3_0_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [] blank, pre [false,true,false,false,true,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_2_1 (w : Tape) :
  run 40 (⟨Q.B, pre [] blank, pre [false,true,false,false,true,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,false,true,true] blank, pre [false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_2_2 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,false,true,true] blank, pre [false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_2_3 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_2_4 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_2_5 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_2_6 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,true,true,true,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_2_7 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,true,true,true,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [] blank, pre [false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_2_8 (w : Tape) :
  run 11 (⟨Q.B, pre [] blank, pre [false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_0_2 (w : Tape) :
  run 331 (shortC0Input 3 0 2 w) = some (shortC0Output 3 0 2 w) := by
  have h := (chain (chain (chain (chain (chain (chain (chain (chain (short_c0_3_0_2_0 w) (short_c0_3_0_2_1 w)) (short_c0_3_0_2_2 w)) (short_c0_3_0_2_3 w)) (short_c0_3_0_2_4 w)) (short_c0_3_0_2_5 w)) (short_c0_3_0_2_6 w)) (short_c0_3_0_2_7 w)) (short_c0_3_0_2_8 w))
  change run 331 (shortC0Input 3 0 2 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 3 0 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_3_1_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,true] blank, pre [true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_1_0_1 (w : Tape) :
  run 37 (⟨Q.B, pre [false,true] blank, pre [true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_3_1_0 (w : Tape) :
  run 77 (shortC0Input 3 1 0 w) = some (shortC0Output 3 1 0 w) := by
  have h := (chain (short_c0_3_1_0_0 w) (short_c0_3_1_0_1 w))
  change run 77 (shortC0Input 3 1 0 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 3 1 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_3_1_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,false,false,true,true,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_1_1_1 (w : Tape) :
  run 35 (⟨Q.B, pre [true,false,false,true,true,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_1_1 (w : Tape) :
  run 75 (shortC0Input 3 1 1 w) = some (shortC0Output 3 1 1 w) := by
  have h := (chain (short_c0_3_1_1_0 w) (short_c0_3_1_1_1 w))
  change run 75 (shortC0Input 3 1 1 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 3 1 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_3_1_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_1_2_1 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,false] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_1_2_2 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_1_2_3 (w : Tape) :
  run 16 (⟨Q.D, pre [true,false,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_3_1_2 (w : Tape) :
  run 136 (shortC0Input 3 1 2 w) = some (shortC0Output 3 1 2 w) := by
  have h := (chain (chain (chain (short_c0_3_1_2_0 w) (short_c0_3_1_2_1 w)) (short_c0_3_1_2_2 w)) (short_c0_3_1_2_3 w))
  change run 136 (shortC0Input 3 1 2 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 3 1 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_4_0_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [] blank, pre [true,false,true,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_0_1 (w : Tape) :
  run 40 (⟨Q.B, pre [] blank, pre [true,false,true,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,false,true,true] blank, pre [true,false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_0_2 (w : Tape) :
  run 40 (⟨Q.E, pre [false,false,true,true] blank, pre [true,false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_0_3 (w : Tape) :
  run 40 (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_0_4 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_0_5 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_0_6 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,true,true,true,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_0_7 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,true,true,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_0_8 (w : Tape) :
  run 13 (⟨Q.B, pre [] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_0 (w : Tape) :
  run 333 (shortC0Input 4 0 0 w) = some (shortC0Output 4 0 0 w) := by
  have h := (chain (chain (chain (chain (chain (chain (chain (chain (short_c0_4_0_0_0 w) (short_c0_4_0_0_1 w)) (short_c0_4_0_0_2 w)) (short_c0_4_0_0_3 w)) (short_c0_4_0_0_4 w)) (short_c0_4_0_0_5 w)) (short_c0_4_0_0_6 w)) (short_c0_4_0_0_7 w)) (short_c0_4_0_0_8 w))
  change run 333 (shortC0Input 4 0 0 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 4 0 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_4_0_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true] blank, pre [false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_1_1 (w : Tape) :
  run 36 (⟨Q.B, pre [true] blank, pre [false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false] blank, pre [false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_1 (w : Tape) :
  run 76 (shortC0Input 4 0 1 w) = some (shortC0Output 4 0 1 w) := by
  have h := (chain (short_c0_4_0_1_0 w) (short_c0_4_0_1_1 w))
  change run 76 (shortC0Input 4 0 1 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false] blank, pre [false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false] blank, pre [false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 4 0 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_4_0_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,false,true,true] blank, pre [true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_2_1 (w : Tape) :
  run 40 (⟨Q.E, pre [false,false,true,true] blank, pre [true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_2_2 (w : Tape) :
  run 40 (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_2_3 (w : Tape) :
  run 40 (⟨Q.B, pre [true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,false,true,true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_2_4 (w : Tape) :
  run 40 (⟨Q.E, pre [false,false,true,true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_2_5 (w : Tape) :
  run 34 (⟨Q.B, pre [true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_0_2 (w : Tape) :
  run 234 (shortC0Input 4 0 2 w) = some (shortC0Output 4 0 2 w) := by
  have h := (chain (chain (chain (chain (chain (short_c0_4_0_2_0 w) (short_c0_4_0_2_1 w)) (short_c0_4_0_2_2 w)) (short_c0_4_0_2_3 w)) (short_c0_4_0_2_4 w)) (short_c0_4_0_2_5 w))
  change run 234 (shortC0Input 4 0 2 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 4 0 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_4_1_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_0_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,false,true] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_0_2 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,false,true] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_0_3 (w : Tape) :
  run 18 (⟨Q.C, pre [true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_0 (w : Tape) :
  run 138 (shortC0Input 4 1 0 w) = some (shortC0Output 4 1 0 w) := by
  have h := (chain (chain (chain (short_c0_4_1_0_0 w) (short_c0_4_1_0_1 w)) (short_c0_4_1_0_2 w)) (short_c0_4_1_0_3 w))
  change run 138 (shortC0Input 4 1 0 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 4 1 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_4_1_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,true] blank, pre [false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_1_1 (w : Tape) :
  run 36 (⟨Q.B, pre [true,true] blank, pre [false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_1 (w : Tape) :
  run 76 (shortC0Input 4 1 1 w) = some (shortC0Output 4 1 1 w) := by
  have h := (chain (short_c0_4_1_1_0 w) (short_c0_4_1_1_1 w))
  change run 76 (shortC0Input 4 1 1 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 4 1 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_4_1_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,false,true,true,true] blank, pre [true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_2_1 (w : Tape) :
  run 40 (⟨Q.E, pre [false,false,true,true,true] blank, pre [true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_2_2 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_2_3 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,false,true,true,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_2_4 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,false,true,true,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_2_5 (w : Tape) :
  run 32 (⟨Q.C, pre [] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_4_1_2 (w : Tape) :
  run 232 (shortC0Input 4 1 2 w) = some (shortC0Output 4 1 2 w) := by
  have h := (chain (chain (chain (chain (chain (short_c0_4_1_2_0 w) (short_c0_4_1_2_1 w)) (short_c0_4_1_2_2 w)) (short_c0_4_1_2_3 w)) (short_c0_4_1_2_4 w)) (short_c0_4_1_2_5 w))
  change run 232 (shortC0Input 4 1 2 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 4 1 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_5_0_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,true] blank, pre [true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_0_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,true] blank, pre [true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,false,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_0_2 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,false,false,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,false,true] blank, pre [true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_0_3 (w : Tape) :
  run 40 (⟨Q.B, pre [false,false,true] blank, pre [true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_0_4 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_0_5 (w : Tape) :
  run 36 (⟨Q.D, pre [false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_0 (w : Tape) :
  run 236 (shortC0Input 5 0 0 w) = some (shortC0Output 5 0 0 w) := by
  have h := (chain (chain (chain (chain (chain (short_c0_5_0_0_0 w) (short_c0_5_0_0_1 w)) (short_c0_5_0_0_2 w)) (short_c0_5_0_0_3 w)) (short_c0_5_0_0_4 w)) (short_c0_5_0_0_5 w))
  change run 236 (shortC0Input 5 0 0 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 5 0 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_5_0_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_1_1 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [false,false,true,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_1_2 (w : Tape) :
  run 34 (⟨Q.D, pre [false,false,true,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_1 (w : Tape) :
  run 114 (shortC0Input 5 0 1 w) = some (shortC0Output 5 0 1 w) := by
  have h := (chain (chain (short_c0_5_0_1_0 w) (short_c0_5_0_1_1 w)) (short_c0_5_0_1_2 w))
  change run 114 (shortC0Input 5 0 1 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 5 0 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_5_0_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,false,true] blank, pre [false,false,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_2_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,false,true] blank, pre [false,false,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,true,true,false,true,false,true,false] blank, pre [true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_2_2 (w : Tape) :
  run 21 (⟨Q.B, pre [true,true,true,false,true,false,true,false] blank, pre [true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_5_0_2 (w : Tape) :
  run 101 (shortC0Input 5 0 2 w) = some (shortC0Output 5 0 2 w) := by
  have h := (chain (chain (short_c0_5_0_2_0 w) (short_c0_5_0_2_1 w)) (short_c0_5_0_2_2 w))
  change run 101 (shortC0Input 5 0 2 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false] blank, pre [false,true] w⟩ : Config) = shortC0Output 5 0 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_5_1_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,true,true] blank, pre [true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_0_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,true,true] blank, pre [true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_0_2 (w : Tape) :
  run 40 (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_0_3 (w : Tape) :
  run 40 (⟨Q.B, pre [true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,false,true,true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_0_4 (w : Tape) :
  run 40 (⟨Q.E, pre [false,false,true,true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_0_5 (w : Tape) :
  run 34 (⟨Q.B, pre [true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_0 (w : Tape) :
  run 234 (shortC0Input 5 1 0 w) = some (shortC0Output 5 1 0 w) := by
  have h := (chain (chain (chain (chain (chain (short_c0_5_1_0_0 w) (short_c0_5_1_0_1 w)) (short_c0_5_1_0_2 w)) (short_c0_5_1_0_3 w)) (short_c0_5_1_0_4 w)) (short_c0_5_1_0_5 w))
  change run 234 (shortC0Input 5 1 0 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 5 1 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_5_1_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_1_1 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [false,false,true,true,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_1_2 (w : Tape) :
  run 40 (⟨Q.D, pre [false,false,true,true,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,true,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_1_3 (w : Tape) :
  run 7 (⟨Q.B, pre [true,true,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_1 (w : Tape) :
  run 127 (shortC0Input 5 1 1 w) = some (shortC0Output 5 1 1 w) := by
  have h := (chain (chain (chain (short_c0_5_1_1_0 w) (short_c0_5_1_1_1 w)) (short_c0_5_1_1_2 w)) (short_c0_5_1_1_3 w))
  change run 127 (shortC0Input 5 1 1 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 5 1 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_5_1_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,false,true,true] blank, pre [false,false,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_2_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,false,true,true] blank, pre [false,false,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,true,true,false,true,false,true,false,true] blank, pre [true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_2_2 (w : Tape) :
  run 21 (⟨Q.B, pre [true,true,true,false,true,false,true,false,true] blank, pre [true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_5_1_2 (w : Tape) :
  run 101 (shortC0Input 5 1 2 w) = some (shortC0Output 5 1 2 w) := by
  have h := (chain (chain (short_c0_5_1_2_0 w) (short_c0_5_1_2_1 w)) (short_c0_5_1_2_2 w))
  change run 101 (shortC0Input 5 1 2 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 5 1 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_6_0_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,false,false,true] blank, pre [false,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_0_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,false,false,true] blank, pre [false,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_0_2 (w : Tape) :
  run 23 (⟨Q.F, pre [true,false,true,false,true,false] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_0 (w : Tape) :
  run 103 (shortC0Input 6 0 0 w) = some (shortC0Output 6 0 0 w) := by
  have h := (chain (chain (short_c0_6_0_0_0 w) (short_c0_6_0_0_1 w)) (short_c0_6_0_0_2 w))
  change run 103 (shortC0Input 6 0 0 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false] blank, pre [false,true] w⟩ : Config) = shortC0Output 6 0 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_6_0_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_1_1 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,false,false,true,true] blank, pre [false,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_1_2 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,false,false,true,true] blank, pre [false,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_1_3 (w : Tape) :
  run 1 (⟨Q.F, pre [true,false,true,false,true,false,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_1 (w : Tape) :
  run 121 (shortC0Input 6 0 1 w) = some (shortC0Output 6 0 1 w) := by
  have h := (chain (chain (chain (short_c0_6_0_1_0 w) (short_c0_6_0_1_1 w)) (short_c0_6_0_1_2 w)) (short_c0_6_0_1_3 w))
  change run 121 (shortC0Input 6 0 1 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 6 0 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_6_0_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_2_1 (w : Tape) :
  run 40 (⟨Q.B, pre [true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,false,true,true,true] blank, pre [false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_2_2 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,false,true,true,true] blank, pre [false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,false,true] blank, pre [true,true,false,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_2_3 (w : Tape) :
  run 33 (⟨Q.C, pre [true,false,true,false,false,true] blank, pre [true,true,false,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_6_0_2 (w : Tape) :
  run 153 (shortC0Input 6 0 2 w) = some (shortC0Output 6 0 2 w) := by
  have h := (chain (chain (chain (short_c0_6_0_2_0 w) (short_c0_6_0_2_1 w)) (short_c0_6_0_2_2 w)) (short_c0_6_0_2_3 w))
  change run 153 (shortC0Input 6 0 2 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 6 0 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_6_1_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,false,false,true,true] blank, pre [false,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_0_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,false,false,true,true] blank, pre [false,false,false,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_0_2 (w : Tape) :
  run 23 (⟨Q.F, pre [true,false,true,false,true,false,true] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_0 (w : Tape) :
  run 103 (shortC0Input 6 1 0 w) = some (shortC0Output 6 1 0 w) := by
  have h := (chain (chain (short_c0_6_1_0_0 w) (short_c0_6_1_0_1 w)) (short_c0_6_1_0_2 w))
  change run 103 (shortC0Input 6 1 0 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 6 1 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_6_1_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_1_1 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,false,false,true,true,true] blank, pre [false,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_1_2 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,false,false,true,true,true] blank, pre [false,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_1_3 (w : Tape) :
  run 1 (⟨Q.F, pre [true,false,true,false,true,false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_1 (w : Tape) :
  run 121 (shortC0Input 6 1 1 w) = some (shortC0Output 6 1 1 w) := by
  have h := (chain (chain (chain (short_c0_6_1_1_0 w) (short_c0_6_1_1_1 w)) (short_c0_6_1_1_2 w)) (short_c0_6_1_1_3 w))
  change run 121 (shortC0Input 6 1 1 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 6 1 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_6_1_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_2_1 (w : Tape) :
  run 40 (⟨Q.B, pre [true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,false,true,true,true,true] blank, pre [false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_2_2 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,false,true,true,true,true] blank, pre [false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_2_3 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_2_4 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,true,true,true,true,true,false,true,false,false,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_2_5 (w : Tape) :
  run 33 (⟨Q.D, pre [true,false,true,true,true,true,true,true,false,true,false,false,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_6_1_2 (w : Tape) :
  run 233 (shortC0Input 6 1 2 w) = some (shortC0Output 6 1 2 w) := by
  have h := (chain (chain (chain (chain (chain (short_c0_6_1_2_0 w) (short_c0_6_1_2_1 w)) (short_c0_6_1_2_2 w)) (short_c0_6_1_2_3 w)) (short_c0_6_1_2_4 w)) (short_c0_6_1_2_5 w))
  change run 233 (shortC0Input 6 1 2 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 6 1 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_7_0_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_0_1 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [false,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_0_2 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,true,true,false,true,false,false,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_0_3 (w : Tape) :
  run 35 (⟨Q.B, pre [true,true,true,false,true,false,false,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_0 (w : Tape) :
  run 155 (shortC0Input 7 0 0 w) = some (shortC0Output 7 0 0 w) := by
  have h := (chain (chain (chain (short_c0_7_0_0_0 w) (short_c0_7_0_0_1 w)) (short_c0_7_0_0_2 w)) (short_c0_7_0_0_3 w))
  change run 155 (shortC0Input 7 0 0 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true] w⟩ : Config) = shortC0Output 7 0 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_7_0_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_1_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,false,true,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_1_2 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,false,true,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,false,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_1_3 (w : Tape) :
  run 40 (⟨Q.B, pre [false,false,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true] blank, pre [true,false,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_1_4 (w : Tape) :
  run 18 (⟨Q.C, pre [true] blank, pre [true,false,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_1 (w : Tape) :
  run 178 (shortC0Input 7 0 1 w) = some (shortC0Output 7 0 1 w) := by
  have h := (chain (chain (chain (chain (short_c0_7_0_1_0 w) (short_c0_7_0_1_1 w)) (short_c0_7_0_1_2 w)) (short_c0_7_0_1_3 w)) (short_c0_7_0_1_4 w))
  change run 178 (shortC0Input 7 0 1 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 7 0 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_7_0_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_2_1 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_2_2 (w : Tape) :
  run 40 (⟨Q.D, pre [false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_2_3 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,true,false,true] blank, pre [true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_2_4 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true] blank, pre [true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_2_5 (w : Tape) :
  run 40 (⟨Q.B, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_2_6 (w : Tape) :
  run 40 (⟨Q.D, pre [false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,false,true,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_2_7 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,false,true,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,false,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_2_8 (w : Tape) :
  run 9 (⟨Q.F, pre [true,false,true,false,false,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_0_2 (w : Tape) :
  run 329 (shortC0Input 7 0 2 w) = some (shortC0Output 7 0 2 w) := by
  have h := (chain (chain (chain (chain (chain (chain (chain (chain (short_c0_7_0_2_0 w) (short_c0_7_0_2_1 w)) (short_c0_7_0_2_2 w)) (short_c0_7_0_2_3 w)) (short_c0_7_0_2_4 w)) (short_c0_7_0_2_5 w)) (short_c0_7_0_2_6 w)) (short_c0_7_0_2_7 w)) (short_c0_7_0_2_8 w))
  change run 329 (shortC0Input 7 0 2 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 7 0 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_7_1_0_0 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [false,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_0_1 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [false,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [false,true,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_0_2 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_0_3 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,false,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_0_4 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,true,true,true,true,true,false,true,false,false,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_0_5 (w : Tape) :
  run 35 (⟨Q.C, pre [true,true,true,true,true,true,false,true,false,false,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_0 (w : Tape) :
  run 235 (shortC0Input 7 1 0 w) = some (shortC0Output 7 1 0 w) := by
  have h := (chain (chain (chain (chain (chain (short_c0_7_1_0_0 w) (short_c0_7_1_0_1 w)) (short_c0_7_1_0_2 w)) (short_c0_7_1_0_3 w)) (short_c0_7_1_0_4 w)) (short_c0_7_1_0_5 w))
  change run 235 (shortC0Input 7 1 0 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 7 1 0 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_7_1_1_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_1_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,false,true,true,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_1_2 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,false,true,true,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,false,true,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_1_3 (w : Tape) :
  run 40 (⟨Q.B, pre [false,false,true,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_1_4 (w : Tape) :
  run 16 (⟨Q.D, pre [true,false,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_1 (w : Tape) :
  run 176 (shortC0Input 7 1 1 w) = some (shortC0Output 7 1 1 w) := by
  have h := (chain (chain (chain (chain (short_c0_7_1_1_0 w) (short_c0_7_1_1_1 w)) (short_c0_7_1_1_2 w)) (short_c0_7_1_1_3 w)) (short_c0_7_1_1_4 w))
  change run 176 (shortC0Input 7 1 1 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 7 1 1 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

private theorem short_c0_7_1_2_0 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [false,true,false,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_1 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [false,true,false,false,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_2 (w : Tape) :
  run 40 (⟨Q.D, pre [false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,true,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_3 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,true,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,true,false,true,true] blank, pre [true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_4 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,true] blank, pre [true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [false,true,false,true,false,false,true] blank, pre [true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_5 (w : Tape) :
  run 40 (⟨Q.D, pre [false,true,false,true,false,false,true] blank, pre [true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [] blank, pre [false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_6 (w : Tape) :
  run 40 (⟨Q.B, pre [] blank, pre [false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_7 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [false,true] blank, pre [false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_8 (w : Tape) :
  run 40 (⟨Q.D, pre [false,true] blank, pre [false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_9 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,false,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,false,true,true,true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_10 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,false,true,true,true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.C, pre [true,true,true,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_11 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,true,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.B, pre [true,true,true,true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_12 (w : Tape) :
  run 40 (⟨Q.B, pre [true,true,true,true] blank, pre [false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,false,true,true,true,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2_13 (w : Tape) :
  run 25 (⟨Q.D, pre [true,true,false,true,false,false,true,true,true,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,true,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) := rfl

private theorem short_c0_7_1_2 (w : Tape) :
  run 545 (shortC0Input 7 1 2 w) = some (shortC0Output 7 1 2 w) := by
  have h := (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (short_c0_7_1_2_0 w) (short_c0_7_1_2_1 w)) (short_c0_7_1_2_2 w)) (short_c0_7_1_2_3 w)) (short_c0_7_1_2_4 w)) (short_c0_7_1_2_5 w)) (short_c0_7_1_2_6 w)) (short_c0_7_1_2_7 w)) (short_c0_7_1_2_8 w)) (short_c0_7_1_2_9 w)) (short_c0_7_1_2_10 w)) (short_c0_7_1_2_11 w)) (short_c0_7_1_2_12 w)) (short_c0_7_1_2_13 w))
  change run 545 (shortC0Input 7 1 2 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,true,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,true,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true] w⟩ : Config) = shortC0Output 7 1 2 w := by
    simp only [shortC0Output,shortC0Spec,A0,P,Z,rep,pre,List.foldr_cons,List.foldr_nil,short_c0_zero_blank]
  rw [he] at h
  exact h

attribute [local irreducible] run

theorem short_c0_fixed (b tag s : Nat) (hb : 2≤b) (hB : b≤7)
    (ht : tag≤1) (hs : s≤2) (w : Tape) :
    run (shortC0Spec b tag s).clock (shortC0Input b tag s w) =
      some (shortC0Output b tag s w) := by
  have hb' : b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  have ht' : tag=0 ∨ tag=1 := by omega
  have hs' : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht' with rfl|rfl <;> rcases hs' with rfl|rfl|rfl
  · exact short_c0_2_0_0 w
  · exact short_c0_2_0_1 w
  · exact short_c0_2_0_2 w
  · exact short_c0_2_1_0 w
  · exact short_c0_2_1_1 w
  · exact short_c0_2_1_2 w
  · exact short_c0_3_0_0 w
  · exact short_c0_3_0_1 w
  · exact short_c0_3_0_2 w
  · exact short_c0_3_1_0 w
  · exact short_c0_3_1_1 w
  · exact short_c0_3_1_2 w
  · exact short_c0_4_0_0 w
  · exact short_c0_4_0_1 w
  · exact short_c0_4_0_2 w
  · exact short_c0_4_1_0 w
  · exact short_c0_4_1_1 w
  · exact short_c0_4_1_2 w
  · exact short_c0_5_0_0 w
  · exact short_c0_5_0_1 w
  · exact short_c0_5_0_2 w
  · exact short_c0_5_1_0 w
  · exact short_c0_5_1_1 w
  · exact short_c0_5_1_2 w
  · exact short_c0_6_0_0 w
  · exact short_c0_6_0_1 w
  · exact short_c0_6_0_2 w
  · exact short_c0_6_1_0 w
  · exact short_c0_6_1_1 w
  · exact short_c0_6_1_2 w
  · exact short_c0_7_0_0 w
  · exact short_c0_7_0_1 w
  · exact short_c0_7_0_2 w
  · exact short_c0_7_1_0 w
  · exact short_c0_7_1_1 w
  · exact short_c0_7_1_2 w

/-- The full parametric exit for every z≥2 and arbitrary suffix w.
    A single sweep absorbs all the remaining triples. -/
theorem short_c0_return (b tag s z : Nat) (hb : 2≤b) (hB : b≤7)
    (ht : tag≤1) (hs : s≤2) (hz : 2≤z) (w : Tape) :
    let v := shortC0Spec b tag s
    let total := v.triples+(z-2)
    run (v.clock+14*(total/2)) (C0 (Ones s (P b (terminalTail tag))) (Z z w)) =
      some (A0 (pre [true,true] (P (v.lead+3*(total/2)) (pre v.tailBits blank)))
        (cons true (Z (total%2) w))) := by
  dsimp only
  let v := shortC0Spec b tag s
  let total := v.triples+(z-2)
  have hZ : Z 2 (Z (z-2) w)=Z z w := by
    rw [show Z 2 (Z (z-2) w)=Z (2+(z-2)) w from rep_add [true,false,true] 2 (z-2) w]
    congr 1; omega
  have h := short_c0_fixed b tag s hb hB ht hs (Z (z-2) w)
  change run v.clock (C0 (Ones s (P b (terminalTail tag))) (Z 2 (Z (z-2) w))) =
    some (A0 (pre [true,true] (P v.lead (pre v.tailBits blank))) (cons true (Z v.triples (Z (z-2) w)))) at h
  rw [hZ] at h
  exact chain h (absorb_triples v.lead v.triples (z-2) (pre v.tailBits blank) w)

/-- The finite exit can lose at most four units of displayed mass;
    every additional triple is accounted for exactly. -/
theorem short_c0_mass (b tag s z : Nat) (hb : 2≤b) (hB : b≤7)
    (ht : tag≤1) (hs : s≤2) (hz : 2≤z) :
    let v := shortC0Spec b tag s
    let total := v.triples+(z-2)
    2*b+3*tag+s+3*z ≤ 2*(v.lead+3*(total/2))+v.tailBits.length+3*(total%2)+4 ∧
    3*((z-2)/2) ≤ v.lead+3*(total/2) := by
  dsimp only
  have hb' : b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  have ht' : tag=0 ∨ tag=1 := by omega
  have hs' : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht' with rfl|rfl <;> rcases hs' with rfl|rfl|rfl <;>
    simp only [shortC0Spec,List.length_cons,List.length_nil] <;> omega

#print axioms short_c0_fixed
#print axioms short_c0_return
#print axioms short_c0_mass
end H215
