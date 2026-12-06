import H215Wide
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- A fixed prefix of eight corridor pairs suffices to reach an A0
section with an even number of triples, independently of the remaining tape. -/
structure ShortCorrSpec where
  clock : Nat
  lead : Nat
  tailBits : List Bool
  triples : Nat
  used : Nat

def shortCorrSpec (b tag : Nat) : ShortCorrSpec :=
  match b,tag with
  | 1,0 => ⟨82,3,[true,false,true,false,false,true],0,2⟩
  | 1,1 => ⟨148,3,[],2,2⟩
  | 2,0 => ⟨138,6,[false,false,true],0,0⟩
  | 2,1 => ⟨42,2,[],0,0⟩
  | 3,0 => ⟨76,1,[false,false,true],2,0⟩
  | 3,1 => ⟨74,1,[false,false,true],2,0⟩
  | 4,0 => ⟨212,1,[false,false,true],4,2⟩
  | 4,1 => ⟨970,1,[false,false,true],10,6⟩
  | 5,0 => ⟨326,1,[false,false,true],6,2⟩
  | 5,1 => ⟨126,0,[false,false,true,true,true,true,false,true,false,false,true],2,0⟩
  | 6,0 => ⟨120,3,[],2,0⟩
  | 6,1 => ⟨120,3,[true],2,0⟩
  | _,_ => ⟨0,0,[],0,0⟩

def shortCorrInput (b tag : Nat) (w : Tape) : Config :=
  B1 (P b (terminalTail tag)) (cons false (V 8 w))

def shortCorrOutput (b tag : Nat) (w : Tape) : Config :=
  let v := shortCorrSpec b tag
  A0 (pre [true,true] (P v.lead (pre v.tailBits blank)))
    (cons true (Z v.triples (V (8-v.used) w)))

private theorem short_corr_zero_blank : cons false blank = blank := by
  funext i; cases i <;> rfl

private theorem short_corr_1_0_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,false,true] blank, pre [true,true,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_1_0_1 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,false,true] blank, pre [true,true,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,true,false,true,true,false,true,false,false,true] blank, pre [true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_1_0_2 (w : Tape) :
  run 2 (⟨Q.E, pre [false,true,false,true,false,true,true,false,true,false,false,true] blank, pre [true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_1_0 (w : Tape) :
  run 82 (shortCorrInput 1 0 w) = some (shortCorrOutput 1 0 w) := by
  have h := (chain (chain (short_corr_1_0_0 w) (short_corr_1_0_1 w)) (short_corr_1_0_2 w))
  change run 82 (shortCorrInput 1 0 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 1 0 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_1_1_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.E, pre [false,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_1_1_1 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,false,true] blank, pre [false,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_1_1_2 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,false,true] blank, pre [false,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,false,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_1_1_3 (w : Tape) :
  run 28 (⟨Q.C, pre [true,false,false,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_1_1 (w : Tape) :
  run 148 (shortCorrInput 1 1 w) = some (shortCorrOutput 1 1 w) := by
  have h := (chain (chain (chain (short_corr_1_1_0 w) (short_corr_1_1_1 w)) (short_corr_1_1_2 w)) (short_corr_1_1_3 w))
  change run 148 (shortCorrInput 1 1 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 1 1 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_2_0_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [false,true] blank, pre [true,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_2_0_1 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true] blank, pre [true,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [true,true] blank, pre [false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_2_0_2 (w : Tape) :
  run 40 (⟨Q.B, pre [true,true] blank, pre [false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,true,false,false,true] blank, pre [true,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_2_0_3 (w : Tape) :
  run 18 (⟨Q.D, pre [true,true,false,true,false,true,false,false,true] blank, pre [true,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_2_0 (w : Tape) :
  run 138 (shortCorrInput 2 0 w) = some (shortCorrOutput 2 0 w) := by
  have h := (chain (chain (chain (short_corr_2_0_0 w) (short_corr_2_0_1 w)) (short_corr_2_0_2 w)) (short_corr_2_0_3 w))
  change run 138 (shortCorrInput 2 0 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 2 0 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_2_1_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,true,false] blank, pre [true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_2_1_1 (w : Tape) :
  run 2 (⟨Q.E, pre [false,true,false,true,false] blank, pre [true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false] blank, pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_2_1 (w : Tape) :
  run 42 (shortCorrInput 2 1 w) = some (shortCorrOutput 2 1 w) := by
  have h := (chain (short_corr_2_1_0 w) (short_corr_2_1_1 w))
  change run 42 (shortCorrInput 2 1 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false] blank, pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false] blank, pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 2 1 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_3_0_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [false,false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_3_0_1 (w : Tape) :
  run 36 (⟨Q.D, pre [false,false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_3_0 (w : Tape) :
  run 76 (shortCorrInput 3 0 w) = some (shortCorrOutput 3 0 w) := by
  have h := (chain (short_corr_3_0_0 w) (short_corr_3_0_1 w))
  change run 76 (shortCorrInput 3 0 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 3 0 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_3_1_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [false,false,true,true,true] blank, pre [true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_3_1_1 (w : Tape) :
  run 34 (⟨Q.D, pre [false,false,true,true,true] blank, pre [true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_3_1 (w : Tape) :
  run 74 (shortCorrInput 3 1 w) = some (shortCorrOutput 3 1 w) := by
  have h := (chain (short_corr_3_1_0 w) (short_corr_3_1_1 w))
  change run 74 (shortCorrInput 3 1 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 3 1 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_4_0_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_0_1 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,false] blank, pre [false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_0_2 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,true,false] blank, pre [false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_0_3 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,false,true,true] blank, pre [false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_0_4 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,false,true,true] blank, pre [false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [] blank, pre [false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_0_5 (w : Tape) :
  run 12 (⟨Q.D, pre [] blank, pre [false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_0 (w : Tape) :
  run 212 (shortCorrInput 4 0 w) = some (shortCorrOutput 4 0 w) := by
  have h := (chain (chain (chain (chain (chain (short_corr_4_0_0 w) (short_corr_4_0_1 w)) (short_corr_4_0_2 w)) (short_corr_4_0_3 w)) (short_corr_4_0_4 w)) (short_corr_4_0_5 w))
  change run 212 (shortCorrInput 4 0 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 4 0 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_4_1_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_1 (w : Tape) :
  run 40 (⟨Q.C, pre [true,true,true] blank, pre [true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_2 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,true,false,true] blank, pre [false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_3 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,false,true,true] blank, pre [false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_4 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,false,true,true] blank, pre [false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [true,true,true] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_5 (w : Tape) :
  run 40 (⟨Q.B, pre [true,true,true] blank, pre [false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_6 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_7 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_8 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_9 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_10 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [false,true,true,true,true] blank, pre [false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_11 (w : Tape) :
  run 40 (⟨Q.D, pre [false,true,true,true,true] blank, pre [false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [false,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_12 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_13 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_14 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,false,true,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_15 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,false,true,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,false,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_16 (w : Tape) :
  run 40 (⟨Q.D, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,false,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,false,true,true,true] blank, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_17 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,false,true,true,true] blank, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_18 (w : Tape) :
  run 40 (⟨Q.B, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.E, pre [false,true,false,true,false,true,false,false,true,true,true,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_19 (w : Tape) :
  run 40 (⟨Q.E, pre [false,true,false,true,false,true,false,false,true,true,true,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [false,false,true,true,true,true] blank, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_20 (w : Tape) :
  run 40 (⟨Q.B, pre [false,false,true,true,true,true] blank, pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,false,true,false,true,false,false,true,true,true,true,true] blank, pre [false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_21 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,false,true,false,true,false,false,true,true,true,true,true] blank, pre [false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,false,true,true,true,true,true,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_22 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,false,true,true,true,true,true,true] blank, pre [true,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [true,true,true,true,true,true,true,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_23 (w : Tape) :
  run 40 (⟨Q.B, pre [true,true,true,true,true,true,true,true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1_24 (w : Tape) :
  run 10 (⟨Q.C, pre [true] blank, pre [true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_4_1 (w : Tape) :
  run 970 (shortCorrInput 4 1 w) = some (shortCorrOutput 4 1 w) := by
  have h := (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (short_corr_4_1_0 w) (short_corr_4_1_1 w)) (short_corr_4_1_2 w)) (short_corr_4_1_3 w)) (short_corr_4_1_4 w)) (short_corr_4_1_5 w)) (short_corr_4_1_6 w)) (short_corr_4_1_7 w)) (short_corr_4_1_8 w)) (short_corr_4_1_9 w)) (short_corr_4_1_10 w)) (short_corr_4_1_11 w)) (short_corr_4_1_12 w)) (short_corr_4_1_13 w)) (short_corr_4_1_14 w)) (short_corr_4_1_15 w)) (short_corr_4_1_16 w)) (short_corr_4_1_17 w)) (short_corr_4_1_18 w)) (short_corr_4_1_19 w)) (short_corr_4_1_20 w)) (short_corr_4_1_21 w)) (short_corr_4_1_22 w)) (short_corr_4_1_23 w)) (short_corr_4_1_24 w))
  change run 970 (shortCorrInput 4 1 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false] w⟩ : Config) = shortCorrOutput 4 1 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_5_0_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,false,true,false,false,true] blank, pre [false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_0_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,false,true,false,false,true] blank, pre [false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [false,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_0_2 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,false,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_0_3 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,false,true] blank, pre [true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,false,true,false,false,true] blank, pre [false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_0_4 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,false,true,false,false,true] blank, pre [false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_0_5 (w : Tape) :
  run 40 (⟨Q.D, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,false,true,false,true,false,true,false,false,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_0_6 (w : Tape) :
  run 40 (⟨Q.C, pre [true,false,true,false,true,false,true,false,false,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [true,false,false,true,true,true,true,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_0_7 (w : Tape) :
  run 40 (⟨Q.B, pre [true,false,false,true,true,true,true,true] blank, pre [true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.E, pre [false,false,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_0_8 (w : Tape) :
  run 6 (⟨Q.E, pre [false,false,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_0 (w : Tape) :
  run 326 (shortCorrInput 5 0 w) = some (shortCorrOutput 5 0 w) := by
  have h := (chain (chain (chain (chain (chain (chain (chain (chain (short_corr_5_0_0 w) (short_corr_5_0_1 w)) (short_corr_5_0_2 w)) (short_corr_5_0_3 w)) (short_corr_5_0_4 w)) (short_corr_5_0_5 w)) (short_corr_5_0_6 w)) (short_corr_5_0_7 w)) (short_corr_5_0_8 w))
  change run 326 (shortCorrInput 5 0 w) = some (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 5 0 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_5_1_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.D, pre [true,false,true,false,true,false,false,true,true] blank, pre [false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_1_1 (w : Tape) :
  run 40 (⟨Q.D, pre [true,false,true,false,true,false,false,true,true] blank, pre [false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [false,true,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_1_2 (w : Tape) :
  run 40 (⟨Q.C, pre [false,true,true,true,true] blank, pre [false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.C, pre [true,true,true,true,false,true,false,false,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_1_3 (w : Tape) :
  run 6 (⟨Q.C, pre [true,true,true,true,false,true,false,false,true] blank, pre [true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_5_1 (w : Tape) :
  run 126 (shortCorrInput 5 1 w) = some (shortCorrOutput 5 1 w) := by
  have h := (chain (chain (chain (short_corr_5_1_0 w) (short_corr_5_1_1 w)) (short_corr_5_1_2 w)) (short_corr_5_1_3 w))
  change run 126 (shortCorrInput 5 1 w) = some (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,false,true,true,true,true,false,true,false,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 5 1 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_6_0_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_6_0_1 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,false,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_6_0_2 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,false,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_6_0 (w : Tape) :
  run 120 (shortCorrInput 6 0 w) = some (shortCorrOutput 6 0 w) := by
  have h := (chain (chain (short_corr_6_0_0 w) (short_corr_6_0_1 w)) (short_corr_6_0_2 w))
  change run 120 (shortCorrInput 6 0 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 6 0 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

private theorem short_corr_6_1_0 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,false,true] blank, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_6_1_1 (w : Tape) :
  run 40 (⟨Q.F, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true] blank, pre [false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.B, pre [false,true,false,false,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_6_1_2 (w : Tape) :
  run 40 (⟨Q.B, pre [false,true,false,false,true,true,true] blank, pre [true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) =
    some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) := rfl

private theorem short_corr_6_1 (w : Tape) :
  run 120 (shortCorrInput 6 1 w) = some (shortCorrOutput 6 1 w) := by
  have h := (chain (chain (short_corr_6_1_0 w) (short_corr_6_1_1 w)) (short_corr_6_1_2 w))
  change run 120 (shortCorrInput 6 1 w) = some (⟨Q.A, pre [true,true,false,true,false,true,false,true,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) at h
  have he : (⟨Q.A, pre [true,true,false,true,false,true,false,true,true] blank, pre [false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] w⟩ : Config) = shortCorrOutput 6 1 w := by
    simp only [shortCorrOutput,shortCorrSpec,A0,P,Z,V,rep,pre,List.foldr_cons,List.foldr_nil,short_corr_zero_blank]
  rw [he] at h
  exact h

attribute [local irreducible] run

theorem short_corr_fixed (b tag : Nat) (hb : 1≤b) (hB : b≤6) (ht : tag≤1) (w : Tape) :
    run (shortCorrSpec b tag).clock (shortCorrInput b tag w)=some (shortCorrOutput b tag w) := by
  have hb' : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  have ht' : tag=0 ∨ tag=1 := by omega
  rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht' with rfl|rfl
  · exact short_corr_1_0 w
  · exact short_corr_1_1 w
  · exact short_corr_2_0 w
  · exact short_corr_2_1 w
  · exact short_corr_3_0 w
  · exact short_corr_3_1 w
  · exact short_corr_4_0 w
  · exact short_corr_4_1 w
  · exact short_corr_5_0 w
  · exact short_corr_5_1 w
  · exact short_corr_6_0 w
  · exact short_corr_6_1 w

theorem short_corr_params (b tag : Nat) (hb : 1≤b) (hB : b≤6) (ht : tag≤1) :
    let v := shortCorrSpec b tag
    v.used≤6 ∧ v.triples%2=0 ∧ 0<v.clock ∧
    2*b+3*tag+2*v.used ≤ 2*v.lead+3*v.triples+v.tailBits.length+3 := by
  dsimp only
  have hb' : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  have ht' : tag=0 ∨ tag=1 := by omega
  rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht' with rfl|rfl <;> decide

/-- Transfer an unbounded right corridor in one counted scan after
the fixed prefix. The final right suffix remains arbitrary. -/
theorem short_corr_transfer (b tag m : Nat) (hb : 1≤b) (hB : b≤6) (ht : tag≤1)
    (hm : 8≤m) (w : Tape) :
    let v := shortCorrSpec b tag
    let k := v.lead+3*(v.triples/2)+(m-v.used)
    run (v.clock+14*(v.triples/2)+(4*(m-v.used)+10))
      (B1 (P b (terminalTail tag)) (cons false (V m (cons false w)))) =
    some (B1 (P k (pre v.tailBits blank)) (K w)) := by
  dsimp only
  let v := shortCorrSpec b tag
  obtain ⟨hu,he,hpos,hmass⟩ := short_corr_params b tag hb hB ht
  have hu' : v.used≤6 := hu
  have h₁ := short_corr_fixed b tag hb hB ht (V (m-8) (cons false w))
  change run v.clock (B1 (P b (terminalTail tag)) (cons false (V 8 (V (m-8) (cons false w))))) = some (A0 (pre [true,true] (P v.lead (pre v.tailBits blank))) (cons true (Z v.triples (V (8-v.used) (V (m-8) (cons false w)))))) at h₁
  rw [show V 8 (V (m-8) (cons false w))=V m (cons false w) from
    (rep_add [true,false] 8 (m-8) _).trans (congrArg (fun n => V n (cons false w)) (by omega)),
    show V (8-v.used) (V (m-8) (cons false w))=V (m-v.used) (cons false w) from
      (rep_add [true,false] (8-v.used) (m-8) _).trans (congrArg (fun n => V n (cons false w)) (by omega))] at h₁
  have h₂ := absorb_triples v.lead v.triples 0 (pre v.tailBits blank) (V (m-v.used) (cons false w))
  have he' : v.triples%2=0 := he
  simp only [Nat.add_zero,rep,he'] at h₂
  have h₃ := corridor_long (m-v.used) (P (v.lead+3*(v.triples/2)) (pre v.tailBits blank)) w
  rw [show P (m-v.used) (P (v.lead+3*(v.triples/2)) (pre v.tailBits blank))=
    P (v.lead+3*(v.triples/2)+(m-v.used)) (pre v.tailBits blank) from
    (rep_add [false,true] (m-v.used) (v.lead+3*(v.triples/2)) _).trans
      (congrArg (fun n => P n (pre v.tailBits blank)) (by omega))] at h₃
  exact chain (chain h₁ h₂) h₃

#print axioms short_corr_fixed
#print axioms short_corr_transfer
end H215
