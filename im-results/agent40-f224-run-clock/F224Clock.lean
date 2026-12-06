import Raw131F224Word
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent40F224Clock
open BB6.Agent46Raw131F224

/-- The scan and the returning sweep, except C→E and the final sentinel. -/
inductive WordClock : Bool → List Bool → List Bool → Nat → Prop
  | oneE {R S n} : WordClock false R S n →
      WordClock true (true::R) (false::S) (n+2)
  | oneG {R S n} : WordClock true R S n →
      WordClock false (true::R) (true::S) (n+2)
  | block {g R S n} : WordClock g R S n →
      WordClock false (false::true::false::R) (true::true::true::S)
        (n + if g then 10 else 8)
  | turn1 (R) : WordClock false (false::true::true::R) (true::true::true::false::R) 8
  | turn2 (R) : WordClock true (false::false::true::R) (false::true::false::true::R) 6
  | turn3 (R) : WordClock true (false::false::false::false::R) (false::true::true::true::false::R) 8
  | empty : WordClock true [] [false,true,true,true,false] 8
  | short1 : WordClock true [false] [false,true,true,true,false] 8
  | short2 : WordClock true [false,false] [false,true,true,true,false] 8
  | short3 : WordClock true [false,false,false] [false,true,true,true,false] 8
  | blockShort : WordClock false [false,true] [true,true,true,false,true,true,true,false] 18

theorem WordClock.erase {g R S n} (h : WordClock g R S n) : WordStep g R S := by
  induction h <;> constructor <;> assumption

/-- Factor the backward sweep at the old stack, retaining both clocks. -/
theorem scan_word_clock {L R a U W} (hs : Scan L R a U W) :
    ∀ b V, Sweep false U (true::W) b V →
      ∃ g S c d, WordClock g R S d ∧ Sweep g L S c V ∧ a+b=d+c := by
  induction hs with
  | one _ ih =>
    intro b V hb
    obtain ⟨g,S,c,d,ht,hc,he⟩ := ih b V hb
    cases g with
    | false =>
      cases hc with
      | eone h => exact ⟨true,_,_,_,.oneE ht,h,by omega⟩
    | true =>
      cases hc with
      | gone h => exact ⟨false,_,_,_,.oneG ht,h,by omega⟩
  | block _ ih =>
    intro b V hb
    obtain ⟨g,S,c,d,ht,hc,he⟩ := ih b V hb
    cases g with
    | false =>
      cases hc with
      | eblock h => exact ⟨false,_,_,_,.block ht,h,by simp; omega⟩
    | true =>
      cases hc with
      | gblock h => exact ⟨false,_,_,_,.block ht,h,by simp; omega⟩
  | blockShort _ ih =>
    intro b V hb
    obtain ⟨g,S,c,d,ht,hc,he⟩ := ih b V hb
    cases ht
    cases hc with
    | gblock h => exact ⟨false,_,_,_,.blockShort,h,by omega⟩
  | turn1 L R =>
    intro b V hb
    exact ⟨false,_,b,8,.turn1 R,hb,rfl⟩
  | turn2 L R =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,6,.turn2 R,h,by omega⟩
  | turn3 L R =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,8,.turn3 R,h,by omega⟩
  | empty L =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,8,.empty,h,by omega⟩
  | short1 L =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,8,.short1,h,by omega⟩
  | short2 L =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,8,.short2,h,by omega⟩
  | short3 L =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,8,.short3,h,by omega⟩

def modeNat (g : Bool) : Nat := if g then 1 else 0

theorem macro_word_clock {R V n} (h : Macro R V n) :
    ∃ g d, WordClock g R V d ∧ n = d+3+2*modeNat g := by
  obtain ⟨a,b,U,W,hs,hb,hn⟩ := h
  obtain ⟨g,S,c,d,ht,hc,he⟩ := scan_word_clock hs b V hb
  cases g with
  | false => cases hc; exact ⟨false,d,ht,by simp [modeNat]; omega⟩
  | true => cases hc; exact ⟨true,d,ht,by simp [modeNat]; omega⟩

/-- Direct converse, at a general untouched left stack. -/
theorem clock_word_factor {g R S d} (h : WordClock g R S d) :
    ∀ L c V, Sweep g L S c V →
      ∃ a b U W, Scan L R a U W ∧ Sweep false U (true::W) b V ∧ a+b=d+c := by
  induction h with
  | oneE h ih =>
    intro L c V hc
    obtain ⟨a,b,U,W,hs,hb,he⟩ := ih (true::L) (1+c) V (.eone hc)
    exact ⟨1+a,b,U,W,.one hs,hb,by omega⟩
  | @oneG R S n h ih =>
    intro L c V hc
    have hz : ∃ T, S = false::T := by cases h <;> exact ⟨_,rfl⟩
    obtain ⟨T,rfl⟩ := hz
    obtain ⟨a,b,U,W,hs,hb,he⟩ := ih (true::L) (1+c) V (.gone hc)
    exact ⟨1+a,b,U,W,.one hs,hb,by omega⟩
  | @block g R S d h ih =>
    intro L c V hc
    cases g with
    | false =>
      obtain ⟨a,b,U,W,hs,hb,he⟩ := ih (false::true::true::L) (3+c) V (.eblock hc)
      exact ⟨5+a,b,U,W,.block hs,hb,by simp; omega⟩
    | true =>
      have hz : ∃ T, S = false::T := by cases h <;> exact ⟨_,rfl⟩
      obtain ⟨T,rfl⟩ := hz
      obtain ⟨a,b,U,W,hs,hb,he⟩ := ih (false::true::true::L) (5+c) V (.gblock hc)
      exact ⟨5+a,b,U,W,.block hs,hb,by simp; omega⟩
  | turn1 R =>
    intro L c V hc
    exact ⟨8,c,L,_,.turn1 L R,hc,rfl⟩
  | turn2 R =>
    intro L c V hc
    exact ⟨5,1+c,true::L,_,.turn2 L R,.eone hc,by omega⟩
  | turn3 R =>
    intro L c V hc
    exact ⟨7,1+c,true::L,_,.turn3 L R,.eone hc,by omega⟩
  | empty =>
    intro L c V hc
    exact ⟨7,1+c,true::L,_,.empty L,.eone hc,by omega⟩
  | short1 =>
    intro L c V hc
    exact ⟨7,1+c,true::L,_,.short1 L,.eone hc,by omega⟩
  | short2 =>
    intro L c V hc
    exact ⟨7,1+c,true::L,_,.short2 L,.eone hc,by omega⟩
  | short3 =>
    intro L c V hc
    exact ⟨7,1+c,true::L,_,.short3 L,.eone hc,by omega⟩
  | blockShort =>
    intro L c V hc
    have hb : Sweep true (false::true::true::L) [false,true,true,true,false] (5+c) V := .gblock hc
    exact ⟨12,1+(5+c),true::false::true::true::L,[true,true,false],
      .blockShort (.empty _),.eone hb,by omega⟩

theorem WordClock.zero {R S d} (h : WordClock true R S d) : ∃ T, S = false::T := by
  cases h <;> exact ⟨_,rfl⟩

theorem WordClock.macro {g R S d} (h : WordClock g R S d) :
    Macro R S (d+3+2*modeNat g) := by
  cases g with
  | false =>
    obtain ⟨a,b,U,W,hs,hb,he⟩ := clock_word_factor h [false] 2 S (.ebase S)
    exact ⟨a,b,U,W,hs,hb,by simp [modeNat]; omega⟩
  | true =>
    obtain ⟨T,rfl⟩ := h.zero
    obtain ⟨a,b,U,W,hs,hb,he⟩ := clock_word_factor h [false] 4 (false::T) (.gbase T)
    exact ⟨a,b,U,W,hs,hb,by simp [modeNat]; omega⟩

/-- Right-to-left alternating output from a consecutive run of input ones. -/
def toggleN : Nat → Bool → Bool
  | 0,g => g
  | n+1,g => !toggleN n g

def alt : Nat → Bool → List Bool
  | 0,_ => []
  | n+1,g => toggleN n g :: alt n g

theorem mode_toggle_false (a : Nat) : modeNat (toggleN a false) = a%2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    cases h : toggleN a false <;> simp [toggleN,h,modeNat] at ih ⊢ <;> omega

theorem prepend_ones_clock {g R S d} (h : WordClock g R S d) (a : Nat) :
    WordClock (toggleN a g) (List.replicate a true ++ R) (alt a g ++ S) (d+2*a) := by
  induction a with
  | zero => simpa [toggleN,alt] using h
  | succ a ih =>
    cases he : toggleN a g with
    | false =>
      rw [he] at ih
      simpa [toggleN,alt,he,List.replicate_succ,Nat.mul_succ,Nat.add_assoc] using WordClock.oneE ih
    | true =>
      rw [he] at ih
      simpa [toggleN,alt,he,List.replicate_succ,Nat.mul_succ,Nat.add_assoc] using WordClock.oneG ih

def pairWord : List Nat → List Bool
  | [] => []
  | a::as => List.replicate a true ++ [false,true,false] ++ pairWord as

def pairOut : List Nat → List Bool
  | [] => []
  | a::as => alt a false ++ [true,true,true] ++ pairOut as

def pairWeight : List Nat → Nat
  | [] => 0
  | a::as => 2*a + 8 + 2*(a%2) + pairWeight as

theorem prepend_pairs_clock {g R S d} (h : WordClock g R S d) (as : List Nat) :
    ∃ k c, WordClock k (pairWord as ++ R) (pairOut as ++ S) c ∧
      c+2*modeNat k = d+2*modeNat g+pairWeight as := by
  induction as with
  | nil => exact ⟨g,d,by simpa [pairWord,pairOut] using h,by simp [pairWeight]⟩
  | cons a as ih =>
    obtain ⟨k,c,hc,he⟩ := ih
    have hb := prepend_ones_clock (WordClock.block hc) a
    refine ⟨toggleN a false,(c + if k then 10 else 8) + 2*a,?_,?_⟩
    · simpa [pairWord,pairOut,List.append_assoc] using hb
    · rw [mode_toggle_false]
      cases k <;> simp [modeNat,pairWeight] at he ⊢ <;> omega

/-- Exact primitive clock for an arbitrary scanned sequence of pairs (a,1),
    followed by any successful terminal word. All reverse-mode corrections
    telescope to the terminal mode and the parity of scanned run counts. -/
theorem macro_count_pairs {g R S d} (h : WordClock g R S d) (as : List Nat) :
    Macro (pairWord as ++ R) (pairOut as ++ S) (d+3+2*modeNat g+pairWeight as) := by
  obtain ⟨k,c,hc,he⟩ := prepend_pairs_clock h as
  have hm := hc.macro
  have eq : c+3+2*modeNat k = d+3+2*modeNat g+pairWeight as := by omega
  rw [←eq]
  exact hm

/-- The clocked word relation is functional, including its exact cost. -/
theorem WordClock.unique {g R S d} (h : WordClock g R S d) :
    ∀ {k V e}, WordClock k R V e → g = k ∧ S = V ∧ d = e := by
  induction h <;> intro k V e hw <;> cases hw <;> try exact ⟨rfl,rfl,rfl⟩
  all_goals grind

theorem macro_clock_unique {R V W n m} (h : Macro R V n) (h' : Macro R W m) :
    V = W ∧ n = m := by
  obtain ⟨g,d,hg,hn⟩ := macro_word_clock h
  obtain ⟨k,e,hk,hm⟩ := macro_word_clock h'
  obtain ⟨rfl,rfl,rfl⟩ := hg.unique hk
  exact ⟨rfl,hn.trans hm.symm⟩

def tileCount (b : Bool) : Nat := 3+modeNat b

def runWord : List Nat → List Bool
  | [] => []
  | a::as => List.replicate a true ++ false :: runWord as

def tileRuns : List Bool → List Nat
  | [] => []
  | b::bs => tileCount b :: 1 :: tileRuns bs

theorem normal_weight (bs : List Bool) : pairWeight (bs.map tileCount) = 16*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [tileCount,modeNat,pairWeight,ih] <;> omega

/-- Each ordinary tile contributes exactly sixteen primitive moves, regardless
    of its type and of the modes in the terminal word. -/
theorem macro_count_tiles {g R S d} (h : WordClock g R S d) (bs : List Bool) :
    Macro (pairWord (bs.map tileCount) ++ R) (pairOut (bs.map tileCount) ++ S)
      (d+3+2*modeNat g+16*bs.length) := by
  simpa only [normal_weight] using macro_count_pairs h (bs.map tileCount)

theorem normal_span_body (bs : List Bool) (R : List Bool) :
    List.replicate 3 true ++ (pairOut (bs.map tileCount) ++ R) =
      runWord (tileRuns bs) ++ (List.replicate 3 true ++ R) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [tileCount,modeNat,pairOut,alt,toggleN,tileRuns,runWord] at * <;>
      exact ih

/-- The first output run absorbs the pending ones; every interior ordinary
    tile is reusable literally, and the final pending run is three. -/
theorem normal_span (p : Nat) (b : Bool) (bs : List Bool) (R : List Bool) :
    List.replicate p true ++ (pairOut ((b::bs).map tileCount) ++ R) =
      runWord ((p+modeNat b)::1::tileRuns bs) ++ (List.replicate 3 true ++ R) := by
  have ih := normal_span_body bs R
  cases b <;> simp [tileCount,modeNat,pairOut,alt,toggleN,tileRuns,runWord,List.replicate_succ,List.append_assoc] at * <;>
    rw [←ih] <;> try rfl <;> try simp [List.replicate_succ,List.append_assoc]
  induction p with
  | zero => rfl
  | succ p hp => simpa [List.replicate_succ] using congrArg (List.cons true) hp

#print axioms macro_word_clock
#print axioms WordClock.macro
#print axioms macro_count_pairs
#print axioms macro_clock_unique
#print axioms macro_count_tiles
#print axioms normal_span
end BB6.Agent40F224Clock
