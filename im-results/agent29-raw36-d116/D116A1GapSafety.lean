import D116A1GapStack
import D116A1GapPDS
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent7D116A1GapSafety
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent7D116A1GapStack
open BB6.Agent7D116A1GapPDS hiding pop
abbrev table := BB6.Agent7D116A1GapStack.table
abbrev P := BB6.Agent7D116A1GapPDS.pop
def clip (n : Nat) : Fin 3 := ⟨min n 2,by omega⟩
def top : List Nat → Fin 3
  | [] => 2
  | n::_ => clip n
def decRight : List Nat → List Nat
  | [] => []
  | n::g => (n-1)::g
def ctrl (g : List Nat) := norm (top g) (top g.tail) (top g.tail.tail)
def stk : List Bool → List Nat
  | [] => [2]
  | b::L => (if b then 1 else 0)::stk L
def Inv (L : List Bool) (g : List Nat) := Safe (ctrl g) (stk L)

private theorem clipInc (n : Nat) : inc (clip n) = clip (n+1) := by
  apply Fin.ext
  simp [inc,clip]
  omega

private theorem decClip (n : Nat) : Dec (clip (n+1)) (clip n) := by
  cases n with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n =>
    right
    constructor
    · apply Fin.ext; simp [clip]
    · cases n with
      | zero => exact Or.inl rfl
      | succ n => right; apply Fin.ext; simp [clip]

private theorem decTop (g : List Nat) (h : top g ≠ 0) :
    Dec (top g) (top (decRight g)) := by
  cases g with
  | nil => exact Or.inr ⟨rfl,Or.inr rfl⟩
  | cons n g =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ n => exact decClip n

private theorem tailDec (g : List Nat) : (decRight g).tail = g.tail := by
  cases g <;> rfl

private theorem stkGood (L : List Bool) : ∀ x ∈ stk L, x=0 ∨ x=1 ∨ x=2 := by
  induction L with
  | nil => simp [stk]
  | cons a L ih => cases a <;> simp [stk] <;> exact ih

private theorem drain (n a : Nat) (d b : Fin 3) (L : List Bool) :
    Safe (P (clip a) d b) (stk (O n++L)) →
    Safe (P (clip (a+n)) d b) (stk L) := by
  induction n generalizing a with
  | zero => exact id
  | succ n ih =>
    intro h
    have h' : Safe (P (inc (clip a)) d b) (stk (O n++L)) :=
      preserve (popOne (clip a) d b) h
    rw [clipInc] at h'
    have hh := ih (a+1) h'
    rw [show a+1+n=a+(n+1) by omega] at hh
    exact hh

private theorem popInv (a : Nat) (L : List Bool) (g : List Nat)
    (hg : top g ≠ 0) :
    Inv (false::(O a++false::L)) g → Inv L (a::decRight g) := by
  intro h
  have hd := decTop g hg
  have h1 : Safe (P 0 (top (decRight g)) (top g.tail)) (stk (O a++false::L)) :=
    preserve (popStart (top g) (top g.tail) (top g.tail.tail) (top (decRight g)) hd) h
  have h2 := drain a 0 (top (decRight g)) (top g.tail) (false::L) h1
  rw [Nat.zero_add] at h2
  have h3 : Safe (norm (clip a) (top (decRight g)) (top g.tail)) (stk L) :=
    preserve (popZero (clip a) (top (decRight g)) (top g.tail)) h2
  unfold Inv ctrl
  change Safe (norm (clip a) (top (decRight g)) (top (decRight g).tail)) (stk L)
  rw [tailDec]
  exact h3

private theorem popLastInv (a : Nat) (g : List Nat) (hg : top g ≠ 0) :
    Inv (false::O a) g → Inv [] (a::decRight g) := by
  intro h
  have hd := decTop g hg
  have h1 : Safe (P 0 (top (decRight g)) (top g.tail)) (stk (O a)) :=
    preserve (popStart (top g) (top g.tail) (top g.tail.tail) (top (decRight g)) hd) h
  have hh : stk (O a) = stk (O a++[]) := by rw [List.append_nil]
  rw [hh] at h1
  have h2 := drain a 0 (top (decRight g)) (top g.tail) [] h1
  rw [Nat.zero_add] at h2
  have h3 : Safe (norm (clip a) (top (decRight g)) (top g.tail)) [2] :=
    preserve (popEnd (clip a) (top (decRight g)) (top g.tail)) h2
  unfold Inv ctrl
  change Safe (norm (clip a) (top (decRight g)) (top (decRight g).tail)) [2]
  rw [tailDec]
  exact h3

private theorem popEmptyInv (g : List Nat) (hg : top g ≠ 0) :
    Inv [] g → Inv [] (0::decRight g) := by
  intro h
  have h3 : Safe (norm 0 (top (decRight g)) (top g.tail)) [2] :=
    preserve (popStartEnd (top g) (top g.tail) (top g.tail.tail) (top (decRight g)) (decTop g hg)) h
  unfold Inv ctrl
  change Safe (norm 0 (top (decRight g)) (top (decRight g).tail)) [2]
  rw [tailDec]
  exact h3

private theorem shiftInv (L : List Bool) (g : List Nat) (hg : top g ≠ 0) :
    Inv (true::true::L) g → Inv (false::true::true::L) (decRight g) := by
  intro h
  have h1 : Safe (one (top g) (top g.tail) (top g.tail.tail)) (stk (true::L)) :=
    preserve (startOne (top g) (top g.tail) (top g.tail.tail)) h
  have h2 : Safe (norm (top (decRight g)) (top g.tail) (top g.tail.tail)) (stk (false::true::true::L)) :=
    preserve (oneShift (top g) (top g.tail) (top g.tail.tail) (top (decRight g)) (decTop g hg)) h1
  unfold Inv ctrl
  rw [tailDec]
  exact h2

private theorem skipInv (L : List Bool) (g : List Nat) :
    Inv (true::true::L) (0::g) → Inv (true::true::false::false::false::L) g := by
  intro h
  have h1 : Safe (one 0 (top g) (top g.tail)) (stk (true::L)) :=
    preserve (startOne 0 (top g) (top g.tail)) h
  exact preserve (oneSkip (top g) (top g.tail) (top g.tail.tail)) h1

private theorem oneInv (L : List Bool) (g : List Nat) :
    Inv (true::false::false::L) g → Inv (false::true::false::L) g := by
  intro h
  have h1 : Safe (one (top g) (top g.tail) (top g.tail.tail)) (stk (false::false::L)) :=
    preserve (startOne (top g) (top g.tail) (top g.tail.tail)) h
  have h2 : Safe (zero (top g) (top g.tail) (top g.tail.tail)) (stk (false::L)) :=
    preserve (oneZero (top g) (top g.tail) (top g.tail.tail)) h1
  exact preserve (zeroZero (top g) (top g.tail) (top g.tail.tail)) h2

private theorem oneLastInv (g : List Nat) : Inv [true] g → Inv [false,true,false] g := by
  intro h
  have h1 : Safe (one (top g) (top g.tail) (top g.tail.tail)) [2] :=
    preserve (startOne (top g) (top g.tail) (top g.tail.tail)) h
  exact preserve (oneEnd (top g) (top g.tail) (top g.tail.tail)) h1

private theorem oneLastZeroInv (g : List Nat) : Inv [true,false] g → Inv [false,true,false] g := by
  intro h
  have h1 : Safe (one (top g) (top g.tail) (top g.tail.tail)) [0,2] :=
    preserve (startOne (top g) (top g.tail) (top g.tail.tail)) h
  have h2 : Safe (zero (top g) (top g.tail) (top g.tail.tail)) [2] :=
    preserve (oneZero (top g) (top g.tail) (top g.tail.tail)) h1
  exact preserve (zeroEnd (top g) (top g.tail) (top g.tail.tail)) h2

private theorem pushMany (k : Nat) (L : List Bool) :
    Safe 108 (stk (Z (3*k+7)++true::L)) →
    Safe 108 (stk (Z (3*(k+1)+7)++true::L)) := by
  intro h
  have hh : Safe 108 (0::stk (Z (3*k+6)++true::L)) := h
  have h2 := preserve pushLoop hh
  change Safe 108 (stk (Z (3*k+10)++true::L))
  exact h2

private theorem pushGrow (k : Nat) (L : List Bool) :
    Safe 108 (stk (Z 7++true::L)) → Safe 108 (stk (Z (3*k+7)++true::L)) := by
  induction k with
  | zero => exact id
  | succ k ih => intro h; exact pushMany k L (ih h)

private theorem pushInv (j : Nat) (L : List Bool) (g : List Nat) (hg : top g ≠ 0) :
    Inv (false::L) (List.replicate (j+1) 0++g) →
    Inv (packet j L) (decRight g) := by
  intro h
  have hd := decTop g hg
  cases j with
  | zero =>
    have h' : Safe (norm 0 (top g) (top g.tail)) (0::stk L) := h
    have h2 := preserve (push1 (top g) (top g.tail) (top (decRight g)) (top g.tail.tail) hd) h'
    unfold Inv ctrl
    rw [tailDec]
    exact h2
  | succ j =>
    cases j with
    | zero =>
      have h' : Safe (norm 0 0 (top g)) (0::stk L) := h
      have h2 := preserve (push2 (top g) (top (decRight g)) (top g.tail) (top g.tail.tail) hd) h'
      unfold Inv ctrl
      rw [tailDec]
      exact h2
    | succ j =>
      have h' : Safe (norm 0 0 0) (0::stk L) := h
      have h2 : Safe 108 (stk (Z 7++true::L)) := preserve push3 h'
      have h3 := pushGrow j L h2
      have h4 : Safe 108 (0::stk (Z (3*j+6)++true::L)) := h3
      have h5 := preserve (pushFinish (top (decRight g)) (top (decRight g).tail) (top (decRight g).tail.tail)) h4
      change Safe (ctrl (decRight g)) (stk ([false,true,true,false]++(Z (3*j+6)++true::L))) at h5
      exact h5

private theorem pushEmptyInv (j : Nat) (g : List Nat) (hg : top g ≠ 0) :
    Inv [] (List.replicate (j+1) 0++g) → Inv (packet j []) (decRight g) := by
  intro h
  have hd := decTop g hg
  cases j with
  | zero =>
    have h' : Safe (norm 0 (top g) (top g.tail)) [2] := h
    have h2 := preserve (push1End (top g) (top g.tail) (top (decRight g)) (top g.tail.tail) hd) h'
    unfold Inv ctrl
    rw [tailDec]
    exact h2
  | succ j =>
    cases j with
    | zero =>
      have h' : Safe (norm 0 0 (top g)) [2] := h
      have h2 := preserve (push2End (top g) (top (decRight g)) (top g.tail) (top g.tail.tail) hd) h'
      unfold Inv ctrl
      rw [tailDec]
      exact h2
    | succ j =>
      have h' : Safe (norm 0 0 0) [2] := h
      have h2 : Safe 108 (stk (Z 7++[true])) := preserve push3End h'
      have h3 := pushGrow j [] h2
      have h4 : Safe 108 (0::stk (Z (3*j+6)++[true])) := h3
      have h5 := preserve (pushFinish (top (decRight g)) (top (decRight g).tail) (top (decRight g).tail.tail)) h4
      exact h5

private theorem oneSplit (L : List Bool) :
    (∃ a, L=O a) ∨ ∃ a T, L=O a++false::T := by
  induction L with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b L ih =>
    cases b with
    | false => exact Or.inr ⟨0,L,rfl⟩
    | true =>
      rcases ih with ⟨a,h⟩ | ⟨a,T,h⟩
      · exact Or.inl ⟨a+1,congrArg (true::·) h⟩
      · exact Or.inr ⟨a+1,T,congrArg (true::·) h⟩

private theorem zeroSplit (g : List Nat) :
    ∃ j T, top T ≠ 0 ∧ g=List.replicate j 0++T := by
  induction g with
  | nil => exact ⟨0,[],by decide,rfl⟩
  | cons n g ih =>
    cases n with
    | zero =>
      obtain ⟨j,T,hT,h⟩ := ih
      exact ⟨j+1,T,hT,congrArg (0::·) h⟩
    | succ n => exact ⟨0,(n+1)::g,by
        change clip (n+1) ≠ 0
        intro h
        have h' := congrArg Fin.val h
        simp [clip] at h',rfl⟩

def GoodReturn (L : List Bool) (g : List Nat) :=
  ∃ L' g', Inv L' g' ∧ Reach (root L g) (root L' g')

private theorem popReach (a : Nat) (L : List Bool) (g : List Nat) (hg : top g ≠ 0) :
    Reach (root (false::(O a++false::L)) g) (root L (a::decRight g)) := by
  cases g with
  | nil => exact popTerminal a L
  | cons n g =>
    cases n with
    | zero => exact False.elim (hg rfl)
    | succ n => exact BB6.Agent7D116A1GapStack.pop a n L g

private theorem popLastReach (a : Nat) (g : List Nat) (hg : top g ≠ 0) :
    Reach (root (false::O a) g) (root [] (a::decRight g)) := by
  cases g with
  | nil => exact popLastTerminal a
  | cons n g =>
    cases n with
    | zero => exact False.elim (hg rfl)
    | succ n => exact popLast a n g

private theorem pushReach (j : Nat) (L : List Bool) (g : List Nat) (hg : top g ≠ 0) :
    Reach (root (false::L) (List.replicate (j+1) 0++g))
      (root (packet j L) (decRight g)) := by
  cases g with
  | nil =>
    simp only [List.append_nil]
    exact pushTerminal j L
  | cons n g =>
    cases n with
    | zero => exact False.elim (hg rfl)
    | succ n => exact push j n L g

private theorem shiftReach (L : List Bool) (g : List Nat) (hg : top g ≠ 0) :
    Reach (root (true::true::L) g) (root (false::true::true::L) (decRight g)) := by
  cases g with
  | nil => exact shiftTerminal L
  | cons n g =>
    cases n with
    | zero => exact False.elim (hg rfl)
    | succ n => exact shift L n g

private theorem zeroReturn (L : List Bool) (g : List Nat) (h : Inv (false::L) g) :
    GoodReturn (false::L) g := by
  by_cases hg : top g = 0
  · obtain ⟨j,T,hT,he⟩ := zeroSplit g
    cases j with
    | zero =>
      rw [he] at hg
      exact False.elim (hT hg)
    | succ j =>
      subst g
      exact ⟨packet j L,decRight T,pushInv j L T hT h,pushReach j L T hT⟩
  · rcases oneSplit L with ⟨a,ha⟩ | ⟨a,T,ha⟩
    · subst L
      exact ⟨[],a::decRight g,popLastInv a g hg h,popLastReach a g hg⟩
    · subst L
      exact ⟨T,a::decRight g,popInv a T g hg h,popReach a T g hg⟩

private theorem emptyReturn (g : List Nat) (h : Inv [] g) : GoodReturn [] g := by
  by_cases hg : top g = 0
  · obtain ⟨j,T,hT,he⟩ := zeroSplit g
    cases j with
    | zero =>
      rw [he] at hg
      exact False.elim (hT hg)
    | succ j =>
      subst g
      exact ⟨packet j [],decRight T,pushEmptyInv j T hT h,
        padRoot _ _ (pushReach j [] T hT)⟩
  · exact ⟨[],0::decRight g,popEmptyInv g hg h,
      padRoot _ _ (popLastReach 0 g hg)⟩

theorem progress (L : List Bool) (g : List Nat) (h : Inv L g) : GoodReturn L g := by
  cases L with
  | nil => exact emptyReturn g h
  | cons b L =>
    cases b with
    | false => exact zeroReturn L g h
    | true =>
      cases L with
      | nil => exact ⟨[false,true,false],g,oneLastInv g h,singleLast g⟩
      | cons b L =>
        cases b with
        | true =>
          by_cases hg : top g=0
          · cases g with
            | nil => contradiction
            | cons n g =>
              have hn : n=0 := by
                change clip n=0 at hg
                have hh := congrArg Fin.val hg
                simp [clip] at hh
                exact hh
              subst n
              exact ⟨true::true::false::false::false::L,g,skipInv L g h,skip L g⟩
          · exact ⟨false::true::true::L,decRight g,shiftInv L g hg h,shiftReach L g hg⟩
        | false =>
          cases L with
          | nil => exact ⟨[false,true,false],g,oneLastZeroInv g h,singleLastZero g⟩
          | cons b L =>
            cases b with
            | false => exact ⟨false::true::false::L,g,oneInv L g h,single L g⟩
            | true =>
              exact False.elim (badPrefix (stk L) (stkGood L) (top g) (top g.tail) (top g.tail.tail) h)

theorem arbitrary (k : Nat) : ∃ t L g, k≤t ∧ Inv L g ∧
    run0 table t ⟨0,[],[]⟩ = some (root L g) := by
  induction k with
  | zero => exact ⟨32,[],[0,1],by omega,initial,entry⟩
  | succ k ih =>
    obtain ⟨t,L,g,ht,hi,hr⟩ := ih
    obtain ⟨L',g',hi',j,hj,hg⟩ := progress L g hi
    exact ⟨t+j,L',g',by omega,hi',join0 hr hg⟩

open BB6Coverage.Agent50Zipper in
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,L,g,ht,hi,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (root L g) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl


#print axioms progress
#print axioms arbitrary
#print axioms never
end BB6.Agent7D116A1GapSafety
