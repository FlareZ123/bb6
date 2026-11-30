import Raw46_1LeBase
import Raw46_1ReBase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent12Raw46.Ternary
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent50Zipper
open BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit BB6.Agent10ZipAudit BB6.Agent50TNFPilot

/-- Digits are ordered from least to most significant; 01, 10, 11
    are the three nonzero bit pairs. The represented words start with a 1. -/
inductive Digit where
  | zero | one | two
  deriving DecidableEq, Repr

def encode : List Digit → List Bool
  | [] => []
  | .zero :: ds => false :: true :: encode ds
  | .one :: ds => true :: false :: encode ds
  | .two :: ds => true :: true :: encode ds

def ones (n : Nat) : List Bool := List.replicate n true

def left (n : Nat) : List Bool := true :: (ones n ++ [false])

def scan (q : Fin 6) (n : Nat) (ds : List Digit) : Z := ⟨q, (n:Int), left n, encode ds⟩

def base (q : Fin 6) (ds : List Digit) : Z := scan q 0 ds

theorem ones_succ (n : Nat) : ones (n+1) = true :: ones n := List.replicate_succ

theorem ones_snoc (n : Nat) : ones (n+1) = ones n ++ [true] := List.replicate_succ'

theorem ones_cons (n : Nat) (r : List Bool) : ones n ++ true :: r = true :: (ones n ++ r) := by
  calc
    ones n ++ true :: r = ones (n+1) ++ r := by rw [ones_snoc]; simp
    _ = true :: (ones n ++ r) := by rw [ones_succ]; rfl

theorem encode_prefix (k : Nat) (ds : List Digit) :
    encode (List.replicate k .two ++ ds) = ones (2*k) ++ encode ds := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [List.cons_append,encode,ih]
    rw [show 2*(k+1)=2*k+1+1 by omega,ones_succ,ones_succ]
    rfl

/-- Appending an exterior blank bit changes no source configuration. -/
theorem getD_pad (r : List Bool) (i : Nat) : (r++[false]).getD i false = r.getD i false := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < r.length
  · rw [List.getElem?_append_left hi]
  · have hl : r.length ≤ i := by omega
    rw [List.getElem?_append_right hl,List.getElem?_eq_none hl]
    cases (i-r.length) with
    | zero => rfl
    | succ j => cases j <;> rfl

theorem embed_pad (q : Fin 6) (h : Int) (l r : List Bool) :
    embed ⟨q,h,l,r++[false]⟩ = embed ⟨q,h,l,r⟩ := by
  unfold embed
  congr 1
  funext x
  simp only [atCell]
  split
  · rfl
  · exact getD_pad r _

def pLE : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,true,3⟩)
  | _,_ => none

def pRE : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨true,false,5⟩)
  | _,_ => none

/-- Two moves consume digit 01 and turn the scanned low digit into 11. -/
theorem skipLE (n : Nat) (ds : List Digit) :
    zrun pLE 2 (scan 0 n (.zero::ds)) = some (scan 0 (n+2) ds) := by
  change some (⟨0,(n:Int)+1+1,left (n+2),encode ds⟩ : Z) = _
  congr 2 <;> omega

theorem skipRE (n : Nat) (ds : List Digit) :
    zrun pRE 2 (scan 1 n (.zero::ds)) = some (scan 1 (n+2) ds) := by
  change some (⟨1,(n:Int)+1+1,left (n+2),encode ds⟩ : Z) = _
  congr 2 <;> omega

/-- E moves left across an arbitrary run of ones. -/
theorem sweepLE (n : Nat) (h : Int) (r : List Bool) :
    zrun pLE n ⟨4,h,ones n ++ [false],r⟩ =
      some ⟨4,h-(n:Int),[false],ones n ++ r⟩ := by
  induction n generalizing h r with
  | zero => simp [zrun,ones]
  | succ n ih =>
    rw [ones_succ]
    change zrun pLE n ⟨4,h-1,ones n ++ [false],true::r⟩ = _
    rw [ih]
    simp only [ones_cons,Int.natCast_succ]
    congr 2 <;> omega

/-- F moves left across an arbitrary run of ones, stopping on the leftmost one. -/
theorem sweepRE (n : Nat) (h : Int) (r : List Bool) :
    zrun pRE n ⟨5,h,left n,r⟩ =
      some ⟨5,h-(n:Int),[true,false],ones n ++ r⟩ := by
  induction n generalizing h r with
  | zero => simp [zrun,ones,left]
  | succ n ih =>
    change zrun pRE n ⟨5,h-1,left n,true::r⟩ = _
    rw [ih]
    simp only [ones_cons,Int.natCast_succ]
    congr 2 <;> omega

/-- After an E sweep the left sentinel is blank and its right neighbour is 1. -/
theorem endLE (n : Nat) (r : List Bool) :
    zrun pLE (n+1) ⟨4,(n:Int)-1,ones n ++ [false], true :: r⟩ =
      some ⟨0,0,[true,false],ones n ++ r⟩ := by
  rw [zrun_add,sweepLE]
  simp only [Option.bind_some,ones_cons]
  change some (⟨0,(n:Int)-1-(n:Int)+1,[true,false],ones n ++ r⟩ : Z) = _
  congr 2 <;> omega

/-- Four moves at digit 11 erase its second bit and enter E. -/
theorem twoLE (n : Nat) (ds : List Digit) :
    zrun pLE 4 (scan 0 n (.two::ds)) =
      some ⟨4,(n:Int),ones (n+1) ++ [false],true :: false :: encode ds⟩ := by
  change some (⟨4,(n:Int)+1+1-1-1,ones (n+1) ++ [false],true :: false :: encode ds⟩ : Z) = _
  congr 2 <;> omega

/-- Five moves at digit 10 erase its first bit, set its second, and enter E. -/
theorem oneLE (n : Nat) (ds : List Digit) :
    zrun pLE 5 (scan 0 n (.one::ds)) =
      some ⟨4,(n:Int)-1,ones n ++ [false],true :: false :: true :: encode ds⟩ := by
  change some (⟨4,(n:Int)+1+1-1-1-1,ones n ++ [false],true :: false :: true :: encode ds⟩ : Z) = _
  congr 2 <;> omega

theorem emptyLE (n : Nat) :
    zrun pLE 9 (scan 0 n []) =
      some ⟨4,(n:Int)+1,ones (n+2) ++ [false],[true,false,true,true]⟩ := by
  change some (⟨4,(n:Int)+1+1+1+1+1-1-1-1-1,ones (n+2) ++ [false],[true,false,true,true]⟩ : Z) = _
  congr 2 <;> omega

theorem twoRE (n : Nat) (ds : List Digit) :
    zrun pRE 5 (scan 1 n (.two::ds)) =
      some ⟨5,(n:Int)+1,left (n+1),false :: encode ds⟩ := by
  change some (⟨5,(n:Int)+1+1-1+1-1,left (n+1),false :: encode ds⟩ : Z) = _
  congr 2 <;> omega

theorem oneRE (n : Nat) (ds : List Digit) :
    zrun pRE 6 (scan 1 n (.one::ds)) =
      some ⟨5,(n:Int),left n,false :: true :: encode ds⟩ := by
  change some (⟨5,(n:Int)+1+1-1-1+1-1,left n,false :: true :: encode ds⟩ : Z) = _
  congr 2 <;> omega

theorem emptyRE (n : Nat) :
    zrun pRE 9 (scan 1 n []) =
      some ⟨5,(n:Int)+1,left (n+1),[false,true,true]⟩ := by
  change some (⟨5,(n:Int)+1+1+1+1-1-1-1+1-1,left (n+1),[false,true,true]⟩ : Z) = _
  congr 2 <;> omega

/-- The first machine decrements a digit word, or extends it on underflow.
    The source configuration, rather than the length of its padded zipper,
    is the invariant. -/
theorem finishLE (ds : List Digit) (k : Nat) :
    ∃ t > 0, ∃ ds' z, zrun pLE t (scan 0 (2*k) ds) = some z ∧
      embed z = embed (base 0 ds') := by
  induction ds generalizing k with
  | nil =>
    have h1 := emptyLE (2*k)
    have h2 := endLE (2*k+2) [false,true,true]
    have he : ((2*k+2:Nat):Int)-1 = ((2*k:Nat):Int)+1 := by push_cast; omega
    rw [he] at h2
    refine ⟨9+(2*k+2+1),by omega,List.replicate (k+1) .two ++ [.zero,.one],_,join h1 h2,?_⟩
    unfold base scan
    rw [encode_prefix,show 2*(k+1)=2*k+2 by omega]
    change embed ⟨0,0,[true,false],ones (2*k+2)++[false,true,true]⟩ =
      embed ⟨0,0,[true,false],ones (2*k+2)++[false,true,true,false]⟩
    rw [show ones (2*k+2)++[false,true,true,false] = (ones (2*k+2)++[false,true,true])++[false] by simp]
    exact (embed_pad _ _ _ _).symm
  | cons d ds ih =>
    cases d with
    | zero =>
      obtain ⟨t,ht,ds',z,hr,hz⟩ := ih (k+1)
      have h := skipLE (2*k) ds
      rw [show 2*k+2=2*(k+1) by omega] at h
      exact ⟨2+t,by omega,ds',z,join h hr,hz⟩
    | one =>
      have h1 := oneLE (2*k) ds
      have h2 := endLE (2*k) (false::true::encode ds)
      refine ⟨5+(2*k+1),by omega,List.replicate k .two ++ .zero::ds,_,join h1 h2,?_⟩
      unfold base scan
      rw [encode_prefix]
      rfl
    | two =>
      have h1 := twoLE (2*k) ds
      have h2 := endLE (2*k+1) (false::encode ds)
      have he : ((2*k+1:Nat):Int)-1 = ((2*k:Nat):Int) := by push_cast; omega
      rw [he] at h2
      refine ⟨4+(2*k+1+1),by omega,List.replicate k .two ++ .one::ds,_,join h1 h2,?_⟩
      unfold base scan
      rw [encode_prefix,ones_snoc,List.append_assoc]
      rfl

/-- The second machine uses the same digits and a different extension word. -/
theorem finishRE (ds : List Digit) (k : Nat) :
    ∃ t > 0, ∃ ds' z, zrun pRE t (scan 1 (2*k) ds) = some z ∧
      embed z = embed (base 5 ds') := by
  induction ds generalizing k with
  | nil =>
    have h1 := emptyRE (2*k)
    have h2 := sweepRE (2*k+1) (((2*k:Nat):Int)+1) [false,true,true]
    refine ⟨9+(2*k+1),by omega,List.replicate k .two ++ [.one,.two],_,join h1 h2,?_⟩
    unfold base scan
    rw [encode_prefix,ones_snoc,List.append_assoc]
    have he : (((2*k:Nat):Int)+1)-((2*k+1:Nat):Int) = 0 := by push_cast; omega
    rw [he]
    rfl
  | cons d ds ih =>
    cases d with
    | zero =>
      obtain ⟨t,ht,ds',z,hr,hz⟩ := ih (k+1)
      have h := skipRE (2*k) ds
      rw [show 2*k+2=2*(k+1) by omega] at h
      exact ⟨2+t,by omega,ds',z,join h hr,hz⟩
    | one =>
      have h1 := oneRE (2*k) ds
      have h2 := sweepRE (2*k) ((2*k:Nat):Int) (false::true::encode ds)
      refine ⟨6+2*k,by omega,List.replicate k .two ++ .zero::ds,_,join h1 h2,?_⟩
      unfold base scan
      rw [encode_prefix,Int.sub_self]
      rfl
    | two =>
      have h1 := twoRE (2*k) ds
      have h2 := sweepRE (2*k+1) (((2*k:Nat):Int)+1) (false::encode ds)
      refine ⟨5+(2*k+1),by omega,List.replicate k .two ++ .one::ds,_,join h1 h2,?_⟩
      unfold base scan
      rw [encode_prefix,ones_snoc,List.append_assoc]
      have he : (((2*k:Nat):Int)+1)-((2*k+1:Nat):Int) = 0 := by push_cast; omega
      rw [he]
      rfl

theorem restartRE (ds : List Digit) : zrun pRE 2 (base 5 ds) = some (base 1 ds) := rfl

theorem returnLE (ds : List Digit) : ∃ t > 0, ∃ ds' z,
    zrun pLE t (base 0 ds) = some z ∧ embed z = embed (base 0 ds') := by
  exact finishLE ds 0

theorem returnRE (ds : List Digit) : ∃ t > 0, ∃ ds' z,
    zrun pRE t (base 5 ds) = some z ∧ embed z = embed (base 5 ds') := by
  obtain ⟨t,ht,ds',z,hr,hz⟩ := finishRE ds 0
  exact ⟨2+t,by omega,ds',z,join (restartRE ds) hr,hz⟩

/-- Padding on the left is also semantically irrelevant. -/
theorem embed_pad_left (q : Fin 6) (h : Int) (l r : List Bool) :
    embed ⟨q,h,l++[false],r⟩ = embed ⟨q,h,l,r⟩ := by
  unfold embed
  congr 1
  funext x
  simp only [atCell]
  split
  · exact getD_pad l _
  · rfl

theorem initialLE (m : Machine) (hm : compatible pLE m) :
    run m 8 blank = some (embed (base 0 [.zero,.one])) := by
  have hs : zrun pLE 8 BB6Coverage.Agent31Pump.start = some ⟨0,0,[true,false],[false,true,true]⟩ := rfl
  have h := zrun_sound pLE m hm 8 _ _ hs
  rw [start_embed] at h
  rw [← embed_pad 0 0 [true,false] [false,true,true]] at h
  exact h

theorem initialRE (m : Machine) (hm : compatible pRE m) :
    run m 8 blank = some (embed (base 5 [.zero,.one])) := by
  have hs : zrun pRE 8 BB6Coverage.Agent31Pump.start = some ⟨5,0,[true],[false,true,true]⟩ := rfl
  have h := zrun_sound pRE m hm 8 _ _ hs
  rw [start_embed] at h
  rw [← embed_pad_left 5 0 [true] [false,true,true]] at h
  change run m 8 blank = some (embed ⟨5,0,[true,false],[false,true,true]⟩) at h
  rw [← embed_pad 5 0 [true,false] [false,true,true]] at h
  exact h

/-- A nonempty return to the invariant from each invariant word yields
    arbitrarily long defined runs, hence never halts. -/
theorem never_of_returns (p : PartialMachine) (q : Fin 6) (m : Machine)
    (hm : compatible p m)
    (hi : run m 8 blank = some (embed (base q [.zero,.one])))
    (hr : ∀ ds, ∃ t > 0, ∃ ds' z,
      zrun p t (base q ds) = some z ∧ embed z = embed (base q ds')) : NeverHalts m := by
  have hlong : ∀ n : Nat, ∃ t ≥ n, ∃ ds, run m t blank = some (embed (base q ds)) := by
    intro n
    induction n with
    | zero => exact ⟨8,by omega,[.zero,.one],hi⟩
    | succ n ih =>
      obtain ⟨t,ht,ds,h⟩ := ih
      obtain ⟨k,hk,ds',z,hz,he⟩ := hr ds
      have hn := zrun_sound p m hm k _ _ hz
      rw [he] at hn
      refine ⟨t+k,by omega,ds',?_⟩
      rw [run_append,h]
      exact hn
  intro n
  obtain ⟨t,ht,ds,h⟩ := hlong n
  cases hn : run m n blank with
  | some c => rfl
  | none =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
    rw [hk,run_none_add m blank n k hn] at h
    contradiction

theorem neverLE (m : Machine) (hm : compatible pLE m) : NeverHalts m :=
  never_of_returns pLE 0 m hm (initialLE m hm) returnLE

theorem neverRE (m : Machine) (hm : compatible pRE m) : NeverHalts m :=
  never_of_returns pRE 5 m hm (initialRE m hm) returnRE

theorem safeLE (m : Machine) (hm : compatible pLE m) : WeightedBound 120000 m :=
  weighted_never _ m (neverLE m hm)

theorem safeRE (m : Machine) (hm : compatible pRE m) : WeightedBound 120000 m :=
  weighted_never _ m (neverRE m hm)

#print axioms finishLE
#print axioms finishRE
#print axioms neverLE
#print axioms neverRE
#print axioms safeLE
#print axioms safeRE
end BB6.Agent12Raw46.Ternary
