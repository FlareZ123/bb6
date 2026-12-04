import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent9Raw55OLF1LE847
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def ones (n : Nat) := rep [true] n
def zeros (n : Nat) := rep [false] n
def code (n : Nat) := zeros n ++ [true]

inductive Block where
  | two | twelve
  deriving DecidableEq, Repr
def Block.n : Block → Nat
  | .two => 2
  | .twelve => 12

def leftTail : List Block → List Bool
  | [] => []
  | b::bs => false :: (ones b.n ++ leftTail bs)

inductive Word where
  | stop | stopD | stopSixD | stopFive
  | push2 (w : Word) | reset12 (w : Word) | seven (w : Word)
  | six (w : Word) | five (w : Word)
  deriving DecidableEq, Repr

def d : List Bool := [false,true,false,true]
def fiveD : List Bool := [false,true,false,true,false,true,false,true,false,true]

def bits : Word → List Bool
  | .stop => []
  | .stopD => d
  | .stopSixD => code 6 ++ d
  | .stopFive => fiveD
  | .push2 w => code 2 ++ bits w
  | .reset12 w => code 12 ++ bits w
  | .seven w => d ++ code 7 ++ bits w
  | .six w => code 6 ++ d ++ code 2 ++ bits w
  | .five w => fiveD ++ code 2 ++ bits w

def prepend (b : Block) (w : Word) : Word :=
  match b with
  | .two => .push2 w
  | .twelve => .reset12 w

def rebuild : List Block → Word → Word
  | [], w => w
  | b::bs,w => rebuild bs (prepend b w)

def rebuildBits : List Block → List Bool → List Bool
  | [],r => r
  | b::bs,r => rebuildBits bs (code b.n ++ r)

theorem rebuild_eq (bs : List Block) (w : Word) :
    rebuildBits bs (bits w) = bits (rebuild bs w) := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | two => exact ih (.push2 w)
    | twelve => exact ih (.reset12 w)

def B (xs : List Block) (w : Word) : Z0 :=
  ⟨1,ones 2 ++ leftTail xs,bits w⟩

theorem entry : run0 table 13 ⟨0,[],[]⟩ = some (B [] .stopD) := by rfl

theorem pushStep (L R : List Bool) :
    run0 table 3 ⟨1,true::true::L,code 2 ++ R⟩ =
    some ⟨1,true::true::false::true::true::L,R⟩ := by rfl

theorem incTwo (L R : List Bool) :
    run0 table 8 ⟨1,true::true::L,d ++ R⟩ =
    some ⟨1,ones 6 ++ L,R⟩ := by rfl

theorem incFive (L R : List Bool) :
    run0 table 20 ⟨1,true::true::L,fiveD ++ R⟩ =
    some ⟨1,ones 12 ++ L,R⟩ := by rfl

theorem fivePush (L R : List Bool) :
    run0 table 23 ⟨1,true::true::L,fiveD ++ code 2 ++ R⟩ =
    some ⟨1,true::true::false::(ones 12 ++ L),R⟩ := by rfl

theorem resetStep (L R : List Bool) :
    run0 table 12 ⟨1,true::L,zeros 5 ++ R⟩ =
    some ⟨4,true::L,true::(d ++ R)⟩ := by rfl

theorem resetBlank (L : List Bool) :
    run0 table 12 ⟨1,true::L,[]⟩ =
    some ⟨4,true::L,true::d⟩ := by rfl

theorem scanF (L R : List Bool) :
    run0 table 1 ⟨5,[true]++L,R⟩ =
    some ⟨5,L,[false]++R⟩ := by rfl

theorem scanRepeat (m : Nat) (L R : List Bool) :
    run0 table m ⟨5,ones m ++ L,R⟩ =
    some ⟨5,L,zeros m ++ R⟩ := by
  simpa only [ones,zeros,List.nil_append,Nat.one_mul] using
    sweepL table 5 [] [] [true] [false] 1 scanF m L R

theorem scanOne (m : Nat) (L R : List Bool) :
    run0 table (1+m+1) ⟨4,ones (m+1) ++ false::L,true::R⟩ =
    some ⟨4,L,true::(code (m+1) ++ R)⟩ := by
  have h1 : run0 table 1 ⟨4,ones (m+1) ++ false::L,true::R⟩ =
      some ⟨5,ones m ++ false::L,false::true::R⟩ := by rfl
  have h2 := scanRepeat m (false::L) (false::true::R)
  have h3 : run0 table 1 ⟨5,false::L,zeros m ++ false::true::R⟩ =
      some ⟨4,L,true::(code (m+1) ++ R)⟩ := by
    change some (Z0.mk 4 L (true::(zeros m ++ false::true::R))) = _
    simp only [code,zeros,rep,List.singleton_append,List.append_assoc,← rep_snoc [false] m]
    rfl
  exact join0 (join0 h1 h2) h3

theorem scanLast (m : Nat) (R : List Bool) :
    run0 table (1+m+1+3) ⟨4,ones (m+1),true::R⟩ =
    some ⟨1,[true,true],code (m+1) ++ R⟩ := by
  have h1 : run0 table 1 ⟨4,ones (m+1),true::R⟩ =
      some ⟨5,ones m,false::true::R⟩ := by rfl
  have h2 := scanRepeat m [] (false::true::R)
  simp only [List.append_nil] at h2
  have h3 : run0 table 1 ⟨5,[],zeros m ++ false::true::R⟩ =
      some ⟨4,[],true::(code (m+1) ++ R)⟩ := by
    change some (Z0.mk 4 [] (true::(zeros m ++ false::true::R))) = _
    simp only [code,zeros,rep,List.singleton_append,List.append_assoc,← rep_snoc [false] m]
    rfl
  have h4 : run0 table 3 ⟨4,[],true::(code (m+1) ++ R)⟩ =
      some ⟨1,[true,true],code (m+1) ++ R⟩ := by rfl
  exact join0 (join0 (join0 h1 h2) h3) h4

theorem scan (xs : List Block) (m : Nat) (R : List Bool) :
    ∃ k, 0 < k ∧ run0 table k ⟨4,ones (m+1) ++ leftTail xs,true::R⟩ =
    some ⟨1,[true,true],rebuildBits xs (code (m+1) ++ R)⟩ := by
  induction xs generalizing m R with
  | nil =>
    exact ⟨1+m+1+3,by omega,by simpa only [leftTail,List.append_nil,rebuildBits] using scanLast m R⟩
  | cons b bs ih =>
    have h1 := scanOne m (ones b.n ++ leftTail bs) R
    cases b with
    | two =>
      obtain ⟨k,hk,h2⟩ := ih 1 (code (m+1) ++ R)
      exact ⟨1+m+1+k,by omega,join0 h1 h2⟩
    | twelve =>
      obtain ⟨k,hk,h2⟩ := ih 11 (code (m+1) ++ R)
      exact ⟨1+m+1+k,by omega,join0 h1 h2⟩

theorem resetScan (xs : List Block) (m : Nat) (w : Word) (R : List Bool)
    (he : code (m+1) ++ d ++ R = bits w) :
    ∃ k, 0 < k ∧ run0 table k ⟨1,ones (m+1) ++ leftTail xs,zeros 5 ++ R⟩ =
    some (B [] (rebuild xs w)) := by
  have h1 := resetStep (ones m ++ leftTail xs) R
  obtain ⟨k,hk,h2⟩ := scan xs m (d ++ R)
  have h := join0 h1 h2
  refine ⟨12+k,by omega,?_⟩
  have he' : code (m+1) ++ (d ++ R) = bits w := by simpa only [List.append_assoc] using he
  rw [he',rebuild_eq] at h
  exact h

theorem resetScanBlank (xs : List Block) (m : Nat) (w : Word)
    (he : code (m+1) ++ d = bits w) :
    ∃ k, 0 < k ∧ run0 table k ⟨1,ones (m+1) ++ leftTail xs,[]⟩ =
    some (B [] (rebuild xs w)) := by
  have h1 := resetBlank (ones m ++ leftTail xs)
  obtain ⟨k,hk,h2⟩ := scan xs m d
  have h := join0 h1 h2
  rw [he,rebuild_eq] at h
  exact ⟨12+k,by omega,h⟩

theorem advance (xs : List Block) (w : Word) :
    ∃ ys v k, 0 < k ∧ run0 table k (B xs w) = some (B ys v) := by
  cases w with
  | stop =>
    obtain ⟨k,hk,h⟩ := resetScanBlank xs 1 (.push2 .stopD) (by rfl)
    exact ⟨[],rebuild xs (.push2 .stopD),k,hk,h⟩
  | stopD =>
    have h1 := incTwo (leftTail xs) []
    obtain ⟨k,hk,h2⟩ := resetScanBlank xs 5 .stopSixD (by rfl)
    exact ⟨[],rebuild xs .stopSixD,8+k,by omega,join0 h1 h2⟩
  | stopSixD =>
    obtain ⟨k,hk,h⟩ := resetScan xs 1 (.push2 .stopFive) (code 1 ++ d) (by rfl)
    exact ⟨[],rebuild xs (.push2 .stopFive),k,hk,h⟩
  | stopFive =>
    have h1 := incFive (leftTail xs) []
    obtain ⟨k,hk,h2⟩ := resetScanBlank xs 11 (.reset12 .stopD) (by rfl)
    exact ⟨[],rebuild xs (.reset12 .stopD),20+k,by omega,join0 h1 h2⟩
  | push2 w =>
    exact ⟨.two::xs,w,3,by decide,pushStep (leftTail xs) (bits w)⟩
  | reset12 w =>
    obtain ⟨k,hk,h⟩ := resetScan xs 1 (.push2 (.seven w)) (code 7 ++ bits w) (by rfl)
    exact ⟨[],rebuild xs (.push2 (.seven w)),k,hk,h⟩
  | seven w =>
    have h1 := incTwo (leftTail xs) (code 7 ++ bits w)
    obtain ⟨k,hk,h2⟩ := resetScan xs 5 (.six w) (code 2 ++ bits w) (by rfl)
    exact ⟨[],rebuild xs (.six w),8+k,by omega,join0 h1 h2⟩
  | six w =>
    obtain ⟨k,hk,h⟩ := resetScan xs 1 (.push2 (.five w)) (code 1 ++ d ++ code 2 ++ bits w) (by rfl)
    exact ⟨[],rebuild xs (.push2 (.five w)),k,hk,h⟩
  | five w =>
    exact ⟨.twelve::xs,w,23,by decide,fivePush (leftTail xs) (bits w)⟩

/-- All-time original-machine result. Each grammar transition has
positive primitive cost, hence arbitrarily long defined blank prefixes. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ n : Nat, ∃ t xs w, n ≤ t ∧
      run0 table t ⟨0,[],[]⟩ = some (B xs w) := by
    intro n
    induction n with
    | zero => exact ⟨13,[],.stopD,by omega,entry⟩
    | succ n ih =>
      obtain ⟨t,xs,w,ht,hr⟩ := ih
      obtain ⟨ys,v,k,hk,hg⟩ := advance xs w
      exact ⟨t+k,ys,v,by omega,join0 hr hg⟩
  intro n
  obtain ⟨t,xs,w,ht,hr⟩ := arbitrary n
  open BB6Coverage.Agent50Zipper in
  have hz : (zrun table t start).map project = some (B xs w) :=
    (run_project table t start).trans hr
  open BB6Coverage.Agent50Zipper in
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms entry
#print axioms advance
#print axioms never
end BB6.Agent9Raw55OLF1LE847
