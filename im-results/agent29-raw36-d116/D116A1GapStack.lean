import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent7D116A1GapStack
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => none
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,false,5⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨true,true,1⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,false,1⟩)
  | 4, true => some (some ⟨false,false,4⟩)
  | 5, false => some (some ⟨true,false,0⟩)
  | 5, true => some (some ⟨false,true,0⟩)
  | _, _ => none

abbrev Z (n : Nat) := rep [false] n
abbrev O (n : Nat) := rep [true] n
abbrev J (n : Nat) := rep (w "001") n
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def Reach (x y : Z0) : Prop := ∃ k, 0<k ∧ run0 table k x = some y

private theorem join {a b c : Z0} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,g⟩ := g
  exact ⟨k+l,by omega,join0 h g⟩

private theorem pad (q : Fin 6) (R : List Bool) (z : Z0) :
    Reach ⟨q,[false],R⟩ z → Reach ⟨q,[],R⟩ z := by
  rintro ⟨k,hk,h⟩
  cases k with
  | zero => omega
  | succ k => exact ⟨k+1,hk,h⟩

def enc : List Nat → List Bool
  | [] => w "00"
  | n::T => Z (n+2)++true::enc T
def right (g : List Nat) : List Bool := true::enc g
def root (L : List Bool) (g : List Nat) : Z0 := B L (right g)

private theorem eSweep (a : Nat) (L R : List Bool) :
    run0 table a (E (O a++L) R) = some (E L (Z a++R)) := by
  simpa only [E,List.nil_append,Nat.one_mul] using
    sweepL table 4 [] [] [true] [false] 1
      (by intro L R; rfl) a L R

private theorem popCore (a : Nat) (L R : List Bool) :
    Reach (B (false::(O a++false::L)) (w "1000"++R))
      (B L (true::(Z (a+2)++(w "100"++R)))) := by
  have h : run0 table 7 (B (false::(O a++false::L)) (w "1000"++R)) =
      some (E (O (a+2)++false::L) (w "100"++R)) := by rfl
  have hs := eSweep (a+2) (false::L) (w "100"++R)
  have he : run0 table 1 (E (false::L) (Z (a+2)++(w "100"++R))) =
      some (B L (true::(Z (a+2)++(w "100"++R)))) := by rfl
  exact ⟨_,by omega,join0 (join0 h hs) he⟩

private theorem popEnd (a : Nat) (R : List Bool) :
    Reach (B (false::O a) (w "1000"++R))
      (B [] (true::(Z (a+2)++(w "100"++R)))) := by
  have h : run0 table 7 (B (false::O a) (w "1000"++R)) =
      some (E (O (a+2)) (w "100"++R)) := by rfl
  have hs := eSweep (a+2) [] (w "100"++R)
  simp only [List.append_nil] at hs
  have he : run0 table 1 (E [] (Z (a+2)++(w "100"++R))) =
      some (B [] (true::(Z (a+2)++(w "100"++R)))) := by rfl
  exact ⟨_,by omega,join0 (join0 h hs) he⟩

private theorem popCoreTerminal (a : Nat) (L : List Bool) :
    Reach (B (false::(O a++false::L)) (w "100"))
      (B L (true::(Z (a+2)++w "100"))) := by
  have h : run0 table 7 (B (false::(O a++false::L)) (w "100")) =
      some (E (O (a+2)++false::L) (w "100")) := by rfl
  have hs := eSweep (a+2) (false::L) (w "100")
  have he : run0 table 1 (E (false::L) (Z (a+2)++w "100")) =
      some (B L (true::(Z (a+2)++w "100"))) := by rfl
  exact ⟨_,by omega,join0 (join0 h hs) he⟩

private theorem popEndTerminal (a : Nat) :
    Reach (B (false::O a) (w "100"))
      (B [] (true::(Z (a+2)++w "100"))) := by
  have h : run0 table 7 (B (false::O a) (w "100")) =
      some (E (O (a+2)) (w "100")) := by rfl
  have hs := eSweep (a+2) [] (w "100")
  simp only [List.append_nil] at hs
  have he : run0 table 1 (E [] (Z (a+2)++w "100")) =
      some (B [] (true::(Z (a+2)++w "100"))) := by rfl
  exact ⟨_,by omega,join0 (join0 h hs) he⟩

theorem pop (a n : Nat) (L : List Bool) (g : List Nat) :
    Reach (root (false::(O a++false::L)) ((n+1)::g))
      (root L (a::n::g)) := by
  exact popCore a L (Z n++true::enc g)

theorem popLast (a n : Nat) (g : List Nat) :
    Reach (root (false::O a) ((n+1)::g)) (root [] (a::n::g)) := by
  exact popEnd a (Z n++true::enc g)

theorem popTerminal (a : Nat) (L : List Bool) :
    Reach (root (false::(O a++false::L)) []) (root L [a]) :=
  popCoreTerminal a L
theorem popLastTerminal (a : Nat) :
    Reach (root (false::O a) []) (root [] [a]) :=
  popEndTerminal a

private theorem rot (a b : List Bool) (n : Nat) :
    rep (a++b) n ++ a = a ++ rep (b++a) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc]; rw [ih]

private theorem chainEnc (j : Nat) (g : List Nat) :
    enc (List.replicate j 0++g) = J j++enc g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [List.replicate_succ,List.cons_append,enc,rep,List.append_assoc]
    rw [ih]
    rfl

private theorem chainSweep (j : Nat) (L R : List Bool) :
    run0 table (13*j) (B (w "010"++L) (rep (w "010") j++R)) =
      some (B (w "010"++(rep (w "000") j++L)) R) := by
  simpa only [B,List.nil_append,List.append_assoc] using
    sweepR table 1 (w "010") [] (w "010") (w "000") 13
      (by intro L R; rfl) j L R

private theorem tripleZero (j : Nat) :
    rep (w "000") j=Z (3*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 3*(j+1)=3*j+3 by omega]
    change w "000"++rep (w "000") j = _
    rw [ih]
    rfl

private theorem chainCore (j : Nat) (L R : List Bool) :
    Reach (B (false::L) (w "10010"++(rep (w "010") j++R)))
      (B (w "010"++(Z (3*j)++(w "001"++L))) R) := by
  have h : run0 table 15 (B (false::L) (w "10010"++(rep (w "010") j++R))) =
      some (B (w "010001"++L) (rep (w "010") j++R)) := by rfl
  have hs := chainSweep j (w "001"++L) R
  rw [tripleZero] at hs
  exact ⟨_,by omega,join0 h hs⟩

def packet (j : Nat) (L : List Bool) : List Bool :=
  w "0110"++(Z (3*j)++true::L)

private theorem zerosMove (n : Nat) (L : List Bool) :
    Z n++(w "001"++L) = w "00"++(Z n++true::L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::(Z n++(w "001"++L)) = _
    rw [ih]
    rfl

private theorem chainFinish (j : Nat) (L R : List Bool) :
    run0 table 9 (B (w "010"++(Z (3*j)++(w "001"++L))) (w "00"++R)) =
      some (B (packet j L) (w "100"++R)) := by
  rw [zerosMove]
  rfl

private theorem chainFinishTerminal (j : Nat) (L : List Bool) :
    run0 table 9 (B (w "010"++(Z (3*j)++(w "001"++L))) (w "0")) =
      some (B (packet j L) (w "100")) := by
  rw [zerosMove]
  rfl

theorem push (j n : Nat) (L : List Bool) (g : List Nat) :
    Reach (root (false::L) (List.replicate (j+1) 0++((n+1)::g)))
      (root (packet j L) (n::g)) := by
  unfold root right
  rw [chainEnc]
  have hr : true::(J (j+1)++enc ((n+1)::g)) =
      w "10010"++(rep (w "010") j++(w "00"++(Z n++true::enc g))) := by
    change w "1001"++(J j++([false]++(w "00"++(Z n++true::enc g)))) = _
    have h : J j++[false] = [false]++rep (w "010") j := rot (w "0") (w "01") j
    rw [← List.append_assoc (J j),h]
    rfl
  rw [hr]
  have h := chainCore j L (w "00"++(Z n++true::enc g))
  have hs := chainFinish j L (Z n++true::enc g)
  exact join h ⟨9,by decide,hs⟩

theorem pushTerminal (j : Nat) (L : List Bool) :
    Reach (root (false::L) (List.replicate (j+1) 0))
      (root (packet j L) []) := by
  unfold root right
  have hr : enc (List.replicate (j+1) 0) = J (j+1)++w "00" := by
    rw [← List.append_nil (List.replicate (j+1) 0),chainEnc]; rfl
  rw [hr]
  have hr' : true::(J (j+1)++w "00") =
      w "10010"++(rep (w "010") j++w "0") := by
    change w "1001"++(J j++([false]++w "0")) = _
    have h : J j++[false] = [false]++rep (w "010") j := rot (w "0") (w "01") j
    rw [← List.append_assoc (J j),h]
    rfl
  rw [hr']
  exact join (chainCore j L (w "0")) ⟨9,by decide,chainFinishTerminal j L⟩

theorem skip (L : List Bool) (g : List Nat) :
    Reach (root (w "11"++L) (0::g)) (root (w "11000"++L) g) :=
  ⟨13,by decide,by rfl⟩
theorem shift (L : List Bool) (n : Nat) (g : List Nat) :
    Reach (root (w "11"++L) ((n+1)::g)) (root (w "011"++L) (n::g)) :=
  ⟨15,by decide,by rfl⟩
theorem shiftTerminal (L : List Bool) :
    Reach (root (w "11"++L) []) (root (w "011"++L) []) :=
  ⟨15,by decide,by rfl⟩
theorem single (L : List Bool) (g : List Nat) :
    Reach (root (w "100"++L) g) (root (w "010"++L) g) := by
  cases g <;> exact ⟨6,by decide,by rfl⟩
theorem singleLast (g : List Nat) :
    Reach (root (w "1") g) (root (w "010") g) := by
  cases g <;> exact ⟨6,by decide,by rfl⟩
theorem singleLastZero (g : List Nat) :
    Reach (root (w "10") g) (root (w "010") g) := by
  cases g <;> exact ⟨6,by decide,by rfl⟩

theorem padRoot (g : List Nat) (z : Z0) :
    Reach (root [false] g) z → Reach (root [] g) z :=
  pad 1 (right g) z

theorem entry : run0 table 32 ⟨0,[],[]⟩ = some (root [] [0,1]) := by rfl
#print axioms pop
#print axioms push
#print axioms pushTerminal
#print axioms skip
#print axioms shift
#print axioms single
#print axioms entry
end BB6.Agent7D116A1GapStack
