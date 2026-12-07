import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneLF8080
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB0RC0LA1RE1LD0RB1LE---1LF1LC1RA0LF. -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

abbrev O (n : Nat) : List Bool := rep [true] n
abbrev Z (n : Nat) : List Bool := rep [false] n
abbrev F (L R : List Bool) : Z0 := ⟨5,L,R⟩
abbrev E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def enc : List Bool → List Bool
  | [] => []
  | b::d => false::b::enc d
def inc : List Bool → List Bool
  | [] => [true]
  | false::d => true::d
  | true::d => false::inc d

def Step (a b : Z0) : Prop := ∃ k : Nat, 0 < k ∧ run0 table k a = some b
theorem stepOf {k : Nat} {a b : Z0} (hp : 0 < k)
    (h : run0 table k a = some b) : Step a b := ⟨k,hp,h⟩
theorem Step.trans {a b c : Z0} (h : Step a b) (g : Step b c) : Step a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

theorem rep_add (P : List Bool) (n m : Nat) :
    rep P (n+m) = rep P n ++ rep P m := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    simp only [rep,List.append_assoc,ih]

theorem Oadd (n m : Nat) : O (n+m) = O n ++ O m := rep_add [true] n m
theorem Zadd (n m : Nat) : Z (n+m) = Z n ++ Z m := rep_add [false] n m

theorem scanBlock (L R : List Bool) :
    run0 table 3 (E (true::true::L) (true::R)) =
      some (E (true::true::false::L) R) := rfl
theorem scanOnes (n : Nat) (L R : List Bool) :
    run0 table (3*n) (E ([true,true]++L) (O n++R)) =
      some (E ([true,true]++Z n++L) R) := by
  exact sweepR table 4 [true,true] [] [true] [false] 3 (by
    intro L R
    exact scanBlock L R) n L R

theorem enter0 (l R : List Bool) (h : l.headD false = false) :
    run0 table 4 (F l (O 4++R)) =
      some (E ([true,true,false,false,true]++l.tail) R) := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> simp_all <;> rfl
theorem enter1 (l R : List Bool) (h : l.headD false = false) :
    run0 table 3 (F l (false::O 2++R)) =
      some (E ([true,true,true,true]++l.tail) R) := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> simp_all <;> rfl

theorem firstBit (d L : List Bool) :
    Step (E (true::true::L) (enc d))
      (E (d.headD false::true::true::true::L) (enc d.tail)) := by
  cases d with
  | nil => exact stepOf (k:=8) (by decide) (by rfl)
  | cons b d => exact stepOf (k:=8) (by decide) (by rfl)

theorem carryBlock (d L : List Bool) :
    Step (E (true::true::true::true::L) (enc d))
      (E (d.headD false::true::true::true::true::true::L) (enc d.tail)) := by
  cases d with
  | nil => exact stepOf (k:=8) (by decide) (by rfl)
  | cons b d => exact stepOf (k:=8) (by decide) (by rfl)

theorem sweepBack (n : Nat) (L R : List Bool) :
    run0 table n (F (O n++L) R) = some (F L (Z n++R)) := by
  simpa only [List.nil_append,List.append_nil,Nat.one_mul] using
    sweepL table 5 [] [] [true] [false] 1 (by intros; rfl) n L R

theorem finishBit (n : Nat) (L R : List Bool) :
    Step (E (false::O (n+3)++L) R) (F L (Z (n+3)++true::R)) := by
  apply stepOf (k:=1+(n+3)) (by omega)
  exact join0 (show run0 table 1 (E (false::O (n+3)++L) R) =
    some (F (O (n+3)++L) (true::R)) by rfl) (sweepBack (n+3) L (true::R))

theorem carry (d : List Bool) (n : Nat) (L : List Bool) :
    Step (E (d.headD false::O (n+3)++L) (enc d.tail))
      (F L (Z (n+2)++enc (inc d))) := by
  induction d generalizing n with
  | nil =>
    simpa [inc,enc,rep_add (P:=[false]) n 3,rep_add (P:=[false]) n 2,rep,List.append_assoc]
      using finishBit n L []
  | cons b d ih =>
    cases b with
    | false =>
      simpa [inc,enc,rep_add (P:=[false]) n 3,rep_add (P:=[false]) n 2,rep,List.append_assoc]
        using finishBit n L (enc d)
    | true =>
      have h := carryBlock d (O n++L)
      have h1 : Step (E (true::O (n+3)++L) (enc d))
          (E (d.headD false::O ((n+2)+3)++L) (enc d.tail)) := by
        rw [show n+3=3+n by omega,Oadd 3 n,show n+2+3=5+n by omega,Oadd 5 n]
        simpa only [rep,List.append_assoc,List.nil_append,List.cons_append] using h
      have h2 := h1.trans (ih (n+2))
      change Step (E (true::O (n+3)++L) (enc d))
        (F L (Z (n+2)++enc (inc (true::d))))
      rw [Zadd (n+2) 2] at h2
      simpa [enc,inc,rep,List.append_assoc] using h2

theorem prepare0 (k : Nat) (l d : List Bool) (h : l.headD false = false) :
    Step (F l (O (6*k+6)++enc d))
      (F (Z (6*k+4)++true::l.tail) (Z 2++enc (inc d))) := by
  have h0 := enter0 l (O (6*k+2)++enc d) h
  have h1 := scanOnes (6*k+2) ([false,false,true]++l.tail) (enc d)
  have hh := join0 h0 h1
  have hp : Step (F l (O (6*k+6)++enc d))
      (E (true::true::(Z (6*k+4)++true::l.tail)) (enc d)) := by
    apply stepOf (k:=4+3*(6*k+2)) (by omega)
    rw [show 6*k+6=4+(6*k+2) by omega,Oadd 4 (6*k+2),
        show 6*k+4=(6*k+2)+2 by omega,Zadd (6*k+2) 2]
    simpa only [rep,List.append_assoc,List.nil_append,List.cons_append] using hh
  have hc := (firstBit d (Z (6*k+4)++true::l.tail)).trans
    (carry d 0 (Z (6*k+4)++true::l.tail))
  exact hp.trans hc

theorem prepare1 (k : Nat) (l d : List Bool) (h : l.headD false = false) :
    Step (F l (false::O (6*k+6)++enc d))
      (F (Z (6*k+4)++true::true::l.tail) (Z 2++enc (inc d))) := by
  have h0 := enter1 l (O (6*k+4)++enc d) h
  have h1 := scanOnes (6*k+4) (true::true::l.tail) (enc d)
  have hh := join0 h0 h1
  have hp : Step (F l (false::O (6*k+6)++enc d))
      (E (true::true::(Z (6*k+4)++true::true::l.tail)) (enc d)) := by
    apply stepOf (k:=3+3*(6*k+4)) (by omega)
    rw [show 6*k+6=2+(6*k+4) by omega,Oadd 2 (6*k+4)]
    simpa only [rep,List.append_assoc,List.nil_append,List.cons_append] using hh
  have hc := (firstBit d (Z (6*k+4)++true::true::l.tail)).trans
    (carry d 0 (Z (6*k+4)++true::true::l.tail))
  exact hp.trans hc

theorem rebuild (L R : List Bool) :
    Step (F (Z 4++L) (Z 2++R)) (F L (O 6++R)) :=
  stepOf (k:=10) (by decide) (by rfl)
theorem retreat1 (L R : List Bool) :
    Step (F (true::L) R) (F L (false::R)) :=
  stepOf (k:=1) (by decide) (by rfl)
theorem retreat2 (L R : List Bool) :
    Step (F (true::true::L) R) (F L (false::false::R)) :=
  stepOf (k:=2) (by decide) (by rfl)

def Restore (k : Nat) : Prop := ∀ L d : List Bool, ∃ d',
    Step (F (Z (6*k+4)++L) (Z 2++enc d)) (F L (O (6*k+6)++enc d'))
def Pass0 (k : Nat) : Prop := ∀ l d : List Bool, l.headD false = false → ∃ d',
    Step (F l (O (6*k+6)++enc d)) (F l.tail (false::O (6*k+6)++enc d'))
def Pass1 (k : Nat) : Prop := ∀ l d : List Bool, l.headD false = false → ∃ d',
    Step (F l (false::O (6*k+6)++enc d)) (F l.tail (false::false::O (6*k+6)++enc d'))

theorem passes (k : Nat) (hr : Restore k) : Pass0 k ∧ Pass1 k := by
  constructor
  · intro l d h
    obtain ⟨d',hs⟩ := hr (true::l.tail) (inc d)
    exact ⟨d',(prepare0 k l d h).trans (hs.trans (retreat1 l.tail _))⟩
  · intro l d h
    obtain ⟨d',hs⟩ := hr (true::true::l.tail) (inc d)
    exact ⟨d',(prepare1 k l d h).trans (hs.trans (retreat2 l.tail _))⟩

theorem allPasses (k : Nat) : Restore k ∧ Pass0 k ∧ Pass1 k := by
  induction k with
  | zero =>
    have h : Restore 0 := by
      intro L d
      exact ⟨d,rebuild L (enc d)⟩
    exact ⟨h,passes 0 h⟩
  | succ k ih =>
    obtain ⟨hr,h0,h1⟩ := ih
    have h : Restore (k+1) := by
      intro L d
      obtain ⟨a,ha⟩ := hr (Z 6++L) d
      obtain ⟨b,hb⟩ := h0 (Z 6++L) a (by rfl)
      obtain ⟨e,he⟩ := h1 (Z 5++L) b (by rfl)
      have hA : Step (F (Z (6*(k+1)+4)++L) (Z 2++enc d))
          (F (Z 6++L) (O (6*k+6)++enc a)) := by
        rw [show 6*(k+1)+4=(6*k+4)+6 by omega,Zadd (6*k+4) 6]
        simpa only [List.append_assoc] using ha
      have hB : Step (F (Z 6++L) (O (6*k+6)++enc a))
          (F (Z 5++L) (false::O (6*k+6)++enc b)) := hb
      have hE : Step (F (Z 5++L) (false::O (6*k+6)++enc b))
          (F (Z 4++L) (Z 2++O (6*k+6)++enc e)) := he
      have hR : Step (F (Z 4++L) (Z 2++O (6*k+6)++enc e))
          (F L (O (6*(k+1)+6)++enc e)) := by
        rw [show 6*(k+1)+6=6+(6*k+6) by omega,Oadd 6 (6*k+6)]
        simpa only [List.append_assoc] using rebuild L (O (6*k+6)++enc e)
      exact ⟨e,hA.trans (hB.trans (hE.trans hR))⟩
    exact ⟨h,passes (k+1) h⟩

def home (k : Nat) (d : List Bool) : Z0 := F [] (O (6*k+6)++enc d)
theorem advance (k : Nat) (d : List Bool) : ∃ d', Step (home k d) (home (k+1) d') := by
  obtain ⟨_,h0,h1⟩ := allPasses k
  obtain ⟨a,ha⟩ := h0 [] d (by rfl)
  obtain ⟨b,hb⟩ := h1 [] a (by rfl)
  have hc : Step (F [] (Z 2++O (6*k+6)++enc b))
      (home (k+1) b) := by
    unfold home
    rw [show 6*(k+1)+6=6+(6*k+6) by omega,Oadd 6 (6*k+6)]
    apply stepOf (k:=10) (by decide)
    rfl
  exact ⟨b,ha.trans (hb.trans hc)⟩

theorem first : run0 table 63 ⟨0,[],[]⟩ = some (home 0 [false,true]) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t n d, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (home n d) := by
    intro k
    induction k with
    | zero => exact ⟨63,0,[false,true],by omega,first⟩
    | succ k ih =>
      obtain ⟨t,n,d,ht,hr⟩ := ih
      obtain ⟨e,c,hc,he⟩ := advance n d
      exact ⟨t+c,n+1,e,by omega,join0 hr he⟩
  intro n
  obtain ⟨t,k,d,ht,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home k d) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have HH := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at HH
    rw [show t=n+(t-n) by omega,run_append] at HH
    cases he : run m n blank with
    | none => simp [he] at HH
    | some c => rfl

#print axioms carry
#print axioms allPasses
#print axioms advance
#print axioms never
end BB6.Agent50OneLF8080
