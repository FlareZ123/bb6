import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50ZeroRC19496
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB0RC0LA---1LD1RF1LE0LD0RC0LD1LF1RA. -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,false,3⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev C (l w : List Bool) : Z0 := ⟨2,w.headD false::l,w.tail⟩
abbrev D (l r : List Bool) : Z0 := ⟨3,l,r⟩
abbrev E (w : List Bool) : Z0 := ⟨4,[],w⟩
abbrev a10 : List Bool := [true,false]
abbrev a111 : List Bool := [true,true,true]
abbrev b01 : List Bool := [false,true]
abbrev b001 : List Bool := [false,false,true]

/-- Finite carry prefix with a safe terminal. The final three terminal
constructors account for implicit blank cells. -/
inductive Scan : List Bool → List Bool → Prop
  | zero (r : List Bool) : Scan (false::r) (true::r)
  | empty : Scan [] [true]
  | terminal (r : List Bool) : Scan ([true,true,false,false]++r) ([false,false,true,true]++r)
  | endOne : Scan [true] [false,true,true]
  | endTwo : Scan [true,true] [false,false,true,true]
  | endThree : Scan [true,true,false] [false,false,true,true]
  | ten {w v : List Bool} : Scan w v → Scan (a10++w) (b01++v)
  | triple {w v : List Bool} : Scan w v → Scan (a111++w) (b001++v)

def Path (x y : Z0) : Prop := ∃ k : Nat, run0 table k x = some y

theorem Path.trans {x y z : Z0} (h : Path x y) (g : Path y z) : Path x z := by
  obtain ⟨n,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨n+k,join0 h g⟩

theorem cTen (l w : List Bool) :
    run0 table 4 (C l (a10++w)) = some (C ([false,true]++l) w) := by rfl
theorem cTriple (l w : List Bool) :
    run0 table 3 (C l (a111++w)) = some (C ([false,true,true]++l) w) := by rfl
theorem dTen (l w : List Bool) :
    run0 table 2 (D ([false,true]++l) w) = some (D l (b01++w)) := by rfl
theorem dTriple (l w : List Bool) :
    run0 table 3 (D ([false,true,true]++l) w) = some (D l (b001++w)) := by rfl

theorem scan_sound {w v : List Bool} (h : Scan w v) (l : List Bool) :
    Path (C l w) (D l v) := by
  induction h generalizing l with
  | zero r => exact ⟨1,rfl⟩
  | empty => exact ⟨1,rfl⟩
  | terminal r => exact ⟨9,rfl⟩
  | endOne => exact ⟨7,rfl⟩
  | endTwo => exact ⟨9,rfl⟩
  | endThree => exact ⟨9,rfl⟩
  | @ten w v h ih =>
      exact Path.trans (Path.trans ⟨4,cTen l w⟩ (ih ([false,true]++l))) ⟨2,dTen l v⟩
  | @triple w v h ih =>
      exact Path.trans (Path.trans ⟨3,cTriple l w⟩ (ih ([false,true,true]++l))) ⟨3,dTriple l v⟩

theorem homeReturn {w v : List Bool} (h : Scan w v) :
    ∃ k : Nat, 0 < k ∧ run0 table k (E w) = some (E (true::v)) := by
  obtain ⟨k,hk⟩ := scan_sound h [false]
  have h1 : run0 table 1 (E w) = some (C [false] w) := by rfl
  have h2 : run0 table 1 (D [false] v) = some (E (true::v)) := by rfl
  exact ⟨1+k+1,by omega,join0 (join0 h1 hk) h2⟩

def delta (q : Fin 9) (b : Bool) : Fin 9 :=
  match q.val,b with
  | 0,_ => 1
  | 1,false => 2
  | 1,true => 3
  | 2,false => 4
  | 2,true => 5
  | 3,_ => 4
  | 4,false => 6
  | 4,true => 7
  | 5,false => 7
  | 5,true => 6
  | 6,false => 8
  | 6,true => 0
  | 8,false => 1
  | _,_ => 7

def read : Fin 9 → List Bool → Fin 9
  | q,[] => q
  | q,b::w => read (delta q b) w

def accepting (q : Fin 9) : Bool := q != 5 && q != 7
def accepts (q : Fin 9) (w : List Bool) : Bool := accepting (read q w)
def Pair (p q : Fin 9) : Prop :=
  (p=0 ∧ q=0) ∨ (p=2 ∧ q=3) ∨ (p=4 ∧ q=5)

theorem sink (w : List Bool) : accepts 7 w = false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih

theorem pairTen {p q : Fin 9} (h : Pair p q) :
    Pair (read p a10) (read q b01) ∨ read p a10 = 7 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem pairTriple {p q : Fin 9} (h : Pair p q) :
    Pair (read p a111) (read q b001) ∨ read p a111 = 7 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (Or.inr (Or.inr ⟨rfl,rfl⟩))
  · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inr rfl

theorem termZero {p q : Fin 9} (h : Pair p q) : delta p false = delta q true := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem termFour {p q : Fin 9} (h : Pair p q) :
    read p [true,true,false,false] = read q [false,false,true,true] := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem bad {p q : Fin 9} (h : Pair p q) : read p [true,true,false,true] = 7 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem endAccept {p q : Fin 9} (h : Pair p q) :
    (accepts p [] = true → accepts q [true] = true) ∧
    (accepts p [true] = true → accepts q [false,true,true] = true) ∧
    (accepts p [true,true] = true → accepts q [false,false,true,true] = true) ∧
    (accepts p [true,true,false] = true → accepts q [false,false,true,true] = true) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

/-- Every accepted suffix has a safe scan, and the transformed suffix is
accepted in the paired output state. The recursion consumes two or three
input symbols per carry; no bound on the number of carries is assumed. -/
theorem normalize (w : List Bool) (p q : Fin 9) (hp : Pair p q)
    (ha : accepts p w = true) : ∃ v, Scan w v ∧ accepts q v = true := by
  cases w with
  | nil => exact ⟨[true],Scan.empty,(endAccept hp).1 ha⟩
  | cons a r =>
    cases a with
    | false =>
        refine ⟨true::r,Scan.zero r,?_⟩
        change accepts (delta q true) r = true
        rw [← termZero hp]
        exact ha
    | true =>
      cases r with
      | nil => exact ⟨[false,true,true],Scan.endOne,(endAccept hp).2.1 ha⟩
      | cons b r =>
        cases b with
        | false =>
            have ha' : accepts (read p a10) r = true := ha
            rcases pairTen hp with h | h
            · obtain ⟨v,hv,hh⟩ := normalize r _ _ h ha'
              exact ⟨b01++v,Scan.ten hv,hh⟩
            · rw [h,sink] at ha'
              contradiction
        | true =>
          cases r with
          | nil => exact ⟨[false,false,true,true],Scan.endTwo,(endAccept hp).2.2.1 ha⟩
          | cons d r =>
            cases d with
            | true =>
                have ha' : accepts (read p a111) r = true := ha
                rcases pairTriple hp with h | h
                · obtain ⟨v,hv,hh⟩ := normalize r _ _ h ha'
                  exact ⟨b001++v,Scan.triple hv,hh⟩
                · rw [h,sink] at ha'
                  contradiction
            | false =>
              cases r with
              | nil => exact ⟨[false,false,true,true],Scan.endThree,(endAccept hp).2.2.2 ha⟩
              | cons d r =>
                cases d with
                | false =>
                    refine ⟨[false,false,true,true]++r,Scan.terminal r,?_⟩
                    change accepts (read q [false,false,true,true]) r = true
                    rw [← termFour hp]
                    exact ha
                | true =>
                    have ha' : accepts (read p [true,true,false,true]) r = true := ha
                    rw [bad hp,sink] at ha'
                    contradiction
termination_by w.length

theorem addTen (k : Nat) {w v : List Bool} (h : Scan w v) :
    Scan (rep a10 k++w) (rep b01 k++v) := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [rep,List.append_assoc] using Scan.ten ih

theorem shift (k : Nat) (r : List Bool) :
    true::(rep b01 k++r) = rep a10 k++(true::r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [rep,List.append_assoc,List.cons_append,List.nil_append]
      rw [ih]

theorem rep_snoc (k : Nat) : rep a10 (k+1)=rep a10 k++a10 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [rep,List.append_assoc] using congrArg (a10++·) ih

def home (k : Nat) (z : List Bool) : Z0 := E (rep a10 k++b01++z)

theorem advance (k : Nat) (z : List Bool) (hz : accepts 0 z = true) :
    ∃ t v, 0 < t ∧ run0 table t (home k z) = some (home (k+1) v) ∧ accepts 0 v = true := by
  obtain ⟨n,hn,h1⟩ := homeReturn (addTen k (Scan.zero (true::z)))
  have h1' : run0 table n (home k z) = some (E (rep a10 k++a111++z)) := by
    simpa only [home,List.append_assoc,List.cons_append,List.nil_append,shift] using h1
  obtain ⟨v,hv,hv'⟩ := normalize z 0 0 (Or.inl ⟨rfl,rfl⟩) hz
  obtain ⟨m,hm,h2⟩ := homeReturn (addTen k (Scan.triple hv))
  have h2' : run0 table m (E (rep a10 k++a111++z)) = some (home (k+1) v) := by
    have H : true::(rep b01 k++(b001++v)) = rep a10 (k+1)++b01++v := by
      rw [shift,rep_snoc]
      simp only [List.append_assoc]
      rfl
    rw [H] at h2
    simpa only [home,List.append_assoc] using h2
  exact ⟨n+m,v,by omega,join0 h1' h2',hv'⟩

theorem first : run0 table 16 ⟨0,[],[]⟩ = some (home 1 [true]) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t n z, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (home n z) ∧ accepts 0 z = true := by
    intro k
    induction k with
    | zero => exact ⟨16,1,[true],by omega,first,rfl⟩
    | succ k ih =>
      obtain ⟨t,n,z,ht,hr,hz⟩ := ih
      obtain ⟨c,v,hc,he,hv⟩ := advance n z hz
      exact ⟨t+c,n+1,v,by omega,join0 hr he,hv⟩
  intro n
  obtain ⟨t,k,z,ht,hr,_⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home k z) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms scan_sound
#print axioms normalize
#print axioms never
end BB6.Agent50ZeroRC19496
