import SweepPumping
namespace BB6.Agent32Raw30OneREOneRFPackets
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive V | r9 | r16 | r17 deriving DecidableEq
def p : V → Nat | .r16 => 7 | _ => 5
def enterCost : V → Nat | .r9 => 4 | _ => 2
def table (v : V) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some (if v = .r9 then ⟨true,true,3⟩ else ⟨true,false,4⟩))
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (match v with | .r9 => ⟨true,false,4⟩ | .r16 => ⟨true,true,0⟩ | .r17 => ⟨true,true,2⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨v != .r9,false,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def o (n : Nat) := rep [true] n
def z (n : Nat) := rep [false] n
theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,rep,rep,ih,List.append_assoc]
theorem o_add (a b : Nat) : o (a+b)=o a++o b := rep_add _ _ _
theorem z_add (a b : Nat) : z (a+b)=z a++z b := rep_add _ _ _
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩

theorem Eone (v : V) (L R : List Bool) :
    run0 (table v) 1 ⟨4,true::L,R⟩ = some ⟨4,L,false::R⟩ := by cases v <;> rfl
theorem Esweep (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨4,o n++L,R⟩ = some ⟨4,L,z n++R⟩ := by
  have h := sweepL (table v) 4 [] [] [true] [false] 1 (Eone v) n L R
  simpa only [o,z,List.nil_append,Nat.one_mul] using h
theorem Fone (v : V) (L R : List Bool) :
    run0 (table v) 1 ⟨5,true::L,true::R⟩ = some ⟨5,true::false::L,R⟩ := by cases v <;> rfl
theorem Fsweep (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨5,true::L,o n++R⟩ = some ⟨5,true::(z n++L),R⟩ := by
  have h := sweepR (table v) 5 [true] [] [true] [false] 1 (Fone v) n L R
  simpa only [o,z,List.nil_append,List.cons_append,Nat.one_mul] using h

theorem collapse (v : V) (n : Nat) (X Y : List Bool)
    (hx : X.headD false = false) :
    run0 (table v) (enterCost v+(n+1)+1) (F (false::(o (n+2)++X)) Y) =
      some (F (false::true::X.tail) (z n++true::true::Y)) := by
  have h0 : run0 (table v) (enterCost v) (F (false::(o (n+2)++X)) Y) =
      some ⟨4,o (n+1)++X,true::true::Y⟩ := by
    cases v <;> rfl
  have h1 := Esweep v (n+1) X (true::true::Y)
  have he : z (n+1)=false::z n := rfl
  rw [he] at h1
  have h2 : run0 (table v) 1 ⟨4,X,false::(z n++true::true::Y)⟩ =
      some (F (false::true::X.tail) (z n++true::true::Y)) := by
    cases X with
    | nil => cases v <;> rfl
    | cons b X => cases b <;> first | (cases v <;> rfl) | simp at hx
  exact join0 (join0 h0 h1) h2

theorem transfer (v : V) (j : Nat) (X Y : List Bool)
    (hx : X.headD false = false) (hy : Y.headD false = false) :
    run0 (table v) (enterCost v+1+(2*j+1)+1) (F (false::true::X) (o (2*j)++Y)) =
      some (F (z (2*j+3)++true::X.tail) Y.tail) := by
  have h0 : run0 (table v) (enterCost v+1) (F (false::true::X) (o (2*j)++Y)) =
      some ⟨5,true::true::X.tail,true::(o (2*j)++Y)⟩ := by
    cases X with
    | nil => cases v <;> rfl
    | cons b X => cases b <;> first | (cases v <;> rfl) | simp at hx
  have h1 := Fsweep v (2*j+1) (true::X.tail) Y
  have h2 : run0 (table v) 1 ⟨5,true::(z (2*j+1)++true::X.tail),Y⟩ =
      some (F (z (2*j+3)++true::X.tail) Y.tail) := by
    cases Y with
    | nil => cases v <;> rfl
    | cons b Y => cases b <;> first | (cases v <;> rfl) | simp at hy
  exact join0 (join0 h0 h1) h2

theorem wide (v : V) (X Y : List Bool) :
    run0 (table v) (p v+3) (F (false::false::X) (z (p v-1)++Y)) =
      some (F (false::(o (p v)++X)) Y) := by cases v <;> rfl
theorem wideEmpty (v : V) (X : List Bool) :
    run0 (table v) (p v+3) (F (false::false::X) []) =
      some (F (false::(o (p v)++X)) []) := by cases v <;> rfl
theorem odd (v : V) (X Y : List Bool) (hy : Y.headD false = false) :
    run0 (table v) (p v+4) (F (false::false::X) (z (p v-2)++true::Y)) =
      some (F (false::false::(o (p v)++X)) Y.tail) := by
  cases Y with
  | nil => cases v <;> rfl
  | cons b Y => cases b <;> cases v <;> first | rfl | simp at hy
theorem evenD (v : V) (X Y : List Bool) :
    run0 (table v) (2*p v+3) (F (false::false::false::X) (z (p v-3)++true::true::Y)) =
      some (F (false::true::X) (z (p v-1)++true::Y)) := by cases v <;> rfl
theorem evenE (v : V) (n : Nat) (X Y : List Bool) (hx : X.headD false = false) :
    run0 (table v) (p v+2+(p v+n)+1) (F (false::false::(o n++X)) (z (p v-3)++true::true::Y)) =
      some (F (false::true::X.tail) (z (p v+n-1)++true::Y)) := by
  have h0 : run0 (table v) (p v+2) (F (false::false::(o n++X)) (z (p v-3)++true::true::Y)) =
      some ⟨4,o (p v+n)++X,true::Y⟩ := by
    rw [o_add]
    cases v <;> rfl
  have h1 := Esweep v (p v+n) X (true::Y)
  have he : z (p v+n)=false::z (p v+n-1) := by
    have hh : p v+n=(p v+n-1)+1 := by cases v <;> simp [p] <;> omega
    rw [hh]
    rfl
  rw [he] at h1
  have h2 : run0 (table v) 1 ⟨4,X,false::(z (p v+n-1)++true::Y)⟩ =
      some (F (false::true::X.tail) (z (p v+n-1)++true::Y)) := by
    cases X with
    | nil => cases v <;> rfl
    | cons b X => cases b <;> first | (cases v <;> rfl) | simp at hx
  exact join0 (join0 h0 h1) h2

inductive Data : List Bool → Prop
  | nil : Data []
  | cons (a : Nat) (X : List Bool) : Data X → Data (z (2*a+1)++true::X)
inductive P (v : V) : List Bool → Prop
  | nil : P v []
  | even (k : Nat) (Y : List Bool) : P v Y → P v (z (p v*k+(p v-2))++true::true::Y)
  | odd (k : Nat) (Y : List Bool) : P v Y → P v (z (p v*k+(p v-1))++true::Y)
inductive S (v : V) : List Bool → Prop
  | nil : S v []
  | even (k : Nat) (Y : List Bool) : P v Y → S v (z (p v*k+(p v-3))++true::true::Y)
  | odd (k : Nat) (Y : List Bool) : P v Y → S v (z (p v*k+(p v-2))++true::Y)

theorem dataHead {X} (h : Data X) : X.headD false=false := by
  cases h with
  | nil => rfl
  | cons a X h => rfl
theorem pHead {v Y} (h : P v Y) : Y.headD false=false := by
  cases h with
  | nil => rfl
  | even k Y h => cases v <;> rfl
  | odd k Y h => cases v <;> rfl
theorem pTail {v Y} (h : P v Y) : S v Y.tail := by
  cases h with
  | nil => exact S.nil
  | even k Y h =>
    have e : p v*k+(p v-2)=(p v*k+(p v-3))+1 := by cases v <;> simp [p] <;> omega
    rw [e]
    exact S.even k Y h
  | odd k Y h =>
    have e : p v*k+(p v-1)=(p v*k+(p v-2))+1 := by cases v <;> simp [p] <;> omega
    rw [e]
    exact S.odd k Y h

inductive Inv (v : V) : Z0 → Prop
  | A (k : Nat) (X Y : List Bool) : Data X → P v Y →
      Inv v (F (false::(o (p v*(k+1))++X)) Y)
  | B0 (j : Nat) (Y : List Bool) : P v Y →
      Inv v (F [false,true] (o (2*j)++Y))
  | B (a : Nat) (X : List Bool) (j : Nat) (Y : List Bool) : Data X → P v Y →
      Inv v (F (false::true::(z (2*a)++true::X)) (o (2*j)++Y))
  | D (j : Nat) (X Y : List Bool) : Data X → S v Y →
      Inv v (F (z (2*j+3)++true::X) Y)
  | E (k : Nat) (X Y : List Bool) : Data X → S v Y →
      Inv v (F (false::false::(o (p v*(k+1))++X)) Y)

theorem afterCollapse (v : V) (X Y : List Bool) (j : Nat) (hx : Data X) (hy : P v Y) :
    Inv v (F (false::true::X.tail) (o (2*j)++Y)) := by
  cases hx with
  | nil => exact Inv.B0 j Y hy
  | cons a X h => exact Inv.B a X j Y h hy

theorem aCollapse (v : V) (k : Nat) (X Y : List Bool) (hx : Data X) (hy : P v Y) :
    ∃ t : Nat, 0<t ∧ ∃ w, Inv v w ∧
      run0 (table v) t (F (false::(o (p v*(k+1))++X)) Y) = some w := by
  let n := p v*k+(p v-2)
  have e : p v*(k+1)=n+2 := by cases v <;> simp [p,n] <;> omega
  rw [e]
  have h := collapse v n X Y (dataHead hx)
  have g : P v (z n++true::true::Y) := P.even k Y hy
  have hi := afterCollapse v X (z n++true::true::Y) 0 hx g
  exact ⟨_,by cases v <;> simp [enterCost] <;> omega,_,hi,h⟩

theorem next (v : V) (s : Z0) (hs : Inv v s) :
    ∃ t : Nat, 0<t ∧ ∃ w, Inv v w ∧ run0 (table v) t s = some w := by
  cases hs with
  | A k X Y hx hy => exact aCollapse v k X Y hx hy
  | B0 j Y hy =>
    have h := transfer v j [] Y rfl (pHead hy)
    exact ⟨_,by cases v <;> simp [enterCost] <;> omega,_,Inv.D j [] Y.tail Data.nil (pTail hy),h⟩
  | B a X j Y hx hy =>
    cases a with
    | zero =>
      have h := collapse v 0 X (o (2*j)++Y) (dataHead hx)
      have hi := afterCollapse v X Y (j+1) hx hy
      rw [show 2*(j+1)=2+2*j by omega,o_add] at hi
      exact ⟨_,by cases v <;> simp [enterCost] <;> omega,_,hi,h⟩
    | succ a =>
      have h := transfer v j (z (2*(a+1))++true::X) Y (by rw [show 2*(a+1)=(2*a+1)+1 by omega];rfl) (pHead hy)
      rw [show 2*(a+1)=(2*a+1)+1 by omega] at h
      exact ⟨_,by cases v <;> simp [enterCost] <;> omega,_,Inv.D j (z (2*a+1)++true::X) Y.tail (Data.cons a X hx) (pTail hy),h⟩
  | D j X Y hx hy =>
    have hL : z (2*j+3)++true::X = false::false::(z (2*j+1)++true::X) := by
      rw [show 2*j+3=(2*j+1)+2 by omega]; rfl
    have hd := Data.cons j X hx
    cases hy with
    | nil =>
      rw [hL]
      have h := wideEmpty v (z (2*j+1)++true::X)
      refine ⟨p v+3,by omega,_,Inv.A 0 _ [] hd P.nil,?_⟩
      simpa only [Nat.zero_add,Nat.mul_one] using h
    | even k Y hy =>
      cases k with
      | zero =>
        have h := evenD v (z (2*j)++true::X) Y
        have hg : P v (z (p v-1)++true::Y) := by simpa only [Nat.mul_zero,Nat.zero_add] using P.odd 0 Y hy
        have hi := Inv.B j X 0 _ hx hg
        have e : z (2*j+3)++true::X = false::false::false::(z (2*j)++true::X) := by rfl
        rw [e]
        refine ⟨2*p v+3,by omega,_,hi,?_⟩
        simpa only [Nat.mul_zero,Nat.zero_add,o,rep,List.nil_append] using h
      | succ k =>
        rw [hL]
        have e : p v*(k+1)+(p v-3)=(p v-1)+(p v*k+(p v-2)) := by cases v <;> simp [p] <;> omega
        rw [e,z_add (p v-1) (p v*k+(p v-2)),List.append_assoc (z (p v-1))]
        have h := wide v (z (2*j+1)++true::X) (z (p v*k+(p v-2))++true::true::Y)
        refine ⟨p v+3,by omega,_,Inv.A 0 _ _ hd (P.even k Y hy),?_⟩
        simpa only [Nat.zero_add,Nat.mul_one] using h
    | odd k Y hy =>
      cases k with
      | zero =>
        rw [hL]
        have h := odd v (z (2*j+1)++true::X) Y (pHead hy)
        refine ⟨p v+4,by omega,_,Inv.E 0 _ Y.tail hd (pTail hy),?_⟩
        simpa only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] using h
      | succ k =>
        rw [hL]
        have e : p v*(k+1)+(p v-2)=(p v-1)+(p v*k+(p v-1)) := by cases v <;> simp [p] <;> omega
        rw [e,z_add (p v-1) (p v*k+(p v-1)),List.append_assoc (z (p v-1))]
        have h := wide v (z (2*j+1)++true::X) (z (p v*k+(p v-1))++true::Y)
        refine ⟨p v+3,by omega,_,Inv.A 0 _ _ hd (P.odd k Y hy),?_⟩
        simpa only [Nat.zero_add,Nat.mul_one] using h
  | E k X Y hx hy =>
    have en : p v+p v*(k+1)=p v*(k+1+1) := by cases v <;> simp [p] <;> omega
    cases hy with
    | nil =>
      have h := wideEmpty v (o (p v*(k+1))++X)
      have hi := Inv.A (v:=v) (k+1) X [] hx P.nil
      rw [← en,o_add,List.append_assoc] at hi
      exact ⟨_,by cases v <;> decide,_,hi,h⟩
    | even a Y hy =>
      cases a with
      | zero =>
        have h := evenE v (p v*(k+1)) X Y (dataHead hx)
        have e : p v+p v*(k+1)-1=p v*(k+1)+(p v-1) := by cases v <;> simp [p] <;> omega
        rw [e] at h
        have hi := afterCollapse v X (z (p v*(k+1)+(p v-1))++true::Y) 0 hx (P.odd (k+1) Y hy)
        refine ⟨p v+2+(p v+p v*(k+1))+1,by omega,_,hi,?_⟩
        simpa only [Nat.mul_zero,Nat.zero_add,o,rep,List.nil_append] using h
      | succ a =>
        have e : p v*(a+1)+(p v-3)=(p v-1)+(p v*a+(p v-2)) := by cases v <;> simp [p] <;> omega
        rw [e,z_add,List.append_assoc]
        have h := wide v (o (p v*(k+1))++X) (z (p v*a+(p v-2))++true::true::Y)
        have hi := Inv.A (k+1) X _ hx (P.even a Y hy)
        rw [← en,o_add,List.append_assoc] at hi
        exact ⟨_,by cases v <;> decide,_,hi,h⟩
    | odd a Y hy =>
      cases a with
      | zero =>
        have h := odd v (o (p v*(k+1))++X) Y (pHead hy)
        have hi := Inv.E (k+1) X Y.tail hx (pTail hy)
        rw [← en,o_add,List.append_assoc] at hi
        refine ⟨p v+4,by omega,_,hi,?_⟩
        simpa only [Nat.mul_zero,Nat.zero_add] using h
      | succ a =>
        have e : p v*(a+1)+(p v-2)=(p v-1)+(p v*a+(p v-1)) := by cases v <;> simp [p] <;> omega
        rw [e,z_add,List.append_assoc]
        have h := wide v (o (p v*(k+1))++X) (z (p v*a+(p v-1))++true::Y)
        have hi := Inv.A (k+1) X _ hx (P.odd a Y hy)
        rw [← en,o_add,List.append_assoc] at hi
        exact ⟨_,by cases v <;> decide,_,hi,h⟩

theorem seed (v : V) : ∃ t : Nat, ∃ w, Inv v w ∧ run0 (table v) t ⟨0,[],[]⟩ = some w := by
  cases v with
  | r9 => exact ⟨7,_,Inv.A 0 [] [] Data.nil P.nil,rfl⟩
  | r16 => exact ⟨53,_,Inv.A 0 (z 3++[true]) [] (Data.cons 1 [] Data.nil) P.nil,rfl⟩
  | r17 => exact ⟨7,_,Inv.A 0 [] [] Data.nil P.nil,rfl⟩
theorem prefixes (v : V) (n : Nat) : ∃ t : Nat, n≤t ∧ ∃ w, Inv v w ∧ run0 (table v) t ⟨0,[],[]⟩ = some w := by
  induction n with
  | zero =>
    obtain ⟨t,w,hi,h⟩ := seed v
    exact ⟨t,by omega,w,hi,h⟩
  | succ n ih =>
    obtain ⟨t,ht,w,hi,h⟩ := ih
    obtain ⟨u,hu,w',hi',g⟩ := next v w hi
    exact ⟨t+u,by omega,w',hi',join0 h g⟩

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro a
  obtain ⟨t,ha,z,_,hr⟩ := prefixes v a
  have hz : (zrun (table v) t BB6Coverage.Agent31Pump.start).map project = some z :=
    (run_project (table v) t BB6Coverage.Agent31Pump.start).trans hr
  cases e : zrun (table v) t BB6Coverage.Agent31Pump.start with
  | none => simp [e] at hz
  | some w =>
    have H := zrun_sound (table v) m hm t BB6Coverage.Agent31Pump.start w e
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
namespace R9
def table : PartialMachine := BB6.Agent32Raw30OneREOneRFPackets.table .r9
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneRFPackets.never .r9 m hm
#print axioms never
end R9
namespace R16
def table : PartialMachine := BB6.Agent32Raw30OneREOneRFPackets.table .r16
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneRFPackets.never .r16 m hm
#print axioms never
end R16
namespace R17
def table : PartialMachine := BB6.Agent32Raw30OneREOneRFPackets.table .r17
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneRFPackets.never .r17 m hm
#print axioms never
end R17
end BB6.Agent32Raw30OneREOneRFPackets
