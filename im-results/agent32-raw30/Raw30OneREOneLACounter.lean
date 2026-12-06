import SweepPumping
namespace BB6.Agent32Raw30OneREOneLACounter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

inductive Variant where
  | r8 | r9 | r35 | r36 | r68 | r98 | r100

def table (v : Variant) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with
    | .r8 => some (some ⟨true,false,1⟩)
    | .r9 => some (some ⟨true,false,1⟩)
    | .r35 => some (some ⟨false,false,3⟩)
    | .r36 => some (some ⟨false,false,3⟩)
    | .r68 => some (some ⟨false,false,5⟩)
    | .r98 => some (some ⟨true,false,5⟩)
    | .r100 => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => match v with
    | .r8 => some (some ⟨false,true,5⟩)
    | .r9 => some (some ⟨false,true,5⟩)
    | .r35 => some (some ⟨false,true,5⟩)
    | .r36 => some (some ⟨false,true,5⟩)
    | .r68 => some (some ⟨false,true,5⟩)
    | .r98 => none
    | .r100 => none
  | 5,false => match v with
    | .r8 => none
    | .r9 => none
    | .r35 => none
    | .r36 => none
    | .r68 => none
    | .r98 => some (some ⟨true,false,2⟩)
    | .r100 => some (some ⟨true,true,3⟩)
  | 5,true => match v with
    | .r8 => some (some ⟨true,false,2⟩)
    | .r9 => some (some ⟨true,true,3⟩)
    | .r35 => some (some ⟨true,false,2⟩)
    | .r36 => some (some ⟨true,true,3⟩)
    | .r68 => some (some ⟨true,true,3⟩)
    | .r98 => some (some ⟨false,false,5⟩)
    | .r100 => some (some ⟨false,false,5⟩)
  | _,_ => none

def o : Nat → List Bool
  | 0 => []
  | n+1 => true::o n
def z : Nat → List Bool
  | 0 => []
  | n+1 => false::z n

theorem o_add (a b : Nat) : o (a+b) = o a ++ o b := by
  induction a with
  | zero => simp [o]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,o,o,ih]
    rfl
theorem z_add (a b : Nat) : z (a+b) = z a ++ z b := by
  induction a with
  | zero => simp [z]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,z,z,ih]
    rfl

def T (n : Nat) : List Bool := false::o n
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩

-- The common B/C/D subsystem never reads any of the variant slots.
theorem Bscan1 (v : Variant) (L R : List Bool) :
    run0 (table v) 1 (B (true::L) R) = some (B L (false::R)) := rfl
theorem Bscan (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (table v) k (B (o k++L) R) = some (B L (z k++R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (Bscan1 v (o k++L) R) (ih (false::R))
    rw [show 1+k=k+1 by omega] at h
    rw [o,z]
    have hz : z k++[false] = false::z k := by
      change z k++z 1 = _
      rw [← z_add,show k+1=1+k by omega,z_add]
      rfl
    have he : z k++false::R = false::(z k++R) := by
      change z k++([false]++R) = _
      rw [← List.append_assoc,hz]
      rfl
    rw [he] at h
    exact h

theorem Dscan1 (v : Variant) (L R : List Bool) :
    run0 (table v) 1 (D (true::L) (true::R)) = some (D (true::true::L) R) := rfl
theorem Dscan (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (table v) k (D (true::L) (o k++R)) = some (D (true::(o k++L)) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (Dscan1 v L (o k++R)) (ih (true::L))
    rw [show 1+k=k+1 by omega] at h
    have hh : o k++true::L = o (k+1)++L := by
      rw [o_add,List.append_assoc]; rfl
    rw [hh] at h
    exact h

theorem Cgrow (v : Variant) (L R : List Bool) :
    run0 (table v) 5 (C (false::L) (true::false::R)) =
      some (C (false::true::L) (true::R)) := rfl
theorem Cgrow0 (v : Variant) (R : List Bool) :
    run0 (table v) 5 (C [] (true::false::R)) =
      some (C (T 1) (true::R)) := rfl

theorem Cgrows (v : Variant) (k m : Nat) (R : List Bool) :
    run0 (table v) (5*k) (C (T m) (true::(z k++R))) =
      some (C (T (m+k)) (true::R)) := by
  induction k generalizing m with
  | zero => simp [run0,z]
  | succ k ih =>
    have h1 := Cgrow v (o m) (z k++R)
    have h2 := ih (m+1)
    have h := join0 h1 h2
    rw [show 5+5*k=5*(k+1) by omega,show m+1+k=m+(k+1) by omega] at h
    exact h

theorem Bfinish (v : Variant) (m : Nat) (R : List Bool) :
    run0 (table v) 5 (B (T m) (false::false::false::R)) =
      some (E (T (m+3)) R) := by
  have h : run0 (table v) 5 (B (T m) (false::false::false::R)) =
      some (E (false::true::true::true::o m) R) := rfl
  have he : T (m+3) = false::true::true::true::o m := by
    unfold T
    rw [show m+3=3+m by omega,o_add]
    rfl
  rw [he]
  exact h

theorem Bfinish0 (v : Variant) (R : List Bool) :
    run0 (table v) 5 (B [] (false::false::false::R)) =
      some (E (T 3) R) := rfl

def lead : List Bool → Nat
  | true::R => 1+lead R
  | _ => 0
def suffix : List Bool → List Bool
  | true::R => suffix R
  | R => R
def inc : List Bool → List Bool
  | [] => [true]
  | false::R => true::R
  | true::R => false::inc R

theorem split (R : List Bool) : R = o (lead R)++suffix R := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    cases b
    · rfl
    · change true::R = o (1+lead R)++suffix R
      rw [show 1+lead R=lead R+1 by omega,o]
      exact congrArg (List.cons true) ih

theorem inc_split (R : List Bool) :
    inc R = z (lead R)++true::(suffix R).tail := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    cases b
    · rfl
    · change false::inc R = z (1+lead R)++true::(suffix R).tail
      rw [show 1+lead R=lead R+1 by omega,z]
      exact congrArg (List.cons false) ih

theorem suffix_zero (R : List Bool) : (suffix R).headD false = false := by
  induction R with
  | nil => rfl
  | cons b R ih => cases b <;> first | rfl | exact ih

theorem Dfinish (v : Variant) (L S : List Bool) (h : S.headD false = false) :
    run0 (table v) 2 (D (true::L) S) =
      some (B (true::L) (true::S.tail)) := by
  cases S with
  | nil => rfl
  | cons b S =>
    cases b
    · rfl
    · contradiction

theorem Ccarry (v : Variant) (m : Nat) (R : List Bool) :
    run0 (table v) (13+2*lead R) (C (T m) (true::true::true::R)) =
      some (E (T (m+3)) (inc R)) := by
  let k := lead R
  let S := suffix R
  have h1 : run0 (table v) 1 (C (T m) (true::true::true::R)) =
      some (D (true::false::o m) (true::true::R)) := rfl
  have h2 := Dscan v (k+2) (false::o m) S
  have hr : o (k+2)++S = true::true::R := by
    rw [show k+2=2+k by omega,o_add,List.append_assoc]
    have h := split R
    change R = o k ++ S at h
    rw [← h]
    rfl
  rw [hr] at h2
  have h3 := Dfinish v (o (k+2)++false::o m) S (suffix_zero R)
  have h4 := Bscan v (k+3) (T m) (true::S.tail)
  have h5 := Bfinish v m (z k++true::S.tail)
  have hl : o (k+3)++T m = true::(o (k+2)++false::o m) := rfl
  rw [hl] at h4
  have hz : z (k+3)++true::S.tail = false::false::false::(z k++true::S.tail) := rfl
  rw [hz] at h4
  have hh := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 1+(k+2)+2+(k+3)+5=13+2*k by omega] at hh
  rw [inc_split]
  exact hh

def W (n : Nat) (R : List Bool) : List Bool := z n++true::true::R
theorem core (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (5*n+13+2*lead R) (C (T 3) (true::W n R)) =
      some (E (T (n+6)) (inc R)) := by
  have h1 := Cgrows v n 3 (true::true::R)
  have h2 := Ccarry v (3+n) R
  have h := join0 h1 h2
  rw [show 5*n+(13+2*lead R)=5*n+13+2*lead R by omega,
    show 3+n+3=n+6 by omega] at h
  exact h

def postC (W : List Bool) : Z0 :=
  D (W.headD false::true::false::o 3) W.tail
theorem Cpost (v : Variant) (W : List Bool) :
    run0 (table v) 2 (C (T 3) (true::W)) = some (postC W) := rfl

theorem corePost (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (5*n+11+2*lead R) (postC (W n R)) =
      some (E (T (n+6)) (inc R)) := by
  have h := core v n R
  rw [show 5*n+13+2*lead R=2+(5*n+11+2*lead R) by omega,
    run0_add,Cpost] at h
  exact h


-- The five variants with B as the initial eraser.
theorem normalReturn (v : Variant) (e d n : Nat) (R : List Bool)
    (enter : ∀ L R, run0 (table v) e (E (false::true::true::L) R) =
      some (B (true::L) (true::true::R)))
    (prep : ∀ W, run0 (table v) d (E (T 3) W) = some (postC W)) :
    run0 (table v) (6*n+e+d+19+2*lead R) (E (T (n+4)) R) =
      some (E (T (n+6)) (inc R)) := by
  have h1 := enter (o (n+2)) R
  have h2 := Bscan v (n+3) [] (true::true::R)
  have h3 := Bfinish0 v (W n R)
  have h4 := prep (W n R)
  have h5 := corePost v n R
  simp only [List.append_nil] at h2
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show e+(n+3)+5+d+(5*n+11+2*lead R)=6*n+e+d+19+2*lead R by omega] at h
  exact h

-- The two remaining variants use F as the initial eraser.
theorem Fscan (v : Variant) (k : Nat) (L R : List Bool)
    (step : ∀ L R, run0 (table v) 1 (F (true::L) R) = some (F L (false::R))) :
    run0 (table v) k (F (o k++L) R) = some (F L (z k++R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (step (o k++L) R) (ih (false::R))
    rw [show 1+k=k+1 by omega] at h
    rw [o,z]
    have hz : z k++[false] = false::z k := by
      change z k++z 1 = _
      rw [← z_add,show k+1=1+k by omega,z_add]
      rfl
    have he : z k++false::R = false::(z k++R) := by
      change z k++([false]++R) = _
      rw [← List.append_assoc,hz]
      rfl
    rw [he] at h
    exact h

theorem finishF98 (W : List Bool) :
    run0 (table .r98) 16 (F [] (false::false::false::W)) =
      some (C (T 3) (true::W)) := by
  have h1 : run0 (table .r98) 1 (F [] (false::false::false::W)) =
      some (C [] (true::false::false::false::W)) := rfl
  have h2 := Cgrow0 .r98 (false::false::W)
  have h3 := Cgrows .r98 2 1 W
  exact join0 (join0 h1 h2) h3

theorem finishF100 (W : List Bool) :
    run0 (table .r100) 14 (F [] (false::false::false::W)) =
      some (C (T 3) (true::W)) := by
  have h1 : run0 (table .r100) 4 (F [] (false::false::false::W)) =
      some (C (T 1) (true::false::false::W)) := rfl
  have h2 := Cgrows .r100 2 1 W
  exact join0 h1 h2

theorem newReturn (v : Variant) (f n : Nat) (R : List Bool)
    (enter : ∀ L R, run0 (table v) 2 (E (false::true::L) R) =
      some (F L (true::true::R)))
    (step : ∀ L R, run0 (table v) 1 (F (true::L) R) = some (F L (false::R)))
    (finish : ∀ W, run0 (table v) f (F [] (false::false::false::W)) =
      some (C (T 3) (true::W))) :
    run0 (table v) (6*n+f+18+2*lead R) (E (T (n+4)) R) =
      some (E (T (n+6)) (inc R)) := by
  have h1 := enter (o (n+3)) R
  have h2 := Fscan v (n+3) [] (true::true::R) step
  have h3 := finish (W n R)
  have h4 := core v n R
  simp only [List.append_nil] at h2
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 2+(n+3)+f+(5*n+13+2*lead R)=6*n+f+18+2*lead R by omega] at h
  exact h

def bias : Variant → Nat
  | .r8 | .r98 => 34
  | .r9 | .r100 => 32
  | .r35 => 38
  | .r36 | .r68 => 36

theorem ret (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (6*n+bias v+2*lead R) (E (T (n+4)) R) =
      some (E (T (n+6)) (inc R)) := by
  cases v with
  | r8 =>
    simpa only [bias,show 6*n+2+13+19=6*n+34 by omega] using
      normalReturn .r8 2 13 n R (by intro L R; rfl) (by intro W; rfl)
  | r9 =>
    simpa only [bias,show 6*n+2+11+19=6*n+32 by omega] using
      normalReturn .r9 2 11 n R (by intro L R; rfl) (by intro W; rfl)
  | r35 =>
    simpa only [bias,show 6*n+4+15+19=6*n+38 by omega] using
      normalReturn .r35 4 15 n R (by intro L R; rfl) (by intro W; rfl)
  | r36 =>
    simpa only [bias,show 6*n+4+13+19=6*n+36 by omega] using
      normalReturn .r36 4 13 n R (by intro L R; rfl) (by intro W; rfl)
  | r68 =>
    simpa only [bias,show 6*n+4+13+19=6*n+36 by omega] using
      normalReturn .r68 4 13 n R (by intro L R; rfl) (by intro W; rfl)
  | r98 =>
    simpa only [bias,show 6*n+16+18=6*n+34 by omega] using
      newReturn .r98 16 n R (by intro L R; rfl) (by intro L R; rfl) finishF98
  | r100 =>
    simpa only [bias,show 6*n+14+18=6*n+32 by omega] using
      newReturn .r100 14 n R (by intro L R; rfl) (by intro L R; rfl) finishF100

def word : Nat → List Bool
  | 0 => []
  | n+1 => inc (word n)
def family (n : Nat) : Z0 := E (T (2*n+4)) (word n)
def cost (v : Variant) (n : Nat) : Nat := 6*(2*n)+bias v+2*lead (word n)

theorem seed (v : Variant) : run0 (table v) 6 ⟨0,[],[]⟩ = some (family 0) := by
  cases v <;> rfl

theorem growth (v : Variant) (n : Nat) :
    run0 (table v) (cost v n) (family n) = some (family (n+1)) := by
  unfold cost family
  rw [show 2*(n+1)+4=2*n+6 by omega,word]
  exact ret v (2*n) (word n)

theorem positive (v : Variant) (n : Nat) : 0 < cost v n := by
  cases v <;> simp only [cost,bias] <;> omega

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 6 (cost v) (seed v) (positive v) (growth v) m hm

#print axioms ret
#print axioms growth
#print axioms never
namespace R8
def table : PartialMachine := BB6.Agent32Raw30OneREOneLACounter.table .r8
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneLACounter.never .r8 m hm
#print axioms never
end R8
namespace R9
def table : PartialMachine := BB6.Agent32Raw30OneREOneLACounter.table .r9
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneLACounter.never .r9 m hm
#print axioms never
end R9
namespace R35
def table : PartialMachine := BB6.Agent32Raw30OneREOneLACounter.table .r35
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneLACounter.never .r35 m hm
#print axioms never
end R35
namespace R36
def table : PartialMachine := BB6.Agent32Raw30OneREOneLACounter.table .r36
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneLACounter.never .r36 m hm
#print axioms never
end R36
namespace R68
def table : PartialMachine := BB6.Agent32Raw30OneREOneLACounter.table .r68
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneLACounter.never .r68 m hm
#print axioms never
end R68
namespace R98
def table : PartialMachine := BB6.Agent32Raw30OneREOneLACounter.table .r98
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneLACounter.never .r98 m hm
#print axioms never
end R98
namespace R100
def table : PartialMachine := BB6.Agent32Raw30OneREOneLACounter.table .r100
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30OneREOneLACounter.never .r100 m hm
#print axioms never
end R100
end BB6.Agent32Raw30OneREOneLACounter
