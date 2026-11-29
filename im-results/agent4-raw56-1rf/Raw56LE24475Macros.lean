import Raw56LEStutter

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE24475
open BB6Coverage BB6Coverage.Agent31Pump

/-- Literal frozen 24475 table. B1 remains unspecified. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

abbrev T := rep [true]
abbrev Zs := rep [false]
abbrev E (l r : List Bool) : Z0 := ⟨4,l,r⟩
/-- The supplied right word includes the scanned cell. -/
abbrev RA (q : Fin 6) (l r : List Bool) : Z0 := ⟨q,r.headD false::l,r.tail⟩

theorem repAdd (p : List Bool) (m n : Nat) : rep p (m+n) = rep p m ++ rep p n := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem Tadd (m n : Nat) : T (m+n) = T m ++ T n := repAdd [true] m n
theorem Zadd (m n : Nat) : Zs (m+n) = Zs m ++ Zs n := repAdd [false] m n

theorem Tsuffix (n : Nat) (L : List Bool) : T n ++ true::L = T (n+1) ++ L := by
  change rep [true] n ++ ([true]++L) = rep [true] (n+1) ++ L
  rw [← List.append_assoc,rep_snoc]; rfl

theorem Zsuffix (n : Nat) (L : List Bool) : Zs n ++ false::L = Zs (n+1) ++ L := by
  change rep [false] n ++ ([false]++L) = rep [false] (n+1) ++ L
  rw [← List.append_assoc,rep_snoc]; rfl

def Reach (a b : Z0) : Prop := ∃ t, run0 table t a = some b
theorem reachRefl (a : Z0) : Reach a a := ⟨0,rfl⟩
theorem ofRun {a b : Z0} {t : Nat} (h : run0 table t a = some b) : Reach a b := ⟨t,h⟩
theorem reachTrans {a b c : Z0} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := g
  exact ⟨t+u,join0 ht hu⟩

-- Exact literal primitive sweeps, valid for arbitrary untouched tails.
theorem fsweep (n : Nat) (L R : List Bool) :
    run0 table n (RA 5 L (T n++R)) = some (RA 5 (Zs n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 table 1 (RA 5 L (T (n+1)++R)) =
        some (RA 5 (false::L) (T n++R)) := rfl
    have h' := join0 h (ih (false::L))
    rw [show 1+n=n+1 by omega,Zsuffix] at h'
    exact h'

theorem dsweep (n : Nat) (L R : List Bool) :
    run0 table n ⟨3,Zs n++L,R⟩ = some ⟨3,L,T n++R⟩ := by
  simpa only [List.nil_append,Nat.one_mul] using
    sweepL table 3 [] [] [false] [true] 1 (fun L R => rfl) n L R

theorem erase (n : Nat) (L R : List Bool) :
    run0 table n ⟨4,T n++L,R⟩ = some ⟨4,L,Zs n++R⟩ := by
  simpa only [List.nil_append,Nat.one_mul] using
    sweepL table 4 [] [] [true] [false] 1 (fun L R => rfl) n L R

theorem enter (l r : List Bool) (hl : l.headD false = false) :
    run0 table 1 (E l r) = some (RA 5 (true::l.tail) r) := by
  cases l with
  | nil => rfl
  | cons b L => cases b with
    | false => rfl
    | true => simp at hl

theorem prefixF (n : Nat) (l R : List Bool) (hl : l.headD false = false) :
    run0 table (1+n) (E l (T n++R)) =
      some (RA 5 (Zs n++true::l.tail) R) :=
  join0 (enter l (T n++R) hl) (fsweep n (true::l.tail) R)

-- g>=4: consume exactly three explicit right zeros; left pop is separate.
theorem largeCore (l R : List Bool) (hl : l.headD false = false) :
    run0 table 7 (E l (Zs 3++R)) = some (E l.tail (T 4++R)) := by
  cases l with
  | nil => rfl
  | cons b L => cases b with
    | false => rfl
    | true => simp at hl

theorem near3 (l R : List Bool) (hl : l.headD false = false) :
    run0 table 4 (E l (Zs 2++true::R)) =
      some (E (false::false::true::l.tail) (true::R)) := by
  cases l with
  | nil => rfl
  | cons b L => cases b with
    | false => rfl
    | true => simp at hl

-- g=2: transfer all but the last one, then use the terminal turn.
theorem twoOne (l R : List Bool) (hl : l.headD false = false) :
    run0 table 5 (E l (false::true::true::R)) =
      some (E (false::true::l.tail) (false::true::R)) := by
  cases l with
  | nil => rfl
  | cons b L => cases b with
    | false => rfl
    | true => simp at hl

theorem twoLastFinite (l R : List Bool) (hl : l.headD false = false) :
    run0 table 11 (E l (false::true::(Zs 4++R))) =
      some (E (false::true::l.tail) (Zs 2++T 3++R)) := by
  cases l with
  | nil => rfl
  | cons b L => cases b with
    | false => rfl
    | true => simp at hl

theorem twoLastEnd (l : List Bool) (hl : l.headD false = false) :
    run0 table 11 (E l [false,true]) =
      some (E (false::true::l.tail) (Zs 2++T 3)) := by
  cases l with
  | nil => rfl
  | cons b L => cases b with
    | false => rfl
    | true => simp at hl

theorem twoCore (n : Nat) (l U V : List Bool) (hl : l.headD false = false)
    (last : ∀ w : List Bool, w.headD false = false →
      run0 table 11 (E w (false::true::U)) =
        some (E (false::true::w.tail) V)) :
    run0 table (5*n+11) (E l (false::(T (n+1)++U))) =
      some (E (false::(T (n+1)++l.tail)) V) := by
  induction n generalizing l with
  | zero => exact last l hl
  | succ n ih =>
    have h := twoOne l (T n++U) hl
    have h' := ih (false::true::l.tail) rfl
    have hh := join0 h h'
    rw [show 5+(5*n+11)=5*(n+1)+11 by omega] at hh
    change run0 table (5*(n+1)+11) (E l (false::(T (n+2)++U))) =
        some (E (false::(T (n+1)++true::l.tail)) V) at hh
    rw [Tsuffix] at hh
    exact hh

theorem twoFinite (n : Nat) (l R : List Bool) (hl : l.headD false = false) :
    run0 table (5*n+11) (E l (false::(T (n+1)++(Zs 4++R)))) =
      some (E (false::(T (n+1)++l.tail)) (Zs 2++T 3++R)) :=
  twoCore n l (Zs 4++R) (Zs 2++T 3++R) hl (fun w hw => twoLastFinite w R hw)

theorem twoEnd (n : Nat) (l : List Bool) (hl : l.headD false = false) :
    run0 table (5*n+11) (E l (false::T (n+1))) =
      some (E (false::(T (n+1)++l.tail)) (Zs 2++T 3)) := by
  simpa only [List.append_nil] using
    twoCore n l [] (Zs 2++T 3) hl (fun w hw => twoLastEnd w hw)

-- g=1 and at least three following zeros, or the implicit blank.
theorem longCore (n : Nat) (l U R : List Bool) (hl : l.headD false = false)
    (turn : ∀ L : List Bool, run0 table 2 (RA 5 L U) =
      some ⟨3,Zs 3++L,R⟩) :
    run0 table (2*n+7) (E l (T n++U)) = some (E l.tail (T (n+4)++R)) := by
  have h := prefixF n l U hl
  have h' := turn (Zs n++true::l.tail)
  have hz : Zs 3++(Zs n++true::l.tail) = Zs (n+3)++true::l.tail := by
    rw [← List.append_assoc,← Zadd,show 3+n=n+3 by omega]
  rw [hz] at h'
  have hd := dsweep (n+3) (true::l.tail) R
  have he : run0 table 1 ⟨3,true::l.tail,T (n+3)++R⟩ =
      some (E l.tail (T (n+4)++R)) := rfl
  have hh := join0 (join0 (join0 h h') hd) he
  rw [show 1+n+2+(n+3)+1=2*n+7 by omega] at hh
  exact hh

theorem longFinite (n : Nat) (l R : List Bool) (hl : l.headD false = false) :
    run0 table (2*n+7) (E l (T n++(Zs 3++R))) = some (E l.tail (T (n+4)++R)) :=
  longCore n l (Zs 3++R) R hl (fun L => rfl)

theorem longEnd (n : Nat) (l : List Bool) (hl : l.headD false = false) :
    run0 table (2*n+7) (E l (T n)) = some (E l.tail (T (n+4))) := by
  simpa only [List.append_nil] using longCore n l [] [] hl (fun L => rfl)

theorem short1 (n : Nat) (l R : List Bool) (hl : l.headD false = false) :
    run0 table (n+5) (E l (T n++false::true::true::R)) =
      some (E (false::(Zs n++true::l.tail)) (false::true::R)) := by
  have h := prefixF n l (false::true::true::R) hl
  have h' : run0 table 4 (RA 5 (Zs n++true::l.tail) (false::true::true::R)) =
      some (E (false::(Zs n++true::l.tail)) (false::true::R)) := rfl
  have hh := join0 h h'
  rw [show 1+n+4=n+5 by omega] at hh
  exact hh

theorem short2 (n : Nat) (l R : List Bool) (hl : l.headD false = false) :
    run0 table (n+4) (E l (T n++false::false::true::R)) =
      some (E (false::false::(Zs n++true::l.tail)) (true::R)) := by
  have h := prefixF n l (false::false::true::R) hl
  have h' : run0 table 3 (RA 5 (Zs n++true::l.tail) (false::false::true::R)) =
      some (E (false::false::(Zs n++true::l.tail)) (true::R)) := rfl
  have hh := join0 h h'
  rw [show 1+n+3=n+4 by omega] at hh
  exact hh

-- Repetition is proved by induction, not by expanding any large unary word.
theorem repeatFinite (q n : Nat) (L R : List Bool) :
    Reach (E (Zs q++L) (T n++(Zs (3*q)++R)))
      (E L (T (n+4*q)++R)) := by
  induction q generalizing n with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,rep,List.nil_append]; exact reachRefl _
  | succ q ih =>
    have h := longFinite n (false::(Zs q++L)) (Zs (3*q)++R) rfl
    have hh := reachTrans (ofRun h) (ih (n+4))
    rw [show n+4+4*q=n+4*(q+1) by omega] at hh
    change Reach (E (false::(Zs q++L)) (T n++(Zs (3*(q+1))++R)))
      (E L (T (n+4*(q+1))++R))
    rw [show 3*(q+1)=3+3*q by omega,Zadd 3 (3*q)]
    simpa only [List.append_assoc] using hh

theorem repeatRoot (q n : Nat) (R : List Bool) :
    Reach (E [] (T n++(Zs (3*q)++R))) (E [] (T (n+4*q)++R)) := by
  induction q generalizing n with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,rep,List.nil_append]; exact reachRefl _
  | succ q ih =>
    have h := longFinite n [] (Zs (3*q)++R) rfl
    have hh := reachTrans (ofRun h) (ih (n+4))
    rw [show n+4+4*q=n+4*(q+1) by omega] at hh
    rw [show 3*(q+1)=3+3*q by omega,Zadd]
    simpa only [List.append_assoc] using hh

theorem repeatEnd (q n : Nat) (L : List Bool) :
    Reach (E (Zs q++L) (T n)) (E L (T (n+4*q))) := by
  induction q generalizing n with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,rep,List.nil_append]; exact reachRefl _
  | succ q ih =>
    have h := longEnd n (false::(Zs q++L)) rfl
    have hh := reachTrans (ofRun h) (ih (n+4))
    rw [show n+4+4*q=n+4*(q+1) by omega] at hh
    exact hh

theorem entry7 : run0 table 7 ⟨0,[],[]⟩ = some (E [] [false,true,true,true]) := rfl

theorem neverFromRoot (n : Nat) (h : Reach ⟨0,[],[]⟩ (E [] (T n)))
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  obtain ⟨t,ht⟩ := h
  refine never_of_growth table (fun k => E [] (T (n+4*k))) t
    (fun k => 2*(n+4*k)+7) ?_ ?_ ?_ m hm
  · simpa only [Nat.mul_zero,Nat.add_zero] using ht
  · intro k; omega
  · intro k
    have hg := longEnd (n+4*k) [] rfl
    rw [show n+4*k+4=n+4*(k+1) by omega] at hg
    exact hg

#print axioms repeatFinite
#print axioms repeatRoot
#print axioms repeatEnd
#print axioms neverFromRoot
end BB6.Agent4Raw56.LE24475
