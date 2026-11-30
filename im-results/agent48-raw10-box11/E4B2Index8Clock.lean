import E4B2Index8Macros

namespace BB6.Agent48E4B2Index8
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def value : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*value bs

def inc : List Bool → List Bool
  | [] => []
  | false::bs => true::bs
  | true::bs => false::inc bs

def pop : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+pop bs

def low : List Bool → Nat
  | [] => 0
  | b::_ => if b then 1 else 0

def flag (marked : Bool) : Nat := if marked then 1 else 0
def charge (marked : Bool) (bs : List Bool) : Nat := 12*pop bs + 2*flag marked*low bs

def enc : List Bool → List Bool
  | [] => S
  | b::bs => (if b then U else ZB)++enc bs

def encM : List Bool → List Bool
  | [] => P++S
  | b::bs => (if b then U else ZB)++(P++enc bs)

def conf (marked : Bool) (j : Nat) (bs : List Bool) : Z0 :=
  a j (if marked then encM bs else enc bs)

theorem valueLt (bs : List Bool) : value bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [value,List.length_cons,Nat.pow_succ,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem valueRepTrue (n : Nat) : value (List.replicate n true)+1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,value,ite_true,Nat.pow_succ]
    omega

theorem allOnes (bs : List Bool) (h : value bs+1=2^bs.length) :
    bs=List.replicate bs.length true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hv := valueLt bs
    cases b with
    | false =>
      simp only [value,List.length_cons,Nat.pow_succ,Bool.false_eq_true,ite_false] at h
      omega
    | true =>
      simp only [value,List.length_cons,Nat.pow_succ,ite_true] at h
      have hh : value bs+1=2^bs.length := by omega
      simpa only [List.length_cons,List.replicate_succ] using congrArg (List.cons true) (ih hh)

theorem incLength (bs : List Bool) : (inc bs).length=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [inc,ih]

theorem incVal (bs : List Bool) (h : value bs+1<2^bs.length) :
    value (inc bs)=value bs+1 := by
  induction bs with
  | nil => simp [value] at h
  | cons b bs ih =>
    cases b with
    | false => simp [inc,value,Nat.add_comm]
    | true =>
      simp only [value,List.length_cons,Nat.pow_succ,ite_true] at h
      have hh : value bs+1<2^bs.length := by omega
      simp only [inc,value,Bool.false_eq_true,ite_false,ite_true]
      rw [ih hh]
      omega

theorem leadingTrue (bs : List Bool) :
    (∃ n, bs = List.replicate n true) ∨
    (∃ n rest, bs = List.replicate n true ++ false::rest) := by
  induction bs with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b bs ih =>
    cases b
    · exact Or.inr ⟨0,bs,rfl⟩
    · rcases ih with ⟨n,h⟩ | ⟨n,rest,h⟩
      · exact Or.inl ⟨n+1,by rw [h]; rfl⟩
      · exact Or.inr ⟨n+1,rest,by rw [h]; rfl⟩

theorem encRep (b : Bool) (n : Nat) (bs : List Bool) :
    enc (List.replicate n b++bs)=rep (if b then U else ZB) n++enc bs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,enc,rep,ih,List.append_assoc]

theorem incPrefix (k : Nat) (bs : List Bool) :
    inc (List.replicate k true++false::bs)=List.replicate k false++true::bs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,inc,ih]

theorem popTruePrefix (k : Nat) (bs : List Bool) :
    pop (List.replicate k true++bs)=k+pop bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,pop,ite_true,ih]
    omega

theorem popFalsePrefix (k : Nat) (bs : List Bool) :
    pop (List.replicate k false++bs)=pop bs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,pop,Bool.false_eq_true,ite_false,Nat.zero_add,ih]

theorem notFull (k : Nat) (h : value (List.replicate k true)+1<2^(List.replicate k true).length) : False := by
  rw [List.length_replicate,valueRepTrue] at h
  omega

theorem normalInc (marked : Bool) (j : Nat) (bs : List Bool)
    (hm : marked=true → bs≠[]) (hlt : value bs+1<2^bs.length) :
    ∃ t, run0 table t (conf marked j bs)=some (conf marked (j+1) (inc bs)) ∧
      t+charge marked (inc bs)=22+2*flag marked+4*j+charge marked bs := by
  cases marked with
  | false =>
    rcases leadingTrue bs with ⟨k,h⟩ | ⟨k,rest,h⟩
    · subst bs
      exact False.elim (notFull k hlt)
    · subst bs
      refine ⟨10+4*j+12*k,?_,?_⟩
      · rw [incPrefix]
        simpa only [conf,Bool.false_eq_true,ite_false,encRep,enc,ite_true,List.append_assoc] using normal j k (enc rest)
      · rw [incPrefix]
        simp only [charge,flag,Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,
          popTruePrefix,popFalsePrefix,pop,ite_true,Nat.zero_add]
        omega
  | true =>
    cases bs with
    | nil => exact False.elim (hm rfl rfl)
    | cons b rest =>
      cases b with
      | false =>
        refine ⟨10+4*j,?_,?_⟩
        · simpa only [conf,ite_true,encM,inc,Bool.false_eq_true,ite_false,rep,List.nil_append,Nat.mul_zero,Nat.add_zero] using normal j 0 (P++enc rest)
        · simp only [charge,flag,ite_true,inc,pop,low,Bool.false_eq_true,ite_false,Nat.zero_add]
          omega
      | true =>
        rcases leadingTrue rest with ⟨k,h⟩ | ⟨k,tail,h⟩
        · subst rest
          exact False.elim (notFull (k+1) hlt)
        · subst rest
          refine ⟨26+4*j+12*k,?_,?_⟩
          · simp only [conf,ite_true,encM,inc,incPrefix,encRep,enc,Bool.false_eq_true,ite_false]
            exact normalMarked j k (enc tail)
          · simp only [inc,incPrefix,charge,flag,ite_true,pop,low,Bool.false_eq_true,ite_false,
              popTruePrefix,popFalsePrefix,Nat.zero_add]
            omega

theorem clockStep (d j b : Nat) :
    2*d*d+b*d+4*d*(j+1)+(b+2)+4*j =
      2*(d+1)*(d+1)+b*(d+1)+4*(d+1)*j := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

/-- Count a complete fixed-width binary fill by induction, with a telescoping
    population-count and low-bit potential. No concrete long run is evaluated. -/
theorem fill (marked : Bool) (d j : Nat) (bs : List Bool)
    (hm : marked=true → bs≠[]) (hd : value bs+d+1=2^bs.length) :
    ∃ t, run0 table t (conf marked j bs)=some (conf marked (j+d) (List.replicate bs.length true)) ∧
      t+charge marked (List.replicate bs.length true) =
        2*d*d+(20+2*flag marked)*d+4*d*j+charge marked bs := by
  induction d generalizing j bs with
  | zero =>
    have he := allOnes bs (by omega)
    refine ⟨0,?_,?_⟩
    · rw [Nat.add_zero,←he]
      rfl
    · rw [←he]
      simp
  | succ d ih =>
    have hlt : value bs+1<2^bs.length := by omega
    obtain ⟨s,hs,hcharge⟩ := normalInc marked j bs hm hlt
    have hd' : value (inc bs)+d+1=2^(inc bs).length := by
      rw [incVal bs hlt,incLength]
      omega
    have hm' : marked=true → inc bs≠[] := by
      intro hmark hnil
      have H := incLength bs
      rw [hnil] at H
      cases bs with
      | nil => exact hm hmark rfl
      | cons b bs => simp at H
    obtain ⟨t,ht,hclock⟩ := ih (j+1) (inc bs) hm' hd'
    rw [incLength] at ht hclock
    have hr := join0 hs ht
    rw [show j+1+d=j+(d+1) by omega] at hr
    refine ⟨s+t,hr,?_⟩
    have hc := clockStep d j (20+2*flag marked)
    omega

#print axioms normalInc
#print axioms fill
end BB6.Agent48E4B2Index8
