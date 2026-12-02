import E4B2Index8Compose

namespace BB6.Agent48E4B2Index8Fill
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent48E4B2Index8 BB6.Agent48E4B2Index8Compose
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def digit (b : Bool) : List Bool := if b then U else ZB
def enc : List Bool → List Bool
  | [] => []
  | b::bs => digit b ++ enc bs

/-- The distance to the all-ones value, written directly in little-endian digits. -/
def deficit : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 0 else 1) + 2*deficit bs

def zeroes : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 0 else 1) + zeroes bs

/-- A single finite-width binary increment, with its carry length. -/
def inc : List Bool → Option (List Bool × Nat)
  | [] => none
  | false::bs => some (true::bs,0)
  | true::bs => (inc bs).map (fun (cs,k) => (false::cs,k+1))

theorem inc_none (bs : List Bool) (h : inc bs = none) : deficit bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp [inc] at h
    · cases e : inc bs with
      | none => simp [deficit,ih e]
      | some x => simp [inc,e] at h

theorem inc_data {bs cs : List Bool} {k : Nat} (h : inc bs = some (cs,k)) :
    deficit bs = deficit cs+1 ∧ zeroes cs+1 = zeroes bs+k ∧ cs.length=bs.length := by
  induction bs generalizing cs k with
  | nil => simp [inc] at h
  | cons b bs ih =>
    cases b
    · have he : (true::bs,0) = (cs,k) := Option.some.inj h
      cases he
      simp [deficit,zeroes,Nat.add_comm]
    · cases e : inc bs with
      | none => simp [inc,e] at h
      | some pair =>
        obtain ⟨ds,j⟩ := pair
        have he : (false::ds,j+1) = (cs,k) := Option.some.inj (by simpa only [inc,e,Option.map_some] using h)
        cases he
        obtain ⟨hd,hz,hl⟩ := ih e
        simp only [deficit,zeroes,Bool.false_eq_true,ite_false,ite_true,List.length_cons]
        omega

theorem inc_shape {bs cs : List Bool} {k : Nat} (h : inc bs = some (cs,k)) :
    ∃ tail, bs = List.replicate k true ++ false::tail ∧
      cs = List.replicate k false ++ true::tail := by
  induction bs generalizing cs k with
  | nil => simp [inc] at h
  | cons b bs ih =>
    cases b
    · have he : (true::bs,0) = (cs,k) := Option.some.inj h
      cases he
      exact ⟨bs,rfl,rfl⟩
    · cases e : inc bs with
      | none => simp [inc,e] at h
      | some pair =>
        obtain ⟨ds,j⟩ := pair
        have he : (false::ds,j+1) = (cs,k) := Option.some.inj (by simpa only [inc,e,Option.map_some] using h)
        cases he
        obtain ⟨tail,ht,hu⟩ := ih e
        exact ⟨tail,by simp only [List.replicate_succ,List.cons_append,ht],
          by simp only [List.replicate_succ,List.cons_append,hu]⟩

theorem enc_rep (b : Bool) (n : Nat) (bs : List Bool) :
    enc (List.replicate n b ++ bs) = rep (digit b) n ++ enc bs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,enc,rep,ih,List.append_assoc]

theorem zero_data (bs : List Bool) (h : deficit bs = 0) :
    enc bs = rep U bs.length ∧ zeroes bs = 0 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    cases b
    · simp [deficit] at h
    · have hd : deficit bs=0 := by
        simp only [deficit,ite_true,Nat.zero_add] at h
        omega
      obtain ⟨he,hz⟩ := ih hd
      simp [enc,digit,rep,zeroes,he,hz]

theorem incrementRun (j : Nat) (L : List Bool) {bs cs : List Bool} {k : Nat}
    (h : inc bs = some (cs,k)) :
    run0 table (10+4*j+12*k) (A j (enc bs ++ L)) =
      some (A (j+1) (enc cs ++ L)) := by
  obtain ⟨tail,ht,hu⟩ := inc_shape h
  rw [ht,hu,enc_rep,enc_rep]
  simpa only [enc,digit,ite_true,Bool.false_eq_true,ite_false,List.append_assoc] using
    normalCarry j k (enc tail ++ L)

/-- Polynomial clock potential. The linear correction is the number of zero digits. -/
def F (j d : Nat) : Nat := 2*d*d+(4*j+20)*d

theorem F_succ (j d : Nat) : F j (d+1) = F (j+1) d + 4*j+22 := by
  simp only [F,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
  omega

theorem fill_aux (d : Nat) (bs : List Bool) (j : Nat) (L : List Bool)
    (hd : deficit bs=d) :
    ∃ t, run0 table t (A j (enc bs ++ L)) =
      some (A (j+d) (rep U bs.length ++ L)) ∧
      t+12*zeroes bs = F j d := by
  induction d generalizing bs j with
  | zero =>
    obtain ⟨he,hz⟩ := zero_data bs hd
    exact ⟨0,by simp [run0,he],by simp [hz,F]⟩
  | succ d ih =>
    cases e : inc bs with
    | none =>
      have hn := inc_none bs e
      omega
    | some pair =>
      obtain ⟨cs,k⟩ := pair
      obtain ⟨hdd,hz,hl⟩ := inc_data e
      have hcs : deficit cs=d := by omega
      obtain ⟨t,hr,ht⟩ := ih cs (j+1) hcs
      have h0 := incrementRun j L e
      have h1 := join0 h0 hr
      rw [hl,show j+1+d=j+(d+1) by omega] at h1
      refine ⟨10+4*j+12*k+t,h1,?_⟩
      rw [F_succ]
      omega

theorem fill (bs : List Bool) (j : Nat) (L : List Bool) :
    ∃ t, run0 table t (A j (enc bs ++ L)) =
      some (A (j+deficit bs) (rep U bs.length ++ L)) ∧
      t+12*zeroes bs = F j (deficit bs) :=
  fill_aux (deficit bs) bs j L rfl

def markedWord (b : Bool) (bs : List Bool) (L : List Bool) : List Bool :=
  digit b ++ P ++ enc bs ++ L

theorem markedLow (j : Nat) (bs : List Bool) (L : List Bool) :
    run0 table (10+4*j) (A j (markedWord false bs L)) =
      some (A (j+1) (markedWord true bs L)) := by
  simpa only [markedWord,digit,ite_true,Bool.false_eq_true,ite_false,rep,List.nil_append,
    Nat.mul_zero,Nat.add_zero,List.append_assoc] using
    normalCarry j 0 (P ++ enc bs ++ L)

theorem markedHigh (j : Nat) (L : List Bool) {bs cs : List Bool} {k : Nat}
    (h : inc bs = some (cs,k)) :
    run0 table (26+4*j+12*k) (A j (markedWord true bs L)) =
      some (A (j+1) (markedWord false cs L)) := by
  obtain ⟨tail,ht,hu⟩ := inc_shape h
  unfold markedWord
  rw [ht,hu,enc_rep,enc_rep]
  simpa only [enc,digit,ite_true,Bool.false_eq_true,ite_false,List.append_assoc] using
    markedCarry j k (enc tail ++ L)

/-- For a fixed marker after the first digit, the extra charge is four times
    the deficit of the high digits. This counts every marker crossing exactly. -/
theorem markedFill_aux (d : Nat) (b : Bool) (bs : List Bool) (j : Nat) (L : List Bool)
    (hd : deficit (b::bs)=d) :
    ∃ t, run0 table t (A j (markedWord b bs L)) =
      some (A (j+d) (U ++ P ++ rep U bs.length ++ L)) ∧
      t+12*zeroes (b::bs) = F j d + 4*deficit bs := by
  induction d generalizing b bs j with
  | zero =>
    cases b
    · simp [deficit] at hd
    · have hbs : deficit bs=0 := by simp only [deficit,ite_true,Nat.zero_add] at hd; omega
      obtain ⟨he,hz⟩ := zero_data bs hbs
      exact ⟨0,by simp [run0,markedWord,digit,he],by simp [F,zeroes,hz,hbs]⟩
  | succ d ih =>
    cases b
    · have hnext : deficit (true::bs)=d := by
        simp only [deficit,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] at hd ⊢
        omega
      obtain ⟨t,hr,ht⟩ := ih true bs (j+1) hnext
      have h0 := markedLow j bs L
      have h1 := join0 h0 hr
      rw [show j+1+d=j+(d+1) by omega] at h1
      refine ⟨10+4*j+t,h1,?_⟩
      rw [F_succ]
      simp only [zeroes,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] at ht ⊢
      omega
    · cases e : inc bs with
      | none =>
        have hn := inc_none bs e
        simp [deficit,hn] at hd
      | some pair =>
        obtain ⟨cs,k⟩ := pair
        obtain ⟨hdd,hz,hl⟩ := inc_data e
        have hnext : deficit (false::cs)=d := by
          simp only [deficit,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] at hd ⊢
          omega
        obtain ⟨t,hr,ht⟩ := ih false cs (j+1) hnext
        have h0 := markedHigh j L e
        have h1 := join0 h0 hr
        rw [hl,show j+1+d=j+(d+1) by omega] at h1
        refine ⟨26+4*j+12*k+t,h1,?_⟩
        rw [F_succ]
        simp only [zeroes,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] at ht ⊢
        omega

theorem markedFill (b : Bool) (bs : List Bool) (j : Nat) (L : List Bool) :
    ∃ t, run0 table t (A j (markedWord b bs L)) =
      some (A (j+deficit (b::bs)) (U ++ P ++ rep U bs.length ++ L)) ∧
      t+12*zeroes (b::bs) = F j (deficit (b::bs)) + 4*deficit bs :=
  markedFill_aux (deficit (b::bs)) b bs j L rfl

#print axioms inc_data
#print axioms fill
#print axioms markedFill
end BB6.Agent48E4B2Index8Fill
