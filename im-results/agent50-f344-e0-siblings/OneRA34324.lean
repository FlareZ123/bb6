import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneRA34324
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none


def ones (n : Nat) : List Bool := List.replicate n true
def zeros (n : Nat) : List Bool := List.replicate n false

def rwrd : List Nat → List Bool
  | [] => []
  | r::[] => ones r
  | r::s::ss => ones r ++ false::rwrd (s::ss)

def lwrd : List Nat → List Bool → List Bool
  | [], L => L
  | g::gs,L => (true::zeros g) ++ lwrd gs L

theorem lwrd_append (xs ys : List Nat) (L : List Bool) :
    lwrd (xs++ys) L = lwrd xs (lwrd ys L) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,lwrd,ih]

def E (G : List Nat) (r : Nat) (T : List Nat) : Z0 :=
  ⟨4,lwrd G [true],rwrd (r::T)⟩

def Scan (T : List Nat) : Prop := ∀ r ∈ T, r=2 ∨ r=4 ∨ r=8

theorem scanA (rs : List Nat) (h : Scan rs) (L : List Bool) :
    ∃ k, run0 table k ⟨0,true::L,rwrd rs⟩ = some ⟨4,lwrd rs.reverse L,[true,true]⟩ := by
  induction rs generalizing L with
  | nil => exact ⟨3,rfl⟩
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht : Scan rs := by intro n hn; exact h n (by simp [hn])
    have H : ∃ k, run0 table k ⟨0,true::L,rwrd (r::rs)⟩ =
        some ⟨0,true::true::(zeros r ++ L),rwrd rs⟩ := by
      rcases hr with h2 | h4 | h8
      · subst r; cases rs <;> exact ⟨7,rfl⟩
      · subst r; cases rs <;> exact ⟨13,rfl⟩
      · subst r; cases rs <;> exact ⟨25,rfl⟩
    obtain ⟨k,hk⟩ := H
    obtain ⟨j,hj⟩ := ih ht (true::zeros r++L)
    refine ⟨k+j,?_⟩
    simpa only [List.reverse_cons,lwrd_append,lwrd] using join0 hk hj

theorem scanBlank (rs : List Nat) (hr : Scan rs) (hne : rs ≠ []) :
    ∃ k, 0<k ∧ run0 table k ⟨4,[],rwrd (2::rs)⟩ = some (E (rs.reverse++[1]) 2 []) := by
  have H : run0 table 5 ⟨4,[],rwrd (2::rs)⟩ = some ⟨0,[true,true,false,true],rwrd rs⟩ := by
    cases rs with
    | nil => contradiction
    | cons r rs => rfl
  obtain ⟨j,hj⟩ := scanA rs hr [true,false,true]
  refine ⟨5+j,by omega,?_⟩
  have he : E (rs.reverse++[1]) 2 [] = ⟨4,lwrd rs.reverse [true,false,true],[true,true]⟩ := by
    simp only [E,lwrd_append,lwrd,rwrd,zeros,ones]
    rfl
  rw [he]
  exact join0 H hj

theorem scanZeros (z : Nat) (G rs : List Nat) (hr : Scan rs) (hne : rs ≠ []) :
    ∃ k, 0<k ∧ run0 table k ⟨4,zeros (z+2)++lwrd G [true],rwrd (2::rs)⟩ =
      some (E (rs.reverse++[1,z+1]++G) 2 []) := by
  have H : run0 table 5 ⟨4,zeros (z+2)++lwrd G [true],rwrd (2::rs)⟩ =
      some ⟨0,[true,true,false,true]++zeros (z+1)++lwrd G [true],rwrd rs⟩ := by
    cases rs with
    | nil => contradiction
    | cons r rs => rfl
  obtain ⟨j,hj⟩ := scanA rs hr ([true,false,true]++zeros (z+1)++lwrd G [true])
  refine ⟨5+j,by omega,?_⟩
  have he : E (rs.reverse++[1,z+1]++G) 2 [] =
      ⟨4,lwrd rs.reverse ([true,false,true]++zeros (z+1)++lwrd G [true]),[true,true]⟩ := by
    simp only [E,lwrd_append,lwrd,rwrd,zeros,ones,List.append_assoc]
    rfl
  rw [he]
  exact join0 H hj

inductive Bin : List Nat → Prop
  | nil : Bin []
  | two {xs} : Bin xs → Bin (2::xs)
  | eight {xs} : Bin xs → Bin (8::xs)

inductive Good : Nat → List Nat → Prop
  | nil : Good 2 []
  | one : Good 2 [1]
  | fourOne : Good 2 [4,1]
  | triple : Good 2 [1,1,1]
  | two {gs} : Good 2 gs → Good 2 (2::gs)
  | eight {gs} : Good 2 gs → Good 2 (8::gs)
  | oneFive {gs} : Good 2 gs → Good 2 (1::5::gs)
  | fourOneTwo {gs} : Good 2 gs → Good 2 (4::1::2::gs)
  | tripleTwo {gs} : Good 2 gs → Good 2 (1::1::1::2::gs)
  | fourNil : Good 4 []
  | fourFive {gs} : Good 2 gs → Good 4 (5::gs)
  | fourTwoOnes : Good 4 [1,1]
  | fourTwoOnesTwo {gs} : Good 2 gs → Good 4 (1::1::2::gs)
  | sixOne : Good 6 [1]
  | sixOneTwo {gs} : Good 2 gs → Good 6 (1::2::gs)
  | eightNil : Good 8 []
  | eightTwo {gs} : Good 2 gs → Good 8 (2::gs)

theorem binScan {T : List Nat} (h : Bin T) : Scan T := by
  induction h with
  | nil => simp [Scan]
  | two h ih => intro n hn; simp only [List.mem_cons] at hn; rcases hn with rfl | hn; exact Or.inl rfl; exact ih n hn
  | eight h ih => intro n hn; simp only [List.mem_cons] at hn; rcases hn with rfl | hn; exact Or.inr (Or.inr rfl); exact ih n hn

theorem scanCons {T : List Nat} (h : Bin T) {r : Nat} (hr : r=2 ∨ r=4 ∨ r=8) : Scan (r::T) := by
  intro n hn; simp only [List.mem_cons] at hn
  rcases hn with rfl | hn
  · exact hr
  · exact binScan h n hn

theorem reverseGood {T G : List Nat} (h : Bin T) (hg : Good 2 G) : Good 2 (T.reverse++G) := by
  induction h generalizing G with
  | nil => exact hg
  | two h ih => simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (Good.two hg)
  | eight h ih => simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (Good.eight hg)

def Safe (z : Z0) : Prop := ∃ r G T, Good r G ∧ Bin T ∧ z=E G r T

theorem safeE {r G T} (hg : Good r G) (ht : Bin T) : Safe (E G r T) :=
  ⟨r,G,T,hg,ht,rfl⟩

theorem oneStep (r : Nat) (G T : List Nat) (hr : r=2 ∨ r=4 ∨ r=6) :
    run0 table 6 (E (1::G) r T) = some (E G (r+2) T) := by
  rcases hr with h | h | h <;> subst r <;> cases T <;> cases G <;> rfl

theorem twoStep (r : Nat) (G T : List Nat) (hr : r=2 ∨ r=8) :
    run0 table 3 (E (2::G) r T) = some (E G 2 (r::T)) := by
  rcases hr with h | h <;> subst r <;> cases T <;> rfl

theorem blankStep (r : Nat) (T : List Nat) (hr : r=2 ∨ r=4 ∨ r=8) (ht : Bin T) :
    ∃ k, 0<k ∧ run0 table k (E [] r T) = some (E ((r::T).reverse++[1]) 2 []) := by
  have H : run0 table 3 (E [] r T) = some ⟨4,[],rwrd (2::r::T)⟩ := by
    rcases hr with h | h | h <;> subst r <;> cases T <;> rfl
  obtain ⟨k,hk,hz⟩ := scanBlank (r::T) (scanCons ht hr) (by simp)
  exact ⟨3+k,by omega,join0 H hz⟩

theorem largeStep (g r : Nat) (G T : List Nat) (hg : g=4 ∨ g=5 ∨ g=8)
    (hr : r=2 ∨ r=4 ∨ r=8) (ht : Bin T) :
    ∃ k, 0<k ∧ run0 table k (E (g::G) r T) =
      some (E ((r::T).reverse++[1,g-3]++G) 2 []) := by
  have H : run0 table 3 (E (g::G) r T) = some ⟨4,zeros (g-2)++lwrd G [true],rwrd (2::r::T)⟩ := by
    rcases hg with h | h | h <;> subst g <;> rcases hr with h | h | h <;> subst r <;> cases T <;> rfl
  have he : g-2=(g-4)+2 := by omega
  rw [he] at H
  obtain ⟨k,hk,hz⟩ := scanZeros (g-4) G (r::T) (scanCons ht hr) (by simp)
  have he' : g-4+1=g-3 := by omega
  rw [he'] at hz
  exact ⟨3+k,by omega,join0 H hz⟩

theorem progress (z : Z0) (hs : Safe z) :
    ∃ k z', 0<k ∧ run0 table k z = some z' ∧ Safe z' := by
  obtain ⟨r,G,T,hg,ht,rfl⟩ := hs
  cases hg with
  | nil =>
    obtain ⟨k,hk,hz⟩ := blankStep 2 T (by decide) ht
    refine ⟨k,_,hk,hz,safeE ?_ Bin.nil⟩
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.reduceSub] using reverseGood ht (Good.two Good.one)
  | one =>
    exact ⟨6,_,by decide,oneStep 2 [] T (by decide),safeE Good.fourNil ht⟩
  | fourOne =>
    obtain ⟨k,hk,hz⟩ := largeStep 4 2 [1] T (by decide) (by decide) ht
    refine ⟨k,_,hk,hz,safeE ?_ Bin.nil⟩
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.reduceSub] using reverseGood ht (Good.two Good.triple)
  | triple =>
    exact ⟨6,_,by decide,oneStep 2 [1,1] T (by decide),safeE Good.fourTwoOnes ht⟩
  | two hg =>
    exact ⟨3,_,by decide,twoStep 2 _ T (by decide),safeE hg (Bin.two ht)⟩
  | eight hg =>
    obtain ⟨k,hk,hz⟩ := largeStep 8 2 _ T (by decide) (by decide) ht
    refine ⟨k,_,hk,hz,safeE ?_ Bin.nil⟩
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.reduceSub] using reverseGood ht (Good.two (Good.oneFive hg))
  | oneFive hg =>
    exact ⟨6,_,by decide,oneStep 2 _ T (by decide),safeE (Good.fourFive hg) ht⟩
  | fourOneTwo hg =>
    obtain ⟨k,hk,hz⟩ := largeStep 4 2 _ T (by decide) (by decide) ht
    refine ⟨k,_,hk,hz,safeE ?_ Bin.nil⟩
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.reduceSub] using reverseGood ht (Good.two (Good.tripleTwo hg))
  | tripleTwo hg =>
    exact ⟨6,_,by decide,oneStep 2 _ T (by decide),safeE (Good.fourTwoOnesTwo hg) ht⟩
  | fourNil =>
    obtain ⟨k,hk,hz⟩ := blankStep 4 T (by decide) ht
    refine ⟨k,_,hk,hz,safeE ?_ Bin.nil⟩
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.reduceSub] using reverseGood ht Good.fourOne
  | fourFive hg =>
    obtain ⟨k,hk,hz⟩ := largeStep 5 4 _ T (by decide) (by decide) ht
    refine ⟨k,_,hk,hz,safeE ?_ Bin.nil⟩
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.reduceSub] using reverseGood ht (Good.fourOneTwo hg)
  | fourTwoOnes =>
    exact ⟨6,_,by decide,oneStep 4 _ T (by decide),safeE Good.sixOne ht⟩
  | fourTwoOnesTwo hg =>
    exact ⟨6,_,by decide,oneStep 4 _ T (by decide),safeE (Good.sixOneTwo hg) ht⟩
  | sixOne =>
    exact ⟨6,_,by decide,oneStep 6 _ T (by decide),safeE Good.eightNil ht⟩
  | sixOneTwo hg =>
    exact ⟨6,_,by decide,oneStep 6 _ T (by decide),safeE (Good.eightTwo hg) ht⟩
  | eightNil =>
    obtain ⟨k,hk,hz⟩ := blankStep 8 T (by decide) ht
    refine ⟨k,_,hk,hz,safeE ?_ Bin.nil⟩
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.reduceSub] using reverseGood ht (Good.eight Good.one)
  | eightTwo hg =>
    exact ⟨3,_,by decide,twoStep 8 _ T (by decide),safeE hg (Bin.eight ht)⟩

theorem first : run0 table 22 ⟨0,[],[]⟩ = some ⟨4,[],rwrd [2,4]⟩ := by decide
theorem entry : ∃ k, run0 table k ⟨0,[],[]⟩ = some (E [4,1] 2 []) := by
  obtain ⟨k,_,hk⟩ := scanBlank [4] (by intro n hn; simp at hn; subst n; decide) (by decide)
  exact ⟨22+k,join0 first hk⟩

noncomputable def next (z : Subtype Safe) : Nat × Subtype Safe :=
  let p := Classical.choose (progress z.val z.property)
  let h := Classical.choose_spec (progress z.val z.property)
  (p,⟨Classical.choose h,(Classical.choose_spec h).2.2⟩)

theorem next_spec (z : Subtype Safe) :
    0 < (next z).1 ∧ run0 table (next z).1 z.val = some (next z).2.val := by
  unfold next
  exact ⟨(Classical.choose_spec (Classical.choose_spec (progress z.val z.property))).1,
    (Classical.choose_spec (Classical.choose_spec (progress z.val z.property))).2.1⟩

noncomputable def fam : Nat → Subtype Safe
  | 0 => ⟨E [4,1] 2 [],safeE Good.fourOne Bin.nil⟩
  | n+1 => (next (fam n)).2

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  obtain ⟨k,hk⟩ := entry
  exact never_of_growth table (fun n => (fam n).val) k (fun n => (next (fam n)).1)
    hk (fun n => (next_spec (fam n)).1) (fun n => (next_spec (fam n)).2) m hm
#print axioms progress
#print axioms never
end BB6.Agent50OneRA34324
