import G16MassWords

namespace G16FiniteEvenJump
open G16MassWords

/-- The previous output mass is p=x+2 (p=2 for a virgin state).
For an all-even block each incoming group produces exactly one output. -/
inductive EvenMap : Nat → List Nat → List Nat → Prop
  | nil (p : Nat) : EvenMap p [] []
  | cons {p u v : Nat} {us vs : List Nat}
      (he : 2*v=p+u) (ht : EvenMap v us vs) :
      EvenMap p (u::us) (v::vs)

theorem EvenMap.length_eq {p : Nat} {us vs : List Nat}
    (h : EvenMap p us vs) : us.length=vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem output_length_le (x a : Nat) (us : List Nat) :
    (run x a us).2.2.length≤us.length := by
  induction us generalizing x a with
  | nil => simp [run]
  | cons u us ih =>
    rcases hs : step x u with ⟨y,e,m⟩
    cases e
    · have h := ih y 0
      rcases hr : run y 0 us with ⟨z,b,vs⟩
      rw [hr] at h
      simpa [run,hs,hr] using Nat.succ_le_succ h
    · have h := ih y (a+m)
      simpa [run,hs] using Nat.le_trans h (Nat.le_succ us.length)

theorem EvenMap.run_eq {p : Nat} {us vs : List Nat}
    (h : EvenMap p us vs) (hp : 2≤p) (hu : ∀u∈us,5≤u) :
    (run (p-2) 0 us).2.2=vs := by
  induction h with
  | nil => rfl
  | @cons p u v us vs he ht ih =>
    have h5 := hu u (by simp)
    have h2 : 2≤v := by omega
    have hpar : (p-2+u)%2=0 := by omega
    have hs : step (p-2) u=(v-2,false,v) := by
      rw [even_step (p-2) u h5 hpar]
      have h : (p-2+u-2)/2=v-2 := by omega
      rw [h]
      have h' : v-2+2=v := by omega
      rw [h']
    have hh := ih h2 (fun u hu' => hu u (by simp [hu']))
    rcases hr : run (v-2) 0 us with ⟨z,b,ws⟩
    rw [hr] at hh
    simp only at hh
    simp [run,hs,hr,hh]

theorem evenMap_of_length_eq (x : Nat) (us : List Nat)
    (hu : ∀u∈us,5≤u)
    (hl : (run x 0 us).2.2.length=us.length) :
    EvenMap (x+2) us (run x 0 us).2.2 := by
  induction us generalizing x with
  | nil => exact EvenMap.nil _
  | cons u us ih =>
    have h5 := hu u (by simp)
    have ht : ∀v∈us,5≤v := fun v hv => hu v (by simp [hv])
    rcases hs : step x u with ⟨y,e,m⟩
    cases e
    · rcases hr : run y 0 us with ⟨z,b,vs⟩
      have hlen : vs.length=us.length := by
        simpa [run,hs,hr] using hl
      have htail := ih y ht (by simpa [hr] using hlen)
      rw [hr] at htail
      have hpar : (x+u)%2=0 := by
        by_cases he : (x+u)%2=0
        · exact he
        · have hodd : (x+u)%2=1 := by omega
          have h := odd_step x u h5 hodd
          rw [hs] at h
          simp at h
      have he := even_step x u h5 hpar
      rw [hs] at he
      have hy : y=(x+u-2)/2 := congrArg Prod.fst he
      have hm : m=(x+u-2)/2+2 := congrArg (fun t => t.2.2) he
      have heq : 2*m=x+2+u := by omega
      have hm' : m=y+2 := by omega
      have htail' : EvenMap m us vs := by simpa [hm'] using htail
      simpa [run,hs,hr] using EvenMap.cons heq htail'
    · have he := output_length_le y m us
      have heq : (run y m us).2.2.length=us.length+1 := by
        simpa [run,hs] using hl
      omega

/-- Exact whole-word test: unchanged cardinality is equivalent to an
integer solution of the triangular equations, not just a sufficient test. -/
theorem all_even_iff (us vs : List Nat) (hu : ∀u∈us,5≤u) :
    EvenMap 2 us vs ↔
      (run 0 0 us).2.2=vs ∧ us.length=vs.length := by
  constructor
  · intro h
    exact ⟨h.run_eq (by decide) hu,h.length_eq⟩
  · rintro ⟨hr,hl⟩
    have h := evenMap_of_length_eq 0 us hu (by rw [hr]; exact hl.symm)
    simpa [hr] using h

/-- The first two centered output coordinates determine their unique
all-even predecessor via the integer matrix 2I-S. The remaining prefix
is irrelevant to these two identities. -/
theorem inverse_pair {u v a b : Nat} {us vs : List Nat}
    (h : EvenMap 2 (u::v::us) (a::b::vs)) :
    (u:Int)-2=2*((a:Int)-2) ∧
      (v:Int)-2=2*((b:Int)-2)-((a:Int)-2) := by
  cases h with
  | cons h1 ht =>
    cases ht with
    | cons h2 _ => omega

#print axioms output_length_le
#print axioms all_even_iff
#print axioms inverse_pair
end G16FiniteEvenJump
