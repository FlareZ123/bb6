import GuardIntervalSearch
import WordAffineSource
namespace BB6.Agent2F321WordAffine

theorem guarded_to_int {w a d A D} (hs : Guarded w a d A D) :
    IntGuarded w ((a:Int)+2,(d:Int)+3) := by
  induction hs with
  | nil => trivial
  | @high w a d A D hg hs ih =>
    refine ⟨?_,?_⟩
    · simp [GuardOK]; omega
    · have he : step .high ((a:Int)+2,(d:Int)+3)=
          (((a-d-2:Nat):Int)+2,((2*d+3:Nat):Int)+3) := by
        simp only [step]
        congr 1 <;> omega
      rw [he]
      exact ih
  | @far w a d A D hg hs ih =>
    refine ⟨?_,?_⟩
    · simp [GuardOK]; omega
    · have he : step .far ((a:Int)+2,(d:Int)+3)=
          (((4*a+6:Nat):Int)+2,((d-3*a:Nat):Int)+3) := by
        simp only [step]
        congr 1 <;> omega
      rw [he]
      exact ih

theorem int_to_guarded (w : List Letter) (a d : Nat)
    (hg : IntGuarded w ((a:Int)+2,(d:Int)+3)) :
    ∃ A D, Guarded w a d A D := by
  induction w generalizing a d with
  | nil => exact ⟨a,d,.nil a d⟩
  | cons l w ih =>
    cases l
    · have h : d+2≤a := by
        have h' := hg.1
        simp [GuardOK] at h'
        omega
      have he : step .high ((a:Int)+2,(d:Int)+3)=
          (((a-d-2:Nat):Int)+2,((2*d+3:Nat):Int)+3) := by
        simp only [step]
        congr 1 <;> omega
      have ht := hg.2
      rw [he] at ht
      obtain ⟨A,D,hs⟩ := ih _ _ ht
      exact ⟨A,D,.high h hs⟩
    · have h : 3*a+3≤d := by
        have h' := hg.1
        simp [GuardOK] at h'
        omega
      have he : step .far ((a:Int)+2,(d:Int)+3)=
          (((4*a+6:Nat):Int)+2,((d-3*a:Nat):Int)+3) := by
        simp only [step]
        congr 1 <;> omega
      have ht := hg.2
      rw [he] at ht
      obtain ⟨A,D,hs⟩ := ih _ _ ht
      exact ⟨A,D,.far h hs⟩

/-- Exact, not merely necessary, guard interval for the unchanged
source H/F word semantics. -/
theorem source_bounds_iff (w : List Letter) (a d : Nat) (I : Interval) :
    (guardBounds ((d:Int)+3) w initial I).Contains ((a:Int)+(d:Int)+5) ↔
      I.Contains ((a:Int)+(d:Int)+5) ∧ ∃ A D, Guarded w a d A D := by
  rw [initial_bounds_iff]
  have he : (a:Int)+(d:Int)+5-((d:Int)+3)=(a:Int)+2 := by omega
  rw [he]
  constructor
  · intro ⟨hI,hg⟩
    exact ⟨hI,int_to_guarded w a d hg⟩
  · intro ⟨hI,A,D,hg⟩
    exact ⟨hI,guarded_to_int hg⟩

theorem source_noLong {w : List Letter} {a d A D n : Nat} {I : Interval} {M rho : Int}
    (hs : Guarded w a d A D)
    (hm : 0<M) (hI : I.Contains ((a:Int)+(d:Int)+5))
    (hr : ((a:Int)+(d:Int)+5)%M=rho%M)
    (hc : noLong ((d:Int)+3) M rho n initial I=true) :
    w.length<n := by
  apply noLong_bound hm hc hI hr
  have he : (a:Int)+(d:Int)+5-((d:Int)+3)=(a:Int)+2 := by omega
  rw [he]
  exact guarded_to_int hs

#print axioms source_bounds_iff
#print axioms source_noLong
end BB6.Agent2F321WordAffine
