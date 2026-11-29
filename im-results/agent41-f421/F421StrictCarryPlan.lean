import F421DrainPlan

namespace F421StrictCarryPlan
open F421DrainPlan

/-- Number of visits whose terminal bit was set. Rows here are near-to-far. -/
def hits (k : Nat) (c : Row) : Nat := (k+bit c)/2

def borrows (k : Nat) (c : Row) : Nat := k-hits k c

def update (k : Nat) (c : Row) : Row :=
  ⟨c.p-k,c.q+hits k c,decide ((k+bit c)%2=1)⟩

/-- A strict truncated carry never deletes a row and never underflows the
    higher-bit counter. The local budget is the exact number of visits. -/
def good (k : Nat) : List Row → Prop
  | [] => k=0
  | c::cs => k<c.p ∧ 2≤c.q ∧ good (borrows k c) cs

def finish (k : Nat) : List Row → List Row
  | [] => []
  | c::cs => update k c::finish (borrows k c) cs

def dec : List Row → List Row
  | [] => []
  | c::cs => if c.mark then termStep c::cs else lowStep c::dec cs

theorem hits_le (k : Nat) (c : Row) : hits k c≤k := by
  cases c with
  | mk p q e => cases e <;> simp [hits,bit] <;> omega

theorem finish_zero (cs : List Row) : finish 0 cs=cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | mk p q e => cases e <;> simp [finish,update,borrows,hits,bit,ih]

theorem term_update (k : Nat) (c : Row) (hk : 0<k) (hm : c.mark=true) :
    borrows k c=borrows (k-1) (termStep c) ∧ update k c=update (k-1) (termStep c) := by
  cases c with
  | mk p q e =>
    simp only at hm
    subst e
    simp only [borrows,hits,update,termStep,bit,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero,Row.mk.injEq]
    refine ⟨by omega,by omega,by omega,?_⟩
    have he : (k+1)%2=(k-1)%2 := by omega
    rw [he]

theorem low_update (k : Nat) (c : Row) (hk : 0<k) (hp : k<c.p) (hm : c.mark=false) :
    borrows k c=borrows (k-1) (lowStep c)+1 ∧ update k c=update (k-1) (lowStep c) := by
  cases c with
  | mk p q e =>
    simp only at hm
    subst e
    change k<p at hp
    have hp0 : p≠0 := by omega
    simp only [borrows,hits,update,lowStep,hp0,ite_false,bit,Bool.false_eq_true,ite_true,Nat.add_zero,Row.mk.injEq]
    refine ⟨by omega,by omega,by omega,?_⟩
    have he : k%2=(k-1+1)%2 := by omega
    rw [he]

/-- Each safe decrement preserves the entire truncated endpoint and reduces
    the certified remaining number of principal macros by one. -/
theorem dec_plan (k : Nat) (cs : List Row) (hk : 0<k) (hg : good k cs) :
    good (k-1) (dec cs) ∧ finish k cs=finish (k-1) (dec cs) := by
  induction cs generalizing k with
  | nil => simp [good] at hg; omega
  | cons c cs ih =>
    rcases hg with ⟨hp,hq,ht⟩
    by_cases hm : c.mark=true
    · have h:=term_update k c hk hm
      simp only [dec,hm,ite_true,good,finish]
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · simp [termStep]; omega
      · simp [termStep]; omega
      · rw [←h.1]; exact ht
      · rw [←h.1,←h.2]
    · have hm' : c.mark=false := by cases h : c.mark <;> simp_all
      have h:=low_update k c hk hp hm'
      have hk' : 0<borrows k c := by omega
      obtain ⟨hg',he⟩:=ih (borrows k c) hk' ht
      have hb : borrows k c-1=borrows (k-1) (lowStep c) := by omega
      rw [hb] at hg' he
      have hp0 : c.p≠0 := by omega
      simp only [dec,hm',Bool.false_eq_true,ite_false,good,finish]
      refine ⟨⟨?_,?_,hg'⟩,?_⟩
      · simp [lowStep,hp0]; omega
      · simp [lowStep,hp0]; omega
      · rw [←h.2,he]

/-- A positive strict plan necessarily has a terminal marked row. All
    lower unmarked rows, as well as the marked row, have positive P budget. -/
theorem split (k : Nat) (cs : List Row) (hk : 0<k) (hg : good k cs) :
    ∃ ls c us, cs=ls++c::us ∧ c.mark=true ∧ 1≤c.p ∧
      (∀ x∈ls,x.mark=false ∧ 2≤x.p ∧ 2≤x.q) ∧
      dec cs=ls.map lowStep++termStep c::us := by
  induction cs generalizing k with
  | nil => simp [good] at hg; omega
  | cons c cs ih =>
    rcases hg with ⟨hp,hq,ht⟩
    by_cases hm : c.mark=true
    · exact ⟨[],c,cs,rfl,hm,by omega,by simp,by simp [dec,hm]⟩
    · have hm' : c.mark=false := by cases h : c.mark <;> simp_all
      have h:=low_update k c hk hp hm'
      have hk' : 0<borrows k c := by omega
      obtain ⟨ls,d,us,he,hd,hp',hl,hdec⟩:=ih _ hk' ht
      refine ⟨c::ls,d,us,by simp [he],hd,hp',?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨hm',by omega,hq⟩
        · exact hl x hx
      · simp [dec,hm',hdec]

#print axioms dec_plan
#print axioms split
end F421StrictCarryPlan
