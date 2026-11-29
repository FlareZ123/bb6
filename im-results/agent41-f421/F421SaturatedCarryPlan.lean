import F421DrainPlan

namespace F421SaturatedCarryPlan
open F421DrainPlan (Row bit termStep lowStep)

/-- Rows are near-to-far. A spent row is a Q-only ghost, so all subsequent
    visits pass to the next farther row. -/
def visits (k : Nat) (c : Row) : Nat := min k c.p
def hits (k : Nat) (c : Row) : Nat := (visits k c + bit c)/2
def borrows (k : Nat) (c : Row) : Nat := k-hits k c
def update (k : Nat) (c : Row) : Row :=
  ⟨c.p-visits k c,c.q+hits k c,decide ((visits k c+bit c)%2=1)⟩

/-- A row may be exhausted only when its resulting marker is clear. -/
def safeRow (k : Nat) (c : Row) : Prop :=
  2≤c.q ∧ (c.mark=true → 1≤c.p) ∧ (c.p≤k → (c.p+bit c)%2=0)

def safe (k : Nat) : List Row → Prop
  | [] => k=0
  | c::cs => safeRow k c ∧ safe (borrows k c) cs

def finish (k : Nat) : List Row → List Row
  | [] => []
  | c::cs => update k c::finish (borrows k c) cs

def dec : List Row → List Row
  | [] => []
  | c::cs => if c.p=0 then c::dec cs
      else if c.mark then termStep c::cs else lowStep c::dec cs

theorem visits_succ (k p : Nat) (hk : 0<k) (hp : 0<p) :
    min k p = min (k-1) (p-1)+1 := by omega

theorem finish_zero (cs : List Row) : finish 0 cs=cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | mk p q e => cases e <;> simp [finish,update,borrows,hits,visits,bit,ih]

theorem term_update (k : Nat) (c : Row) (hk : 0<k) (hm : c.mark=true)
    (hs : safeRow k c) :
    safeRow (k-1) (termStep c) ∧
    borrows k c=borrows (k-1) (termStep c) ∧
    update k c=update (k-1) (termStep c) := by
  cases c with
  | mk p q e =>
    simp only at hm
    subst e
    have hp : 0<p := hs.2.1 rfl
    have hv := visits_succ k p hk hp
    simp only [safeRow,bit,termStep,borrows,hits,visits,update,ite_true,
      Bool.false_eq_true,ite_false,Nat.add_zero,false_implies,true_implies,
      Row.mk.injEq] at hs ⊢
    rw [hv]
    refine ⟨⟨by omega,trivial,by omega⟩,by omega,by omega,by omega,?_⟩
    have h : (min (k-1) (p-1)+1+1)%2 = min (k-1) (p-1)%2 := by omega
    rw [h]

theorem low_update (k : Nat) (c : Row) (hk : 0<k) (hp : 0<c.p)
    (hm : c.mark=false) (hs : safeRow k c) :
    2≤c.p ∧ 0<borrows k c ∧ safeRow (k-1) (lowStep c) ∧
    borrows k c=borrows (k-1) (lowStep c)+1 ∧
    update k c=update (k-1) (lowStep c) := by
  cases c with
  | mk p q e =>
    simp only at hm hp
    subst e
    have hv := visits_succ k p hk hp
    have hp0 : p≠0 := by omega
    simp only [safeRow,bit,lowStep,hp0,borrows,hits,visits,update,ite_true,
      Bool.false_eq_true,ite_false,Nat.add_zero,false_implies,true_implies,
      Row.mk.injEq] at hs ⊢
    rw [hv]
    refine ⟨by omega,by omega,⟨by omega,by omega,by omega⟩,by omega,
      by omega,by omega,?_⟩
    rfl

theorem ghost_update (k : Nat) (c : Row) (hk : 0<k) (hp : c.p=0)
    (hs : safeRow k c) :
    c.mark=false ∧ safeRow (k-1) c ∧ borrows k c=k ∧
    borrows (k-1) c=k-1 ∧ update k c=c ∧ update (k-1) c=c := by
  cases c with
  | mk p q e =>
    simp only at hp
    subst p
    have he : e=false := by
      cases e
      · rfl
      · have h := hs.2.1 rfl; simp at h
    subst e
    simp [safeRow,bit,borrows,hits,visits,update] at hs ⊢
    exact hs

/-- A safe decrement preserves the exact bounded endpoint even when a row
    is exhausted and becomes a Q ghost. -/
theorem dec_plan (k : Nat) (cs : List Row) (hk : 0<k) (hg : safe k cs) :
    safe (k-1) (dec cs) ∧ finish k cs=finish (k-1) (dec cs) := by
  induction cs generalizing k with
  | nil => simp [safe] at hg; omega
  | cons c cs ih =>
    rcases hg with ⟨hc,ht⟩
    by_cases hp : c.p=0
    · obtain ⟨_,hg',hb,hb',hu,hu'⟩ := ghost_update k c hk hp hc
      rw [hb] at ht
      obtain ⟨hs,he⟩ := ih k hk ht
      simp only [dec,hp,ite_true,safe,finish,hb,hb',hu,hu']
      exact ⟨⟨hg',hs⟩,by rw [he]⟩
    · by_cases hm : c.mark=true
      · obtain ⟨hs,hb,hu⟩ := term_update k c hk hm hc
        simp only [dec,hp,ite_false,hm,ite_true,safe,finish]
        exact ⟨⟨hs,by rw [←hb]; exact ht⟩,by rw [←hb,←hu]⟩
      · have hm' : c.mark=false := by cases h : c.mark <;> simp_all
        obtain ⟨_,hbpos,hs,hb,hu⟩ := low_update k c hk (by omega) hm' hc
        obtain ⟨hs',he⟩ := ih _ hbpos ht
        have hh : borrows k c-1=borrows (k-1) (lowStep c) := by omega
        rw [hh] at hs' he
        simp only [dec,hp,ite_false,hm',Bool.false_eq_true,safe,finish]
        exact ⟨⟨hs,hs'⟩,by rw [←hu,he]⟩

/-- Positive safe plans have a terminal mark. Lower rows are unmarked
    positive runs of length at least two, or transparent zero ghosts. -/
theorem split (k : Nat) (cs : List Row) (hk : 0<k) (hg : safe k cs) :
    ∃ ls c us, cs=ls++c::us ∧ c.mark=true ∧ 1≤c.p ∧
      (∀ x∈ls,x.mark=false ∧ (x.p=0 ∨ 2≤x.p) ∧ 2≤x.q) ∧
      dec cs=ls.map lowStep++termStep c::us := by
  induction cs generalizing k with
  | nil => simp [safe] at hg; omega
  | cons c cs ih =>
    rcases hg with ⟨hc,ht⟩
    by_cases hp : c.p=0
    · obtain ⟨hm,_,hb,_,_,_⟩ := ghost_update k c hk hp hc
      rw [hb] at ht
      obtain ⟨ls,d,us,he,hd,hdp,hl,hdc⟩ := ih k hk ht
      refine ⟨c::ls,d,us,by simp [he],hd,hdp,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨hm,Or.inl hp,hc.1⟩
        · exact hl x hx
      · simp [dec,hp,lowStep,hdc]
    · by_cases hm : c.mark=true
      · exact ⟨[],c,cs,rfl,hm,by omega,by simp,by simp [dec,hp,hm]⟩
      · have hm' : c.mark=false := by cases h : c.mark <;> simp_all
        obtain ⟨hp',hb,_,_,_⟩ := low_update k c hk (by omega) hm' hc
        obtain ⟨ls,d,us,he,hd,hdp,hl,hdc⟩ := ih _ hb ht
        refine ⟨c::ls,d,us,by simp [he],hd,hdp,?_,?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ⟨hm',Or.inr hp',hc.1⟩
          · exact hl x hx
        · simp [dec,hp,hm',hdc]

#print axioms dec_plan
#print axioms split
end F421SaturatedCarryPlan
