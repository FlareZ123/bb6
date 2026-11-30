import BoundedSilent
import FiveWindow

namespace Agent20.G16
open Agent27.G16

/-- All digits of a silent run, including both endpoints, are in [2,M]. -/
def BRun (M : Nat) (x : Nat) : List Signal → Nat → Prop
  | [], y => 2≤x ∧ x≤M ∧ y=x
  | e::es, y => 2≤x ∧ x≤M ∧ isCarry (ordinary x e).2=false ∧
      BRun M (ordinary x e).1 es y

theorem brun_start {M x y : Nat} {w : List Signal} (h : BRun M x w y) :
    2≤x ∧ x≤M := by
  cases w <;> exact ⟨h.1,h.2.1⟩

theorem brun_append (M x y : Nat) (u v : List Signal) :
    BRun M x (u++v) y ↔ ∃ z, BRun M x u z ∧ BRun M z v y := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append,BRun]
    constructor
    · intro h
      exact ⟨x, ⟨(brun_start h).1, (brun_start h).2, rfl⟩, h⟩
    · rintro ⟨z,⟨_,_,rfl⟩,h⟩
      exact h
  | cons e es ih =>
    simp only [List.cons_append,BRun,ih]
    constructor
    · rintro ⟨h1,h2,h3,z,h4,h5⟩
      exact ⟨z,⟨h1,h2,h3,h4⟩,h5⟩
    · rintro ⟨z,⟨h1,h2,h3,h4⟩,h5⟩
      exact ⟨h1,h2,h3,z,h4,h5⟩

def Graph (p : Prog) (x y : Nat) : Prop :=
  ∃ i≤p.last, x=p.x0+p.stride*i ∧ y=p.y0+i

def Exact (M : Nat) (w : List Signal) (p : Option Prog) : Prop :=
  ∀ x y, BRun M x w y ↔ match p with
    | none => False
    | some q => Graph q x y

theorem empty_exact (M : Nat) (hm : 2≤M) :
    Exact M [] (some ⟨2,2,1,M-2⟩) := by
  intro x y
  simp only [BRun,Graph]
  constructor
  · intro h
    exact ⟨x-2, by omega, by omega, by omega⟩
  · rintro ⟨i,hi,hx,hy⟩
    change i≤M-2 at hi
    simp at hx hy
    omega

theorem add_exact (M a : Nat) (hm : 2+a≤M) :
    Exact M [.add a] (some ⟨2,2+a,1,M-(2+a)⟩) := by
  intro x y
  change (2≤x ∧ x≤M ∧ false=false ∧ 2≤x+a ∧ x+a≤M ∧ y=x+a) ↔
    ∃ i≤M-(2+a), x=2+1*i ∧ y=2+a+i
  constructor
  · rintro ⟨hx,hxm,_,hy,hym,hxy⟩
    exact ⟨x-2,by omega,by omega,by omega⟩
  · rintro ⟨i,hi,hx,hy⟩
    exact ⟨by omega,by omega,rfl,by omega,by omega,by omega⟩

theorem add_empty (M a : Nat) (hm : M<2+a) :
    Exact M [.add a] none := by
  intro x y
  change (2≤x ∧ x≤M ∧ false=false ∧ 2≤x+a ∧ x+a≤M ∧ y=x+a) ↔ False
  constructor
  · rintro ⟨hx,hxm,_,hy,hym,hxy⟩
    omega
  · intro h
    exact h.elim

theorem quiet_exact (M : Nat) (hm : 2≤M) :
    Exact M [.quiet] (some ⟨2,2,1,M-2⟩) := by
  intro x y
  change (2≤x ∧ x≤M ∧ false=false ∧ 2≤x ∧ x≤M ∧ y=x) ↔
    ∃ i≤M-2, x=2+1*i ∧ y=2+i
  constructor
  · rintro ⟨hx,hxm,_,_,_,hxy⟩
    exact ⟨x-2,by omega,by omega,by omega⟩
  · rintro ⟨i,hi,hx,hy⟩
    exact ⟨by omega,by omega,rfl,by omega,by omega,by omega⟩

theorem brun_carry (M c x y : Nat) :
    BRun M x [.carry c] y ↔
      2≤x ∧ x≤M ∧ 2≤y ∧ y≤M ∧ 2*y=x+c+7 := by
  by_cases hx : 2≤x
  · by_cases he : (x+c-2)%2=0
    · simp [BRun,ordinary,he,isCarry]
      omega
    · simp [BRun,ordinary,he,isCarry]
      omega
  · simp [BRun,hx]

theorem carry_exact (M c x0 y0 k : Nat) (hx0 : 2≤x0) (hx1 : x0≤3)
    (hy0 : 2≤y0) (he : 2*y0=x0+c+7)
    (hxmax : x0+2*k≤M) (hymax : y0+k≤M)
    (hstop : M<x0+2*(k+1) ∨ M<y0+(k+1)) :
    Exact M [.carry c] (some ⟨x0,y0,2,k⟩) := by
  intro x y
  rw [brun_carry]
  change (2≤x ∧ x≤M ∧ 2≤y ∧ y≤M ∧ 2*y=x+c+7) ↔
    ∃ i≤k, x=x0+2*i ∧ y=y0+i
  constructor
  · rintro ⟨hx,hxm,hy,hym,hxy⟩
    exact ⟨y-y0,by omega,by omega,by omega⟩
  · rintro ⟨i,hi,rfl,rfl⟩
    omega

theorem carry_empty (M c x0 y0 : Nat) (hx0 : 2≤x0) (hx1 : x0≤3)
    (he : 2*y0=x0+c+7) (hstop : M<x0 ∨ M<y0) :
    Exact M [.carry c] none := by
  intro x y
  rw [brun_carry]
  change (2≤x ∧ x≤M ∧ 2≤y ∧ y≤M ∧ 2*y=x+c+7) ↔ False
  constructor
  · rintro ⟨hx,hxm,hy,hym,hxy⟩
    omega
  · intro h
    exact h.elim

theorem exact_singleton {M w p} (hp : Exact M w (some p)) (hk : p.last=0) :
    Exact M w (some ⟨p.x0,p.y0,1,0⟩) := by
  intro x y
  rw [hp x y]
  change Graph p x y ↔ Graph ⟨p.x0,p.y0,1,0⟩ x y
  constructor
  · rintro ⟨i,hi,hx,hy⟩
    have hz : i=0 := by omega
    subst i
    exact ⟨0,Nat.le_refl _,by simpa using hx,by simpa using hy⟩
  · rintro ⟨i,hi,hx,hy⟩
    change i≤0 at hi
    have hz : i=0 := by omega
    subst i
    exact ⟨0,by omega,by simpa using hx,by simpa using hy⟩

theorem match_indices (p q : Prog) (i0 j0 k i j : Nat)
    (he : p.y0+i0=q.x0+q.stride*j0)
    (hjmax : j0+k≤q.last)
    (hlo : j0=0 ∨ q.x0+q.stride*(j0-1)<p.y0)
    (hhi : j0+k=q.last ∨ p.y0+p.last<q.x0+q.stride*(j0+k+1))
    (hi : i≤p.last) (hj : j≤q.last)
    (hm : p.y0+i=q.x0+q.stride*j) :
    ∃ t≤k, j=j0+t ∧ i=i0+q.stride*t := by
  have hleft : j0≤j := by
    rcases hlo with hz|hh
    · omega
    · by_cases hn : j0≤j
      · exact hn
      · have hj' : j≤j0-1 := by omega
        have hm' := Nat.mul_le_mul_left q.stride hj'
        omega
  have hright : j≤j0+k := by
    rcases hhi with hz|hh
    · omega
    · by_cases hn : j≤j0+k
      · exact hn
      · have hj' : j0+k+1≤j := by omega
        have hm' := Nat.mul_le_mul_left q.stride hj'
        omega
  let t := j-j0
  have ht : j=j0+t := by dsimp [t]; omega
  refine ⟨t,by dsimp [t]; omega,ht,?_⟩
  rw [ht,Nat.mul_add] at hm
  omega

theorem exact_compose {M u v p q} (hp : Exact M u (some p)) (hq : Exact M v (some q))
    (i0 j0 k : Nat) (he : p.y0+i0=q.x0+q.stride*j0)
    (hi : i0+q.stride*k≤p.last) (hj : j0+k≤q.last)
    (hlo : j0=0 ∨ q.x0+q.stride*(j0-1)<p.y0)
    (hhi : j0+k=q.last ∨ p.y0+p.last<q.x0+q.stride*(j0+k+1)) :
    Exact M (u++v) (some ⟨p.x0+p.stride*i0,q.y0+j0,p.stride*q.stride,k⟩) := by
  intro x y
  rw [brun_append]
  change (∃ z, BRun M x u z ∧ BRun M z v y) ↔
    ∃ t≤k, x=(p.x0+p.stride*i0)+(p.stride*q.stride)*t ∧ y=q.y0+j0+t
  constructor
  · rintro ⟨z,hu,hv⟩
    obtain ⟨i,hi',hx,hz⟩ := (hp x z).mp hu
    obtain ⟨j,hj',hz',hy⟩ := (hq z y).mp hv
    obtain ⟨t,ht,htj,hti⟩ := match_indices p q i0 j0 k i j he hj hlo hhi hi' hj' (hz.symm.trans hz')
    refine ⟨t,ht,?_,?_⟩
    · rw [hx,hti,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]
    · rw [hy,htj,Nat.add_assoc]
  · rintro ⟨t,ht,hx,hy⟩
    let i := i0+q.stride*t
    let j := j0+t
    let z := p.y0+i
    have hit : i≤p.last := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q.stride ht) i0) hi
    have hjt : j≤q.last := by dsimp [j]; omega
    refine ⟨z,(hp x z).mpr ⟨i,hit,?_,rfl⟩,(hq z y).mpr ⟨j,hjt,?_,?_⟩⟩
    · rw [hx]
      dsimp [i]
      rw [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]
    · dsimp [z,i,j]
      rw [Nat.mul_add,←Nat.add_assoc,he,Nat.add_assoc]
    · simpa [j,Nat.add_assoc] using hy

theorem exact_compose_empty_left {M u v q} (hp : Exact M u none) (hq : Exact M v q) :
    Exact M (u++v) none := by
  intro x y
  rw [brun_append]
  constructor
  · rintro ⟨z,h,_⟩
    exact (hp x z).mp h
  · intro h
    exact False.elim h

theorem exact_compose_empty_right {M u v p} (hp : Exact M u p) (hq : Exact M v none) :
    Exact M (u++v) none := by
  intro x y
  rw [brun_append]
  constructor
  · rintro ⟨z,_,h⟩
    exact (hq z y).mp h
  · intro h
    exact False.elim h

theorem exact_compose_disjoint {M u v p q} (hp : Exact M u (some p)) (hq : Exact M v (some q))
    (j0 : Nat)
    (hlo : j0=0 ∨ q.x0+q.stride*(j0-1)<p.y0)
    (hhi : q.last<j0 ∨ p.y0+p.last<q.x0+q.stride*j0) :
    Exact M (u++v) none := by
  intro x y
  rw [brun_append]
  constructor
  · rintro ⟨z,hu,hv⟩
    obtain ⟨i,hi,hx,hz⟩ := (hp x z).mp hu
    obtain ⟨j,hj,hz',hy⟩ := (hq z y).mp hv
    have hm := hz.symm.trans hz'
    by_cases h : j<j0
    · rcases hlo with hzero|hh
      · omega
      · have hb : j≤j0-1 := by omega
        have hmul := Nat.mul_le_mul_left q.stride hb
        omega
    · rcases hhi with hlast|hh
      · omega
      · have hb : j0≤j := by omega
        have hmul := Nat.mul_le_mul_left q.stride hb
        omega
  · intro h
    exact False.elim h

theorem mass_half (x : Nat) (w : List Signal) (hx : 2≤x)
    (hc : w.any isCarry=true) :
    (runOrd x w).1≤x/2+wordMass w := by
  induction w generalizing x with
  | nil => simp at hc
  | cons e es ih =>
    cases e with
    | quiet =>
      have he : es.any isCarry=true := by simpa [List.any,isCarry] using hc
      simpa [runOrd,ordinary,wordMass,signalMass] using ih x hx he
    | add a =>
      have he : es.any isCarry=true := by simpa [List.any,isCarry] using hc
      have hb := ih (x+a) (by omega) he
      simp only [runOrd,ordinary,wordMass,signalMass]
      omega
    | carry c =>
      have ht := runOrd_mass (ordinary x (.carry c)).1 es (ordinary_ge_two x (.carry c) hx)
      have hh := carry_twice x c hx
      simp only [runOrd,wordMass,signalMass]
      omega

theorem brun_mass_cap (M x : Nat) (w : List Signal) (hx : 2≤x)
    (hbound : x+wordMass w≤M) (hf : CarryFree (runOrd x w).2) :
    BRun M x w (runOrd x w).1 := by
  induction w generalizing x with
  | nil => simp [BRun,runOrd,wordMass] at *; omega
  | cons e es ih =>
    have hh := ordinary_mass x e hx
    have hy := ordinary_ge_two x e hx
    have hhead : isCarry (ordinary x e).2=false := hf _ (by simp [runOrd])
    have htail : CarryFree (runOrd (ordinary x e).1 es).2 := by
      intro a ha
      apply hf
      simp [runOrd,ha]
    simp only [wordMass] at hbound
    have hb : (ordinary x e).1+wordMass es≤M := by omega
    simp only [BRun,runOrd]
    exact ⟨hx,by omega,hhead,ih _ hy hb htail⟩

/-- Any all-odd fixed response to a nonempty-carry period lies in the
    complete finite cap 3 * input flux, including every intermediate digit. -/
theorem fixed_mass_cap (x : Nat) (w : List Signal) (hx : 2≤x)
    (hc : w.any isCarry=true) (hfix : (runOrd x w).1=x)
    (hf : CarryFree (runOrd x w).2) :
    BRun (3*wordMass w) x w x := by
  have hh := mass_half x w hx hc
  rw [hfix] at hh
  have hb : x+wordMass w≤3*wordMass w := by omega
  simpa [hfix] using brun_mass_cap _ x w hx hb hf

theorem exact_no_fixed_trap {w : List Signal} {p : Option Prog}
    (hc : w.any isCarry=true) (he : Exact (3*wordMass w) w p)
    (hn : ∀ x, ¬ (match p with | none => False | some q => Graph q x x)) :
    ∀ x, 2≤x → (runOrd x w).1=x → ¬ CarryFree (runOrd x w).2 := by
  intro x hx hfix hf
  exact hn x ((he x x).mp (fixed_mass_cap x w hx hc hfix hf))

end Agent20.G16

#print axioms Agent20.G16.brun_append
#print axioms Agent20.G16.empty_exact
#print axioms Agent20.G16.quiet_exact
#print axioms Agent20.G16.add_exact
#print axioms Agent20.G16.add_empty
#print axioms Agent20.G16.carry_exact
#print axioms Agent20.G16.carry_empty
#print axioms Agent20.G16.exact_singleton
#print axioms Agent20.G16.exact_compose
#print axioms Agent20.G16.exact_compose_disjoint
#print axioms Agent20.G16.exact_no_fixed_trap
