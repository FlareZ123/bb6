import PhaseAtlas
import SmallGatePhaseSource
namespace H023.Frontier

/-- All interface operations are instantiated by the original guarded
source paths. The arithmetic atlas has no unproved transition assumptions. -/
theorem source_phase_ops : PhaseOps := by
  constructor
  · intro F p m h i hi
    obtain ⟨t,ht⟩ := h
    exact ⟨_,ht.zero_block i hi⟩
  · intro F p h
    obtain ⟨t,ht⟩ := h
    exact ⟨_,ht.expand⟩
  · intro F p h ha hp
    obtain ⟨t,ht⟩ := ha
    exact ⟨_,ht.even_to_counter hp⟩
  · intro F p h ha
    obtain ⟨t,ht⟩ := ha
    exact ⟨_,ht.odd_to_counter⟩
  · intro F p m h i hi
    obtain ⟨t,ht⟩ := h
    exact ⟨_,by simpa only [Nat.add_sub_cancel] using ht.C_contact i hi⟩
  · intro F p m h i hi
    obtain ⟨t,ht⟩ := h
    exact ⟨_,by simpa only [show F+2*i+2-1=F+2*i+1 by omega] using ht.D_contact i hi⟩
  · intro F p h
    obtain ⟨t,ht⟩ := h
    exact ⟨_,by simpa only [show F+2-1=F+1 by omega] using ht.expand_A⟩
  · intro F p h
    obtain ⟨t,ht⟩ := h
    exact ⟨_,by simpa only [show F+4-1=F+3 by omega] using ht.expand_C⟩
  · intro F q m h
    obtain ⟨t,ht⟩ := h
    have hh := ht.zero_expand.four_to_two.internal_even
    exact ⟨_,by simpa only [show F+5+2=F+7 by omega,
      show 1+2+2*q+1=2*q+4 by omega,show 2*(1+2+2*q)+m+1=2*(2*q+4)+m-1 by omega] using hh⟩
  · intro F n h
    obtain ⟨t,ht⟩ := h
    exact ⟨_,At.small_finish (by simpa only [show 2*(8+n)+2-1=2*(8+n)+1 by omega] using ht)⟩
  · intro F z k pc m h hz hk hp hc
    obtain ⟨t,ht⟩ := h
    obtain ⟨u,hu⟩ := hc
    let b := z-5
    let a := k-1
    let p := pc-1
    have ht' : At F t (gate b a) (b+2*a+6) := by
      simpa only [gate,show b+5=z by dsimp [b]; omega,
        show a+1=k by dsimp [a]; omega,
        show b+2*a+6=2*k+z-1 by dsimp [a,b]; omega] using ht
    have hu' : FirstContact (b+1) u .D (cons true (cons false (unary p m))) := by
      rw [show b+1=z-3-1 by dsimp [b]; omega]
      rw [show pc=p+1 by dsimp [p]; omega] at hu
      exact hu
    obtain ⟨hr,_⟩ := ht'.gate_finish hu'
    refine ⟨_,?_⟩
    change RootAt (F+2) _ (unary (pc+k) m)
    have he : pair true false (a+1) (cons true (cons false (unary p m)))=unary (pc+k) m := by
      change pair true false (a+1) (pair true false (p+1) (rep true m zero))=
        pair true false (pc+k) (rep true m zero)
      rw [pair_append]
      congr 1 <;> dsimp [a,p] <;> omega
    rwa [he] at hr
  · intro F z k pc m h hz hk hc
    obtain ⟨t,ht⟩ := h
    obtain ⟨u,hu⟩ := hc
    let b := z-5
    let j := k-3
    have ht' : At F t (gate b (j+2)) (b+2*(j+2)+6) := by
      simpa only [gate,show b+5=z by dsimp [b]; omega,
        show j+2+1=k by dsimp [j]; omega,
        show b+2*(j+2)+6=2*k+z-1 by dsimp [b,j]; omega] using ht
    have hu' : FirstContact (b+1) u .C (cons false (unary pc m)) := by
      simpa only [show b+1=z-3-1 by dsimp [b]; omega] using hu
    have hh := ht'.gate_C hu'
    refine ⟨_,?_⟩
    simpa only [counter,unary,pair_append,show 2+pc=pc+2 by omega,j] using hh
  · intro F z k p h hz hk hc
    obtain ⟨t,ht⟩ := h
    obtain ⟨u,hu⟩ := hc
    let b := z-5
    let a := k-1
    have ht' : At F t (gate b a) (b+2*a+6) := by
      simpa only [gate,show b+5=z by dsimp [b]; omega,
        show a+1=k by dsimp [a]; omega,
        show b+2*a+6=2*k+z-1 by dsimp [a,b]; omega] using ht
    have hu' : FirstContact (b+1) u .A (rep true (2*p+5) zero) := by
      simpa only [show b+1=z-3-1 by dsimp [b]; omega] using hu
    exact ⟨_,by simpa only [show 2*p+2*a+8=2*p+2*k+6 by dsimp [a]; omega] using ht'.gate_A hu'⟩
  · intro F h p m hc hm
    obtain ⟨t,ht⟩ := hc
    exact ⟨_,ht.odd_counter_all hm⟩

theorem source_phase_atlas {N s W : Nat} (c : SmallPhaseNext.Context N s W)
    (hN : N=3^(s+2)) (h : ReachC (SmallPhaseNext.F0 N s W) (N-s-9) 1 5) :
    PhaseAtlas N s W :=
  build_phase_atlas source_phase_ops c hN h

#print axioms source_phase_ops
#print axioms source_phase_atlas
end H023.Frontier
