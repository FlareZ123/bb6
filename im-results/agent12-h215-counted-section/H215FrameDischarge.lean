import H215DoubleContraction
namespace H215
attribute [local irreducible] run
set_option maxHeartbeats 1000000

/-- Absorb an arbitrary contiguous stack of triples in a single sweep. -/
theorem absorb_triples (k r z : Nat) (l w : Tape) :
    run (14*((r+z)/2))
      (A0 (pre [true,true] (P k l)) (cons true (Z r (Z z w)))) =
    some (A0 (pre [true,true] (P (k+3*((r+z)/2)) l))
      (cons true (Z ((r+z)%2) w))) := by
  let a := (r+z)/2
  let s := (r+z)%2
  have ha : r+z=2*a+s := by dsimp [a,s]; omega
  have hZ : Z r (Z z w)=Z (2*a) (Z s w) := by
    rw [show Z r (Z z w)=Z (r+z) w from rep_add [true,false,true] r z w,
      show Z (2*a) (Z s w)=Z (2*a+s) w from rep_add [true,false,true] (2*a) s w,ha]
  rw [hZ,z_align]
  exact a_sweep k a l (cons true (Z s w))

/-- Absorption acts uniformly on all three output payload grammars,
    including the previously obstructing longer marked tail. -/
theorem suffix_absorb {z mass : Nat} {w : Tape} {c : Config}
    (h : SuffixOutcome (Z z w) mass c) :
    ∃ n e, run n c=some e ∧ SuffixOutcome w (mass+3*z) e := by
  cases h with
  | terminal k j r tag hk hr ht hj hm =>
    refine ⟨_,_,absorb_triples k r z (Ones j (terminalTail tag)) w,.terminal _ j _ tag (by omega) (by omega) ht hj ?_⟩
    omega
  | pair k j r tag hk hr ht hm =>
    refine ⟨_,_,absorb_triples k r z (Ones j (pairSuffix tag)) w,.pair _ j _ tag (by omega) (by omega) ht ?_⟩
    omega
  | extended k r hk hr hm =>
    refine ⟨_,_,absorb_triples k r z (ZZ (Ones 4 (P 6 markTail))) w,.extended _ _ (by omega) (by omega) ?_⟩
    omega

theorem payload_frame_plain (b u z tag : Nat) (hb : 7≤b)
    (ht : tag≤2) (hu : tag=2 → u=0) :
    ∃ n c, 0<n ∧ run n (payloadFrame b u z 0 tag)=some c ∧
      SuffixOutcome blank (2*b+u+terminalSize tag-2+3*z) c := by
  obtain ⟨n,d,hn,h₁,ho⟩ := terminal_zero_scan_total b u tag hb ht hu (Z z blank)
  obtain ⟨m,c,h₂,hc⟩ := suffix_absorb ho
  exact ⟨n+m,c,by omega,chain h₁ h₂,hc⟩

/-- General marked frame elimination: either a scan on a preserved payload
    or a fresh defect before that payload. This is not a closure claim. -/
inductive GeneralFrameCut (mass : Nat) : Config → Prop
  | scan (l : Tape) (m z : Nat) (hl : LeftPayload m l)
      (hm : mass≤m+3*z) :
      GeneralFrameCut mass (B1 l (K (Z z blank)))
  | defect (l : Tape) (m a eps : Nat) (hl : LeftPayload m l)
      (he : eps≤1) (hm : mass≤m+6*a+6+4*eps) :
      GeneralFrameCut mass (B1 (P (3*a) (ZZ (Ones (4+eps) l))) (K (Z eps blank)))

theorem payload_frame_marked (b u z tag : Nat) (hb : 7≤b)
    (hz : 2≤z) (ht : tag≤2) (hu : tag=2 → u=0) :
    ∃ n c, 0<n ∧ run n (payloadFrame b u z 1 tag)=some c ∧
      GeneralFrameCut (2*b+u+terminalSize tag+3*z) c := by
  let w := pre [true,false,false] (Z z blank)
  obtain ⟨n,d,hn,h₁,ho⟩ := terminal_zero_scan_total b u tag hb ht hu w
  obtain ⟨l,r,hr,hl,heq⟩ := suffix_extract ho
  rw [heq] at h₁
  have hcases : r=0 ∨ r=1 := by omega
  rcases hcases with h0|h1
  · subst r
    have h₂ := a_marker1100 l (Z z blank)
    have h := chain h₁ h₂
    exact ⟨_,_,by omega,h,.scan (P 1 l) _ z (left_prepend 1 hl) (by omega)⟩
  · subst r
    have hz' : z=z-1+1 := by omega
    dsimp [w] at h₁
    rw [hz',frame_odd_align] at h₁
    rw [show z-1+1=z by omega] at h₁
    have h₂ := a_sweep 0 1 l (K (Z (z-1) blank))
    let a := (z-2)/2
    let eps := (z-2)%2
    have ha : z-1=2*a+1+eps := by dsimp [a,eps]; omega
    have he : eps≤1 := by dsimp [eps]; omega
    have hcases : eps=0 ∨ eps=1 := by omega
    rcases hcases with he0|he1
    · have h₃ := nested_odd_triples_core a (P 3 l)
      rw [show 2*a+1=z-1 by omega] at h₃
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,.defect (P 3 l) _ a 0 (left_prepend 3 hl) (by omega) (by omega)⟩
    · have h₃ := nested_even_triples_core a (P 3 l)
      rw [show 2*a+2=z-1 by omega] at h₃
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,.defect (P 3 l) _ a 1 (left_prepend 3 hl) (by omega) (by omega)⟩

#print axioms absorb_triples
#print axioms suffix_absorb
#print axioms payload_frame_plain
#print axioms payload_frame_marked
end H215
