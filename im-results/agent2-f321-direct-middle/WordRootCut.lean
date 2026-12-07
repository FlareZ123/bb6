import WordDyadicSource
import FrontierProducer

set_option maxHeartbeats 0
namespace BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent31F321Density
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddleVirtual

/-- A low window suffices regardless of how its anchor was obtained. -/
theorem low_root_cut {A c p L h n : Nat}
    (hr : ShiftRoot A c) (hc : c=1∨c=2)
    (hp : n+4≤p) (hsize : 4*2^(n+3)≤A)
    (hl : 2^p∣7*A+L) (hcut : rejectFERecord n ⟨p,0,L,c,h⟩=true) :
    ∃ a d, Root a d ∧ A=4*(a+2) ∧ a<d ∧ d<3*a+1 ∧ (d-a)%2=2-c ∧
      accepts n (L/4) (2^(n+2)-7*(d+3)%2^(n+2)) := by
  obtain ⟨q,hq⟩ := hl
  let s : Small := ⟨p,q,L,c,h⟩
  have hrep : Rep s A := hq
  have h8 : 8≤2^(n+3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤n+3)
  have hlarge : 1<A-2 := by omega
  have hpow : 2^p*q=4*(2^(p-2)*q) := by
    have he : 2^p=2^(p-2)*4 := by
      calc
        2^p=2^((p-2)+2) := by congr 1 <;> omega
        _=_ := by rw [Nat.pow_add,show (2:Nat)^2=4 by decide]
    rw [he]
    ac_rfl
  rw [hpow] at hq
  have h4 : A%4=0 → L%4=0 := by omega
  have h2 : A%2=0 → L%2=0 := by omega
  change rejectFERecord n s=true at hcut
  simp only [rejectFERecord,Bool.and_eq_true] at hcut
  rcases small_output_producers hr.2 hlarge hc with he | hf | hmid
  · obtain ⟨a,ha,hout,hc'⟩ := he
    have hg : A=2*a+6 := by omega
    have hyes : s.phase=1 ∧ s.low%2=0 := ⟨hc',h2 (by omega)⟩
    have hs' := hcut.2
    rw [if_pos hyes] at hs'
    exact False.elim (rejectPoint_sound hs' (equal_window hrep hg ha (by simpa [s] using (show n+3≤p by omega)) (by omega)))
  · obtain ⟨a,ha,hout⟩ := hf
    have hg : A=4*(a+2) := by omega
    have hs' := hcut.1
    have hyes : s.low%4=0 := h4 (by omega)
    rw [if_pos hyes] at hs'
    exact False.elim (rejectPoint_sound hs' (farSmall_window hrep hc hg ha hp (by omega)))
  · obtain ⟨a,d,ha,hout,had,hd',hpar⟩ := hmid
    have hg : A=4*(a+2) := by omega
    exact ⟨a,d,ha,hg,had,hd',hpar,middle_virtual_window hrep hg ha hp (by omega) had⟩

/-- Uniform root cut for arbitrary guarded alternating suffix words.
Only the final Far run can decrease the available dyadic precision. -/
theorem source_word_root_cut {v : List Letter} {k r c h a d A D C t p n : Nat}
    (hv : v=[] ∨ ∃ u, v=u++[.high])
    (h0 : HighBlock h r c a d) (hs : Guarded (v++List.replicate t .far) a d A D)
    (hw : d+3=C*2^(24*k+21))
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hr : ShiftRoot (r+2) c) (hc : c=1∨c=2)
    (hp : n+4≤p) (hn : p+2*t≤24*k+21)
    (hsize : 4*2^(n+3)≤r+2)
    (hcut : rejectFERecord n ⟨p,0,wordLow v k c h t p,c,h⟩=true) :
    ∃ x y, Root x y ∧ r+2=4*(x+2) ∧ x<y ∧ y<3*x+1 ∧ (y-x)%2=2-c ∧
      accepts n (wordLow v k c h t p/4) (2^(n+2)-7*(y+3)%2^(n+2)) :=
  low_root_cut hr hc hp hsize (source_word_window hv h0 hs hw ht hn) hcut

/-- With no compatible Middle residue, successful FE rejection excludes
the anchor altogether. -/
theorem source_word_root_excluded {v : List Letter} {k r c h a d A D C t p n : Nat}
    (hv : v=[] ∨ ∃ u, v=u++[.high])
    (h0 : HighBlock h r c a d) (hs : Guarded (v++List.replicate t .far) a d A D)
    (hw : d+3=C*2^(24*k+21))
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hc : c=1∨c=2)
    (hp : n+4≤p) (hn : p+2*t≤24*k+21)
    (hsize : 4*2^(n+3)≤r+2)
    (hcut : rejectFERecord n ⟨p,0,wordLow v k c h t p,c,h⟩=true)
    (hL : wordLow v k c h t p%4≠0) :
    ¬ ShiftRoot (r+2) c := by
  intro hr
  obtain ⟨x,y,_,hx,_,_,_,_⟩ := source_word_root_cut hv h0 hs hw ht hr hc hp hn hsize hcut
  obtain ⟨q,hq⟩ := source_word_window hv h0 hs hw ht hn
  have hpow : 2^p*q=4*(2^(p-2)*q) := by
    have he : 2^p=2^((p-2)+2) := by
      calc
        2^p=2^((p-2)+2) := by congr 1 <;> omega
        _=_ := by rw [Nat.pow_add,show (2:Nat)^2=4 by decide]
    rw [he]
    ac_rfl
  rw [hpow] at hq
  omega

#print axioms low_root_cut
#print axioms source_word_root_cut
#print axioms source_word_root_excluded
end BB6.Agent2F321WordAffine
