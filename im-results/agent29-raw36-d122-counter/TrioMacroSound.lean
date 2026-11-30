import TrioNormalizedTape

/-! Complete source soundness of the D122 macro grammar. The finite DFA
certifies the existence of a terminating macro derivation, and this
induction interprets every derivation as genuine primitive machine calls. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent7TrioSound
open BB6.Agent7TrioMacro BB6.Agent7TrioTape
open BB6Coverage

def TokenH (v : Variant) (s t : Stream) : Prop := HCall v (bits s) (bits t)
def HResult (v : Variant) (s t : Stream) : Prop := TokenH v s t ∧ Leading t
def KResult (v : Variant) (s t : Stream) : Prop :=
  ∃ mid, HResult v s mid ∧ HResult v mid t
def UResult (v : Variant) (s t : Stream) : Prop :=
  ∃ mid, HResult v s mid ∧ t = up mid
def GResult (v : Variant) (s t : Stream) : Prop :=
  Leading s ∧ KResult v (up s) t

theorem H00 (v : Variant) (s : Stream) :
    HResult v (prepend [.zero,.zero] s) (prepend [.one] s) := by
  constructor
  · unfold TokenH
    rw [bits_prepend [.zero,.zero] s, bits_prepend [.one] s]
    exact h00 v (bits s)
  · simp [Leading,prepend]

theorem H010 (v : Variant) (s : Stream) :
    HResult v (prepend [.zero,.one,.zero] s) (prepend [.one,.one] s) := by
  constructor
  · unfold TokenH
    rw [bits_prepend [.zero,.one,.zero] s, bits_prepend [.one,.one] s]
    exact h010 v (prepend (bw "0") (bits s))
  · simp [Leading,prepend]

theorem H011 (v : Variant) (s : Stream) :
    HResult v (prepend [.zero,.one,.one] s) (prepend [.one,.two] s) := by
  constructor
  · unfold TokenH
    rw [bits_prepend [.zero,.one,.one] s, bits_prepend [.one,.two] s]
    exact h010 v (prepend (bw "10") (bits s))
  · simp [Leading,prepend]

theorem H2 (v : Variant) (s : Stream) :
    HResult v (prepend [.two] s) (prepend [.one,.zero] s) := by
  constructor
  · unfold TokenH
    rw [bits_prepend [.two] s, bits_prepend [.one,.zero] s]
    exact h110 v (bits s)
  · simp [Leading,prepend]

theorem H10 (v : Variant) (s t : Stream) (h : HResult v s t) :
    HResult v (prepend [.one,.zero] s) (prepend [.zero,.one] t) := by
  constructor
  · unfold TokenH
    rw [bits_prepend [.one,.zero] s, bits_prepend [.zero,.one] t]
    exact h100 v (bits s) (bits t) h.1
  · simp [Leading,prepend]

theorem H11 (v : Variant) (s t : Stream) (h : KResult v s t) :
    HResult v (prepend [.one,.one] s) (prepend [.zero,.zero,.one] t) := by
  constructor
  · unfold TokenH
    rw [bits_prepend [.one,.one] s, bits_prepend [.zero,.zero,.one] t]
    obtain ⟨mid,h1,h2⟩ := h
    exact h1010 v (bits s) (bits mid) (bits t) h1.1 h2.1
  · simp [Leading,prepend]

theorem H12 (v : Variant) (s t : Stream) (h : KResult v s t) :
    HResult v (prepend [.one,.two] s) (prepend [.zero,.one,.one] t) := by
  constructor
  · unfold TokenH
    rw [bits_prepend [.one,.two] s, bits_prepend [.zero,.one,.one] t]
    obtain ⟨mid,h1,h2⟩ := h
    exact h10110 v (bits s) (bits mid) (bits t) h1.1 h2.1
  · simp [Leading,prepend]

theorem H01 (v : Variant) (s : Stream) (hs : Leading s) :
    HResult v (prepend [.zero,.one] s) (prepend [.one] (up s)) := by
  constructor
  · unfold TokenH
    rw [bits_prepend [.zero,.one] s,bits_prepend [.one] (up s),bits_up s hs]
    exact h010 v (bits s)
  · simp [Leading,prepend]

theorem K000 (v : Variant) (s t : Stream) (h : HResult v s t) :
    KResult v (prepend [.zero,.zero,.zero] s) (prepend [.zero,.one] t) :=
  ⟨(prepend [.one,.zero] s), H00 v (prepend [.zero] s), H10 v s t h⟩

theorem K001 (v : Variant) (s t : Stream) (h : KResult v s t) :
    KResult v (prepend [.zero,.zero,.one] s) (prepend [.zero,.zero,.one] t) :=
  ⟨(prepend [.one,.one] s), H00 v (prepend [.one] s), H11 v s t h⟩

theorem K002 (v : Variant) (s t : Stream) (h : KResult v s t) :
    KResult v (prepend [.zero,.zero,.two] s) (prepend [.zero,.one,.one] t) :=
  ⟨(prepend [.one,.two] s), H00 v (prepend [.two] s), H12 v s t h⟩

theorem K010 (v : Variant) (s t : Stream) (h : KResult v s t) :
    KResult v (prepend [.zero,.one,.zero] s) (prepend [.zero,.zero,.one] t) :=
  ⟨(prepend [.one,.one] s), H010 v s, H11 v s t h⟩

theorem K011 (v : Variant) (s t : Stream) (h : KResult v s t) :
    KResult v (prepend [.zero,.one,.one] s) (prepend [.zero,.one,.one] t) :=
  ⟨(prepend [.one,.two] s), H011 v s, H12 v s t h⟩

theorem K2 (v : Variant) (s t : Stream) (h : HResult v s t) :
    KResult v (prepend [.two] s) (prepend [.zero,.one] t) :=
  ⟨(prepend [.one,.zero] s), H2 v s, H10 v s t h⟩

theorem K10 (v : Variant) (s t : Stream) (h : UResult v s t) :
    KResult v (prepend [.one,.zero] s) (prepend [.one] t) := by
  obtain ⟨mid,hm,he⟩ := h
  subst t
  exact ⟨(prepend [.zero,.one] mid), H10 v s mid hm, H01 v mid hm.2⟩

theorem K11 (v : Variant) (s t : Stream) (h : KResult v s t) :
    KResult v (prepend [.one,.one] s) (prepend [.one,.one] t) :=
  ⟨(prepend [.zero,.zero,.one] t), H11 v s t h, H00 v (prepend [.one] t)⟩

theorem K12 (v : Variant) (s t : Stream) (h : KResult v s t) :
    KResult v (prepend [.one,.two] s) (prepend [.one,.two] t) :=
  ⟨(prepend [.zero,.one,.one] t), H12 v s t h, H011 v t⟩

theorem G1 (v : Variant) (s t : Stream) (h : HResult v s t) :
    GResult v (prepend [.one] s) (prepend [.zero,.one] t) := by
  refine ⟨by simp [Leading,prepend],?_⟩
  exact K2 v s t h

theorem G00 (v : Variant) (s t : Stream) (h : UResult v s t) :
    GResult v (prepend [.zero,.zero] s) (prepend [.one] t) := by
  refine ⟨by simp [Leading,prepend],?_⟩
  exact K10 v s t h

theorem G01 (v : Variant) (s t : Stream) (h : KResult v s t) :
    GResult v (prepend [.zero,.one] s) (prepend [.one,.one] t) := by
  refine ⟨by simp [Leading,prepend],?_⟩
  exact K11 v s t h

theorem G02 (v : Variant) (s t : Stream) (h : KResult v s t) :
    GResult v (prepend [.zero,.two] s) (prepend [.one,.two] t) := by
  refine ⟨by simp [Leading,prepend],?_⟩
  exact K12 v s t h

def Sound (v : Variant) : Mode → Stream → Stream → Prop
  | .d,s,t => s = t
  | .h,s,t => HResult v s t
  | .k,s,t => KResult v s t
  | .u,s,t => UResult v s t
  | .g,s,t => GResult v s t

theorem eval_sound (v : Variant) {q : Mode} {s t : Stream} (h : Eval q s t) :
    Sound v q s t := by
  induction h with
  | copy s => rfl
  | step q r hr s t h ih =>
    cases q with
    | g =>
      simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact G1 v s t ih
      · exact G00 v s t ih
      · exact G01 v s t ih
      · exact G02 v s t ih
    | h =>
      simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change s = t at ih
        subst t
        exact H00 v s
      · change s = t at ih
        subst t
        exact H010 v s
      · change s = t at ih
        subst t
        exact H011 v s
      · change s = t at ih
        subst t
        exact H2 v s
      · exact H10 v s t ih
      · exact H11 v s t ih
      · exact H12 v s t ih
    | k =>
      simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact K000 v s t ih
      · exact K001 v s t ih
      · exact K002 v s t ih
      · exact K010 v s t ih
      · exact K011 v s t ih
      · exact K2 v s t ih
      · exact K10 v s t ih
      · exact K11 v s t ih
      · exact K12 v s t ih
    | u =>
      simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change s = t at ih
        subst t
        exact ⟨(prepend [.one] s), H00 v s, rfl⟩
      · change s = t at ih
        subst t
        exact ⟨(prepend [.one,.one] s), H010 v s, rfl⟩
      · change s = t at ih
        subst t
        exact ⟨(prepend [.one,.two] s), H011 v s, rfl⟩
      · change s = t at ih
        subst t
        exact ⟨(prepend [.one,.zero] s), H2 v s, rfl⟩
      · exact ⟨(prepend [.zero,.one] t), H10 v s t ih, rfl⟩
      · exact ⟨(prepend [.zero,.zero,.one] t), H11 v s t ih, rfl⟩
      · exact ⟨(prepend [.zero,.one,.one] t), H12 v s t ih, rfl⟩
    | d =>
      simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        change s = t at ih <;> subst t <;> rfl

theorem growth (v : Variant) (p : Nat) (s : Stream) (k : Nat)
    (hs : Accepted 0 s) (hk : Cutoff s k) :
    ∃ t j, Accepted 0 t ∧ Cutoff t j ∧ Live v (root p s) (root (p+1) t) := by
  obtain ⟨t,j,he,ha,hc⟩ := g_total s k hs hk
  have H : GResult v s t := eval_sound v he
  obtain ⟨hl,mid,h1,h2⟩ := H
  exact ⟨t,j,ha,hc,two_returns v p s mid t hl h1.1 h2.1⟩

theorem arbitrary (v : Variant) (n : Nat) :
    ∃ s k t, n ≤ t ∧ run v t blankRay = some (root n s) ∧
      Accepted 0 s ∧ Cutoff s k := by
  induction n with
  | zero =>
    refine ⟨zeroStream,0,cost v 10 12,by omega,seed v,seed_accepted,?_⟩
    intro j _
    rfl
  | succ n ih =>
    obtain ⟨s,k,t,ht,hr,ha,hc⟩ := ih
    obtain ⟨s',k',ha',hc',u,hu,hg⟩ := growth v n s k ha hc
    exact ⟨s',k',t+u,by omega,join hr hg,ha',hc'⟩

theorem live_every_length (v : Variant) (n : Nat) :
    ∃ z, run v n blankRay = some z := by
  obtain ⟨s,k,t,ht,hr,_,_⟩ := arbitrary v n
  rw [show t=n+(t-n) by omega,run_add] at hr
  cases h : run v n blankRay with
  | none => simp [h] at hr
  | some z => exact ⟨z,rfl⟩

theorem never (v : Variant) (m : Machine) (hm : compatible (BB6.Agent7TrioTape.table v) m) :
    NeverHalts m :=
  never_of_ray v (live_every_length v) m hm

namespace I
def table : PartialMachine := BB6.Agent7TrioTape.table .i
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent7TrioSound.never .i m hm
end I

namespace II
def table : PartialMachine := BB6.Agent7TrioTape.table .ii
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent7TrioSound.never .ii m hm
end II

namespace III
def table : PartialMachine := BB6.Agent7TrioTape.table .iii
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent7TrioSound.never .iii m hm
end III

#print axioms eval_sound
#print axioms growth
#print axioms never
#print axioms I.never
#print axioms II.never
#print axioms III.never
end BB6.Agent7TrioSound
