import H215SuffixScan
namespace H215

def prefixMass (k j tag : Nat) := 2*k+j+terminalSize tag

/-- Left payload shapes independent of the right-hand corridor. -/
inductive LeftPayload (mass : Nat) : Tape → Prop
  | terminal (k j tag : Nat) (hk : 3≤k) (ht : tag≤2) (hj : tag=2 → j=0)
      (hm : mass≤2*k+j+terminalSize tag) : LeftPayload mass (P k (Ones j (terminalTail tag)))
  | pair (k j tag : Nat) (hk : 3≤k) (ht : tag≤1)
      (hm : mass≤2*k+j+2+3*tag) : LeftPayload mass (P k (Ones j (pairSuffix tag)))
  | extended (k : Nat) (hk : 3≤k) (hm : mass≤2*k+21) :
      LeftPayload mass (P k (ZZ (Ones 4 (P 6 markTail))))

theorem left_weaken {m n : Nat} {l : Tape} (h : m≤n) (hl : LeftPayload n l) :
    LeftPayload m l := by
  cases hl with
  | terminal k j tag hk ht hj hm => exact .terminal k j tag hk ht hj (by omega)
  | pair k j tag hk ht hm => exact .pair k j tag hk ht (by omega)
  | extended k hk hm => exact .extended k hk (by omega)

theorem left_prepend {m : Nat} {l : Tape} (a : Nat) (hl : LeftPayload m l) :
    LeftPayload (m+2*a) (P a l) := by
  cases hl with
  | terminal k j tag hk ht hj hm =>
    rw [Padd]
    exact .terminal (a+k) j tag (by omega) ht hj (by omega)
  | pair k j tag hk ht hm =>
    rw [Padd]
    exact .pair (a+k) j tag (by omega) ht (by omega)
  | extended k hk hm =>
    rw [Padd]
    exact .extended (a+k) (by omega) (by omega)

theorem suffix_extract {w : Tape} {mass : Nat} {c : Config}
    (h : SuffixOutcome w mass c) :
    ∃ l r, r≤1 ∧ LeftPayload (mass-3*r) l ∧
      c=A0 (pre [true,true] l) (cons true (Z r w)) := by
  cases h with
  | terminal k j r tag hk hr ht hj hm =>
    exact ⟨_,r,hr,.terminal k j tag hk ht hj (by omega),rfl⟩
  | pair k j r tag hk hr ht hm =>
    exact ⟨_,r,hr,.pair k j tag hk ht (by omega),rfl⟩
  | extended k r hk hr hm =>
    exact ⟨_,r,hr,.extended k hk (by omega),rfl⟩

theorem corridor_reenter (l w : Tape) :
    run 4 (D0 (pre [true,true] (P 1 l)) w)=some (B1 l (K w)) := by rfl

theorem corridor_short (l w : Tape) :
    run 10 (A0 (pre [true,true] l) (V 1 w))=some (B1 l (K w)) := by rfl

theorem corridor_long (v : Nat) (l w : Tape) :
    run (4*v+10) (A0 (pre [true,true] l) (cons true (V v (cons false w)))) =
      some (B1 (P v l) (K w)) := by
  have h := chain (corridor_scan v l w) (corridor_reenter (P v l) w)
  rw [show 2+4*v+4+4=4*v+10 by omega] at h
  exact h

theorem corridor_zero_odd (m : Nat) (l w : Tape) :
    run (4*m+18)
      (A0 (pre [true,true] l) (cons true (Z 1 (cons false (V m (cons false w)))))) =
      some (B1 (P (m+2) l) (K w)) := by
  have he : cons true (Z 1 (cons false (V m (cons false w)))) =
      cons true (V (m+2) (cons false w)) := rfl
  rw [he]
  have h := corridor_long (m+2) l w
  rw [show 4*(m+2)+10=4*m+18 by omega] at h
  exact h

theorem corridor_open_odd (m : Nat) (l w : Tape) :
    run 24
      (A0 (pre [true,true] l) (cons true (Z 1 (V (m+2) (cons false w))))) =
      some (B1 (P 3 l) (K (V m (cons false w)))) := by
  have he : cons true (Z 1 (V (m+2) (cons false w))) =
      S 1 (V 1 (V m (cons false w))) := rfl
  rw [he]
  have h := chain (a_sweep 0 1 l (V 1 (V m (cons false w))))
    (corridor_short (P 3 l) (V m (cons false w)))
  exact h

/-- The suffix-first reduction either absorbs the old corridor in one pass
or exposes a corridor two pairs shorter, with no loss of counted mass. -/
inductive CorridorCut (mass : Nat) : Config → Prop
  | closed (l : Tape) (a z : Nat) (hl : LeftPayload a l) (hz : 1≤z)
      (hm : mass≤a+2+3*z) : CorridorCut mass (B1 l (K (Z z blank)))
  | openCut (l : Tape) (a m z : Nat) (hl : LeftPayload a l) (hz : 1≤z)
      (hm : mass≤a+2*m+3+3*z) :
      CorridorCut mass (B1 l (K (V m (cons false (Z z blank)))))

theorem corridor_initial_reduce (b u v z tag : Nat) (hb : 7≤b)
    (hv : 2≤v) (hz : 1≤z) (ht : tag≤2) (hu : tag=2 → u=0) :
    ∃ n c, 0<n ∧ run n (corridorPayload b u v z tag)=some c ∧
      CorridorCut (2*b+u+terminalSize tag+2*v+3*z) c := by
  let m := v-2
  have hv' : v=m+2 := by omega
  let w := Z z blank
  let w' := cons false (V m (cons false w))
  have he : corridorPayload b u v z tag=terminalSuffixScan b u 0 tag w' := by
    unfold corridorPayload terminalSuffixScan
    rw [hv']
    rfl
  obtain ⟨n,d,hn,hrun,ho⟩ := terminal_suffix_scan_total b u 0 tag hb ht hu w'
  rw [he]
  obtain ⟨l,r,hr,hl,heq⟩ := suffix_extract ho
  rw [heq] at hrun
  have hr' : r=0 ∨ r=1 := by omega
  rcases hr' with h0|h1
  · subst r
    have hshort := corridor_short l (V m (cons false w))
    have hh := chain hrun hshort
    refine ⟨_,_,by omega,hh,.openCut l _ m z hl hz ?_⟩
    omega
  · subst r
    have hlong := corridor_zero_odd m l w
    have hh := chain hrun hlong
    refine ⟨_,_,by omega,hh,.closed (P (m+2) l) _ z (left_prepend (m+2) hl) hz ?_⟩
    omega

#print axioms corridor_initial_reduce
end H215
