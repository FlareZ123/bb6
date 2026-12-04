import H215OneBlocks
namespace H215

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem terminal_marker21 (b : Nat) (w : Tape) :
    run 21 (B1 blank (cons false (V (b+3) (cons false (Z 1 w))))) =
    some (A0 (pre [true,true,false,true,false,false,true] blank) (V (b+2) (K w))) := rfl

attribute [local irreducible] run

/-- Turn the terminal residual-one corridor into a single defect block.
    No hypothesis on the remaining right tail. -/
theorem marked_corridor_core (b : Nat) (w : Tape) :
    run (10*b+126)
      (A0 (pre [true,true,false,true,false,false,true] blank) (V (b+2) (K w))) =
    some (B1 (P (b+3) (ZZ (Ones 2 blank))) (K (Z 2 w))) := by
  have h₂ := inner_mark73 (V b (K w))
  rw [Vadd,show 2+b=b+2 by omega] at h₂
  rw [inner_zeroV] at h₂
  have hz : cons false (K w) = ZZ (Z 1 w) := rfl
  rw [hz] at h₂
  let l := P 4 (ZZ (cons true blank))
  have h₃ := inner_one l (P b (ZZ (Z 1 w)))
  rw [← alignV] at h₃
  have h₄ := b_drain_general 0 (b+1) l (Z 1 w)
  simp only [Nat.zero_add] at h₄
  have hp0 (v : Tape) : P 0 v = v := rfl
  rw [hp0] at h₄
  change run (6*(b+1)+9) _ = some (B1 l (V (b+1) (cons false (Z 2 w)))) at h₄
  have h₅ := b_sweep 4 (ZZ (cons true blank)) (V (b+1) (cons false (Z 2 w)))
  rw [Vadd,show 4+(b+1)=b+5 by omega] at h₅
  have h₆ := inner_six (V (b+4) (cons false (Z 2 w)))
  rw [Vadd,show 1+(b+4)=b+5 by omega] at h₆
  have hh : V (b+5) (cons false (Z 2 w)) =
      cons true (P (b+4) (ZZ (Z 2 w))) := alignV (b+4) (Z 2 w)
  have he : C1 (cons false (pre [true,true] blank)) (V (b+5) (cons false (Z 2 w))) =
      C1 (cons false (pre [true,true] blank)) (cons true (P (b+4) (ZZ (Z 2 w)))) := by rw [hh]
  rw [he] at h₆
  have h₇ := c_sweep (b+4) (cons false (pre [true,true] blank)) (ZZ (Z 2 w))
  have hs (v : Tape) : pre [true] v = cons true v := rfl
  rw [hs,two_left_align (b+3) (pre [true,true] blank)] at h₇
  have h₈ := c_back (P (b+3) (ZZ (pre [true,true] blank))) (Z 2 w)
  have h := chain (chain (chain (chain (chain (chain h₂ h₃) h₄) h₅) h₆) h₇) h₈
  rw [show 73+1+(6*(b+1)+9)+2*4+6+4*(b+4)+7=10*b+126 by omega] at h
  exact h

theorem terminal_one_bridge (b : Nat) (w : Tape) :
    run (10*b+147) (B1 blank (cons false (V (b+3) (cons false (Z 1 w))))) =
    some (B1 (P (b+3) (ZZ (Ones 2 blank))) (K (Z 2 w))) := by
  have h := chain (terminal_marker21 b w) (marked_corridor_core b w)
  rw [show 21+(10*b+126)=10*b+147 by omega] at h
  exact h

theorem terminal_one_blank0 : cons false blank = blank := by
  funext n
  cases n <;> rfl

/-- General terminal unary residue-one scan. Transfer to the ordinary
    defect phase with exactly k+a+1 alternating pairs and two final ones. -/
theorem terminal_one_scan (k q a v : Nat) (hk : 2≤k+a) :
    run ((6*(k+a)+9)*q+2*k+5+(10*(k+a-2)+147))
      (B1 (P k (J q (cons true blank))) (V a (cons false (Z (v+1) blank)))) =
    some (B1 (P (k+a+1) (ZZ (Ones 2 blank))) (K (Z (q+v+2) blank))) := by
  have h₁ := one_zero_block k q a blank (Z (v+1) blank)
  have hl : pre [true,false,false] blank = cons true blank := by
    change cons true (cons false (cons false blank)) = _
    simp only [terminal_one_blank0]
  rw [hl] at h₁
  unfold pushCorridor at h₁
  have hr : Z q (Z (v+1) blank) = Z 1 (Z (q+v) blank) := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hr] at h₁
  have h₂ := terminal_one_bridge (k+a-2) (Z (q+v) blank)
  rw [show k+a-2+3=k+a+1 by omega] at h₂
  have hr₂ : Z 2 (Z (q+v) blank) = Z (q+v+2) blank := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hr₂] at h₂
  exact chain h₁ h₂

/-- For either parity, a terminal residue-one scan returns to an A0
    section. The endpoint may have one right triple. -/
theorem terminal_one_returns (k q a v : Nat) (hk : 5≤k+a) :
    ∃ t d, 0<t ∧ run t
      (B1 (P k (J q (cons true blank))) (V a (cons false (Z (v+1) blank)))) = some d ∧
      ∃ j r l, r≤1 ∧ d = A0 (pre [true,true] (P j l)) (cons true (Z r blank)) := by
  let c := (6*(k+a)+9)*q+2*k+5+(10*(k+a-2)+147)
  have h₁ := terminal_one_scan k q a v (by omega)
  let h := (k+a+1)/2
  by_cases hp : (k+a+1)%2=0
  · have hh : k+a+1=2*h := by dsimp [h]; omega
    let u := (h+q+v+2)/2
    let r := (h+q+v+2)%2
    have hh' : h+q+v+2=2*u+r := by dsimp [u,r]; omega
    have h₂ := even_defect_general h (q+v+2) u r (by omega) (by omega) (Ones 2 blank)
    rw [hh] at h₁
    refine ⟨_,_,?_,chain h₁ h₂,3*u+3,r,Ones (h-3) (Ones 2 blank),?_,rfl⟩
    · omega
    · dsimp [r]; omega
  · have hh : k+a+1=2*h+1 := by dsimp [h]; omega
    let e := (h+4)/3
    let s := (h+4)%3
    let z := e+h+(q+v+2)+2
    let u := (z-c0Eat s)/2
    let r := (z-c0Eat s)%2
    have hs : s≤2 := by dsimp [s]; omega
    have he : h+2+2=3*e+s := by dsimp [e,s]; omega
    have hc : c0Eat s≤2 := by unfold c0Eat; split <;> omega
    have hzr : z=c0Eat s+2*u+r := by dsimp [z,u,r]; omega
    have h₂ := odd_unary_tail_exit h (q+v+2) 2 e s u r hs he (by exact hzr)
    rw [hh] at h₁
    refine ⟨_,_,?_,chain h₁ h₂,c0Base s+3*u,r,c0Tail s,?_,rfl⟩
    · omega
    · dsimp [r]; omega

#print axioms terminal_marker21
#print axioms marked_corridor_core
#print axioms terminal_one_bridge
#print axioms terminal_one_scan
#print axioms terminal_one_returns

/-- Both section entrances with a terminal unary count congruent to one. -/
theorem terminal_one_section (k q : Nat) (hk : 5≤k) :
    ∃ t d, 0<t ∧ run t
      (A0 (pre [true,true] (P k (J q (cons true blank)))) (cons true blank)) = some d ∧
      ∃ j r l, r≤1 ∧ d = A0 (pre [true,true] (P j l)) (cons true (Z r blank)) := by
  have h₁ := entry (P k (J q (cons true blank)))
  change run 10 _ = some (B1 (P k (J q (cons true blank))) (V 0 (cons false (Z 1 blank)))) at h₁
  obtain ⟨t,d,ht,h₂,hshape⟩ := terminal_one_returns k q 0 0 (by omega)
  exact ⟨10+t,d,by omega,chain h₁ h₂,hshape⟩

theorem terminal_one_residual_section (k q : Nat) (hk : 3≤k) :
    ∃ t d, 0<t ∧ run t
      (A0 (pre [true,true] (P k (J q (cons true blank)))) (cons true (Z 1 blank))) = some d ∧
      ∃ j r l, r≤1 ∧ d = A0 (pre [true,true] (P j l)) (cons true (Z r blank)) := by
  have h₁ := residual_entry (P k (J q (cons true blank)))
  obtain ⟨t,d,ht,h₂,hshape⟩ := terminal_one_returns k q 2 0 (by omega)
  exact ⟨22+t,d,by omega,chain h₁ h₂,hshape⟩

#print axioms terminal_one_section
#print axioms terminal_one_residual_section

end H215
