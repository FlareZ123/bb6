import H215NestedGeneral
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] run

/-- Even-defect exit with an arbitrary untouched right suffix. -/
theorem even_defect_general_w (d q a r : Nat) (h : d+q=2*a+r) (hd : 3≤d) (l w : Tape) :
  run (d*(6*d+15)+21+14*a)
    (B1 (P (2*d) (ZZ l)) (K (Z q w))) =
  some (A0 (pre [true,true] (P (3*a+3) (Ones (d-3) l))) (cons true (Z r w))) := by
  have h₁ := defect_drain_iter 0 d l (Z q w)
  change run (d*(6*0+6*d+15)) (B1 (P (0+2*d) (ZZ l)) (K (Z q w))) =
    some (B1 (ZZ (Ones d l)) (K (Z d (Z q w)))) at h₁
  simp only [Nat.mul_zero,Nat.zero_add] at h₁
  have hz : Z d (Z q w)=Z (d+q) w := rep_add [true,false,true] d q w
  rw [hz] at h₁
  have hl : J 1 (Ones (d-3) l)=Ones d l := by
    rw [j_ones]
    exact (rep_add [true] (3*1) (d-3) l).trans (congrArg (fun n => Ones n l) (by omega))
  have h₂ := even_finish (Ones (d-3) l) (Z (2*a) (Z r w))
  have hz₂ : Z (2*a) (Z r w)=Z (2*a+r) w := rep_add [true,false,true] (2*a) r w
  rw [hl,hz₂,←h] at h₂
  have h₂' : run 21 (B1 (ZZ (Ones d l)) (K (Z (d+q) w))) =
    some (A0 (pre [true,true] (P 3 (Ones (d-3) l))) (S a (cons true (Z r w)))) := by
    rw [← z_align,hz₂,←h]
    exact h₂
  have h₃ := a_sweep 3 a (Ones (d-3) l) (cons true (Z r w))
  rw [show 3+3*a=3*a+3 by omega] at h₃
  exact chain (chain h₁ h₂') h₃

/-- C0 terminal exit with an explicit unprocessed suffix and parity. -/
theorem c0_exit_suffix (s a r : Nat) (hs : s≤2) (w : Tape) :
  run (c0Cost s+14*a) (C0 (Ones s blank) (Z (c0Eat s+2*a+r) w)) =
  some (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s))) (cons true (Z r w))) := by
  have h := c0_exit_w s a hs (Z r w)
  have hz : Z (c0Eat s+2*a) (Z r w)=Z (c0Eat s+2*a+r) w := rep_add [true,false,true] (c0Eat s+2*a) r w
  rw [hz] at h
  exact h

/-- The scan of a long unary-ended alternating payload before any right
    frame produces another large terminal payload, without inspecting the
    frame. The mass bound counts the payload only. -/
theorem unary_frame_scan (b t : Nat) (hb : 12≤b) (ht : 1≤t) (w : Tape) :
  ∃ n k j r tag, 0<n ∧ 7≤k ∧ r≤1 ∧ tag≤2 ∧ (tag=2 → j=0) ∧
    2*b+3*t+1≤2*k+j+3*r+terminalSize tag ∧
    run n (B1 (P b (J t (cons true blank))) (cons false w))=
      some (A0 (pre [true,true] (P k (Ones j (terminalTail tag)))) (cons true (Z r w))) := by
  have h₁ := terminal_one_scan_w b (t-1) 0 (by omega) w
  simp only [Nat.add_zero] at h₁
  rw [show t-1+1=t by omega,show t-1+2=t+1 by omega] at h₁
  let d := (b+1)/2
  have hd : 6≤d := by dsimp [d]; omega
  by_cases he : (b+1)%2=0
  · have hbd : b+1=2*d := by dsimp [d]; omega
    let a := (d+t+1)/2
    let r := (d+t+1)%2
    have ha : d+(t+1)=2*a+r := by dsimp [a,r]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have h₂ := even_defect_general_w d (t+1) a r ha (by omega) (Ones 2 blank) w
    rw [←hbd] at h₂
    have hl : Ones (d-3) (Ones 2 blank)=Ones (d-1) blank :=
      (rep_add [true] (d-3) 2 blank).trans (congrArg (fun n => Ones n blank) (by omega))
    rw [hl] at h₂
    refine ⟨_,3*a+3,d-1,r,0,by omega,by omega,hr,by omega,by omega,?_,chain h₁ h₂⟩
    simp [terminalSize]
    omega
  · have hbd : b+1=2*d+1 := by dsimp [d]; omega
    let e := (d+4)/3
    let s := (d+4)%3
    let z := e+d+t+3
    let a := (z-c0Eat s)/2
    let r := (z-c0Eat s)%2
    have hs : s≤2 := by dsimp [s]; omega
    have hr : r≤1 := by dsimp [r]; omega
    have hes : d+2+2=3*e+s := by dsimp [e,s]; omega
    have hz : z=e+d+(t+1)+2 := by dsimp [z]; omega
    have hc : c0Eat s≤2 := by unfold c0Eat; split <;> omega
    have hza : z=c0Eat s+2*a+r := by dsimp [a,r]; omega
    have h₂ := odd_defect_unary_tail_w d (t+1) 2 e s hes blank w
    rw [←hbd,←hz,hza] at h₂
    have h₃ := c0_exit_suffix s a r hs w
    have h := chain (chain h₁ h₂) h₃
    by_cases h2 : s=2
    · refine ⟨(6*b+9)*t+2*b+5+(10*(b-2)+147)+(d*(6*d+21)+16+9*e)+(c0Cost s+14*a),c0Base s+3*a,0,r,2,by omega,?_,hr,by omega,by omega,?_,?_⟩
      · simp [c0Base,h2]; simp [c0Eat,h2] at hza; dsimp [z] at hza; omega
      · simp [terminalSize,c0Base,h2]; simp [c0Eat,h2] at hza; dsimp [z] at hza; omega
      · simpa [terminalTail,c0Tail,h2,Ones,V,rep] using h
    · refine ⟨(6*b+9)*t+2*b+5+(10*(b-2)+147)+(d*(6*d+21)+16+9*e)+(c0Cost s+14*a),c0Base s+3*a,0,r,1,by omega,?_,hr,by omega,by omega,?_,?_⟩
      · simp [c0Base,h2]; simp [c0Eat,h2] at hza; dsimp [z] at hza; omega
      · simp [terminalSize,c0Base,h2]; simp [c0Eat,h2] at hza; dsimp [z] at hza; omega
      · have htail : pre [false,false,true] blank=markTail := rfl
        simpa [terminalTail,c0Tail,h2,htail,Ones,V,rep] using h

#print axioms even_defect_general_w
#print axioms c0_exit_suffix
#print axioms unary_frame_scan

/-- The extra right marker disappears into one sweep, for any suffix. -/
theorem frame_odd_align (z : Nat) (w : Tape) :
  cons true (Z 1 (pre [true,false,false] (Z (z+1) w))) = S 1 (K (Z z w)) := rfl

/-- Marker-free frames are completely closed. The finite tail of triples is
    accounted for in the mass estimate, including the final residual triple. -/
theorem inner_frame_plain_total (b t z : Nat) (hb : 12≤b) (ht : 1≤t) (_hz : 2≤z) :
  ∃ n c, 0<n ∧ run n (innerFrame b t z 0)=some c ∧
    TerminalOutcome (2*b+3*t+1+3*z) c := by
  obtain ⟨n,k,j,r,tag,hn,hk,hr,htg,hj,hm,h₁⟩ := unary_frame_scan b t hb ht (Z z blank)
  let a := (r+z)/2
  let r' := (r+z)%2
  have ha : r+z=2*a+r' := by dsimp [a,r']; omega
  have hr' : r'≤1 := by dsimp [r']; omega
  have hZ : Z r (Z z blank)=Z (2*a) (Z r' blank) := by
    have h₁ : Z r (Z z blank)=Z (r+z) blank := rep_add [true,false,true] r z blank
    have h₂ : Z (2*a) (Z r' blank)=Z (2*a+r') blank := rep_add [true,false,true] (2*a) r' blank
    rw [h₁,h₂,ha]
  rw [hZ,z_align] at h₁
  have h₂ := a_sweep k a (Ones j (terminalTail tag)) (cons true (Z r' blank))
  refine ⟨n+14*a,_,by omega,chain h₁ h₂,k+3*a,j,r',tag,by omega,hr',htg,hj,?_,rfl⟩
  omega

/-- A nonempty marked frame is converted into either a terminal-payload
    B1 cut with arbitrary triple count or a new defect before that payload.
    No unproved assertion about closure of the latter is hidden here. -/
inductive DischargedFrame : Config → Prop
  | terminal (k j z tag : Nat) (hk : 7≤k) (hz : 2≤z) (ht : tag≤2) (hj : tag=2 → j=0) :
      DischargedFrame (B1 (P k (Ones j (terminalTail tag))) (K (Z z blank)))
  | defect (a k j eps tag : Nat) (hk : 7≤k) (he : eps≤1) (ht : tag≤2) (hj : tag=2 → j=0) :
      DischargedFrame (B1 (P (3*a) (ZZ (Ones (4+eps) (P k (Ones j (terminalTail tag)))))) (K (Z eps blank)))

theorem inner_frame_marked_discharge (b t z : Nat) (hb : 12≤b) (ht : 1≤t) (hz : 2≤z) :
  ∃ n c, 0<n ∧ run n (innerFrame b t z 1)=some c ∧ DischargedFrame c := by
  obtain ⟨n,k,j,r,tag,hn,hk,hr,htg,hj,hm,h₁⟩ := unary_frame_scan b t hb ht (pre [true,false,false] (Z z blank))
  let l := P k (Ones j (terminalTail tag))
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with h0|h1
  · rw [h0] at h₁
    have h₂ := a_marker1100 l (Z z blank)
    dsimp [l] at h₂
    rw [Padd] at h₂
    exact ⟨_,_,by omega,chain h₁ h₂,.terminal _ j z tag (by omega) hz htg hj⟩
  · rw [h1,show z=z-1+1 by omega,frame_odd_align] at h₁
    rw [show z-1+1=z by omega] at h₁
    have h₂ := a_sweep k 1 (Ones j (terminalTail tag)) (K (Z (z-1) blank))
    let a := (z-2)/2
    let eps := (z-2)%2
    have ha : z-1=2*a+1+eps := by dsimp [a,eps]; omega
    have he : eps≤1 := by dsimp [eps]; omega
    have hcases : eps=0 ∨ eps=1 := by omega
    rcases hcases with he0|he1
    · have h₃ := nested_odd_triples_core a (P (k+3*1) (Ones j (terminalTail tag)))
      rw [show 2*a+1=z-1 by omega] at h₃
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,.defect a _ j 0 tag (by omega) (by omega) htg hj⟩
    · have h₃ := nested_even_triples_core a (P (k+3*1) (Ones j (terminalTail tag)))
      rw [show 2*a+2=z-1 by omega] at h₃
      exact ⟨_,_,by omega,chain (chain h₁ h₂) h₃,.defect a _ j 1 tag (by omega) (by omega) htg hj⟩

#print axioms frame_odd_align
#print axioms inner_frame_plain_total
#print axioms inner_frame_marked_discharge

theorem lift_inner_frame_plain_total {c : BB6Coverage.Config} (b t z : Nat) (hb : 12≤b) (ht : 1≤t) (hz : 2≤z)
    (hc : relative c = innerFrame b t z 0) :
  ∃ n e, 0<n ∧ BB6Coverage.run table n c=some e ∧ TerminalOutcome (2*b+3*t+1+3*z) (relative e) := by
  obtain ⟨n,d,hn,h,hd⟩ := inner_frame_plain_total b t z hb ht hz
  have h' : run n (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  exact ⟨n,e,hn,he,her.symm ▸ hd⟩

theorem lift_inner_frame_marked_discharge {c : BB6Coverage.Config} (b t z : Nat) (hb : 12≤b) (ht : 1≤t) (hz : 2≤z)
    (hc : relative c = innerFrame b t z 1) :
  ∃ n e, 0<n ∧ BB6Coverage.run table n c=some e ∧ DischargedFrame (relative e) := by
  obtain ⟨n,d,hn,h,hd⟩ := inner_frame_marked_discharge b t z hb ht hz
  have h' : run n (relative c)=some d := by rw [hc]; exact h
  obtain ⟨e,he,her⟩ := lift_run h'
  exact ⟨n,e,hn,he,her.symm ▸ hd⟩

#print axioms lift_inner_frame_plain_total
#print axioms lift_inner_frame_marked_discharge
end H215
