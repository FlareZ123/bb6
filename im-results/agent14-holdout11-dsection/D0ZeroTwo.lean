import D0End
namespace BB6.Agent14Holdout11

/-- A zero-residue sweep crosses its one-zero remainder and creates the
    four-one frame, with the next positive run still untouched. -/
theorem zeroScan (m l t : Nat) :
    nrun (14*m+57) (d0 l (pre (6*m+9) (4*t))) =
      some (d0 (4*push110 (2*m+3) l+3) t) := by
  rw [show 6*m+9=3*(2*m+3) by omega,
    show 14*m+57=7*(2*m+3)+(14+(14+8)) by omega,
    nrun_add,triplePump,Option.bind_some,nrun_add,
    show 2*m+3=(2*m+1)+2 by omega,show 4*t=2*(2*t) by omega,
    backTwo,Option.bind_some,nrun_add]
  have hp : pre 7 (2*t)=pre (3*2) (pre 1 (2*t)) := by rw [←pre_add]
  rw [hp,show (14:Nat)=7*2 by decide,triplePump,Option.bind_some,←push110_add]
  have h : pre 1 (2*t)=4*t+1 := by simp [pre]; omega
  rw [h,d0Single,show 2+(2*m+1)=2*m+1+2 by omega]

/-- Even-length run (at least eight) merges into the next run; its frame
    can be seen as an ordinary odd frame with one additional 110. -/
theorem evenMerge (j p b : Nat) :
    nrun (14*j+23) (d0 p (pre (6*j+8) (4*pre 1 b))) =
      some (d0 (frame j (push110 1 p)) (pre 4 b)) := by
  rw [show 6*j+8=3*(2*j+2)+2 by omega,pre_add,
    show 14*j+23=7*(2*j+2)+9 by omega,nrun_add,triplePump,Option.bind_some]
  have h : pre 2 (4*pre 1 b)=32*b+19 := by simp [pre]; omega
  rw [h,d0Merge,frame,←push110_add,show 2*j+1+1=2*j+2 by omega]
  have h' : pre 4 b=16*b+15 := by simp [pre]; omega
  rw [h']

/-- The four-one frame is consumed by an even-four/odd-seven pair. -/
theorem specialPair (l x : Nat) :
    nrun 22 (d0 (4*push110 1 (4*push110 1 l+3)+3) (8*x)) =
      some (d0 (4*l+3) (8*(256*x+60))) := by
  rw [show (22:Nat)=10+12 by decide,nrun_add]
  have h := d0Even 0 (4*push110 1 l+3) (4*x)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at h
  have hL : 4*push110 1 (4*push110 1 l+3)+3=pre 4 (2*(4*push110 1 l+3)) := by simp [push110,pre]; omega
  rw [hL,show 8*x=2*(4*x) by omega,h,Option.bind_some]
  have g := d0Odd 2 l (16*x+3)
  have hL' : 8*(4*push110 1 l+3)+7=pre 7 (2*l) := by simp [push110,pre]; omega
  rw [hL',show 4*(4*x)+3=16*x+3 by omega]
  simp only [Nat.reducePow] at g
  have hR : 2*(16*(4*(16*x+3)+3))=8*(256*x+60) := by omega
  rw [hR] at g
  exact g

/-- Unwind the nonblank zero/two bridge after its later carry has returned. -/
theorem specialRestore (j m k l x : Nat) :
    nrun (20*j+20*m+98)
      (d0 (push110 (2*j+1) (4*push110 (2*m+3) (frame k l)+3)) (pre 7 (4*x))) =
      some (d0 (push110 (2*k) l)
        (pre 7 (4*push111100 (m+1) (256*push111100 j (16*x+15)+60)))) := by
  rw [show 20*j+20*m+98=42+(20*j+(22+(20*(m+1)+14))) by omega,nrun_add]
  have h := sweepRestore 0 (push110 (2*j+1) (4*push110 (2*m+3) (frame k l)+3)) x
  simp only [Nat.mul_zero,Nat.zero_add,push111100] at h
  rw [h,Option.bind_some,nrun_add,push110_add,restorePump,Option.bind_some,nrun_add,
    show 2*m+3=1+2*(m+1) by omega,push110_add,specialPair,Option.bind_some,nrun_add,
    restorePump,Option.bind_some,popFrame]

/-- A nonblank zero/two bridge followed by an arbitrary ordinary carry chain.
    Both sides of the bridge have arbitrary lengths and the right tail is free. -/
theorem zeroTwoBridge (j m k l n b : Nat) (ks : List Nat) :
    nrun (carryCost ks+34*m+34*j+34*n+234)
      (d0 (frame k l) (pre (6*m+9) (4*pre (6*j+8) (4*carryWord ks (pre (6*n+4) (4*b)))))) =
      some (d0 (push110 (2*k) l)
        (pre 7 (4*push111100 (m+1) (256*push111100 j (16*carryOut ks (push111100 n (16*b+15))+15)+60)))) := by
  rw [show carryCost ks+34*m+34*j+34*n+234=(14*m+57)+((14*j+23)+((carryCost ks+34*n+56)+(20*j+20*m+98))) by omega,
    nrun_add,zeroScan,Option.bind_some,nrun_add]
  let t := carryWord ks (pre (6*n+4) (4*b))
  have ht : ∃ a, t=pre 1 a := by
    cases ks with
    | nil => exact ⟨pre (6*n+3) (4*b),by dsimp [t,carryWord]; rw [←pre_add]; congr 1; omega⟩
    | cons u us => exact ⟨pre (6*u+1) (4*carryWord us (pre (6*n+4) (4*b))),by dsimp [t,carryWord]; rw [←pre_add]; congr 1; omega⟩
  obtain ⟨a,ha⟩ := ht
  change (nrun (14*j+23) (d0 (4*push110 (2*m+3) (frame k l)+3) (pre (6*j+8) (4*t)))).bind _ = _
  rw [ha,evenMerge,Option.bind_some]
  have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
  rw [hb,nrun_add]
  have h := carryFrom ks j (push110 1 (4*push110 (2*m+3) (frame k l)+3)) n b
  change nrun (carryCost ks+34*n+56) (d0 (frame j (push110 1 (4*push110 (2*m+3) (frame k l)+3))) (pre 3 t)) = _ at h
  rw [h,Option.bind_some,←push110_add,specialRestore]

#print axioms zeroTwoBridge
#print axioms zeroScan
#print axioms evenMerge
#print axioms specialRestore
end BB6.Agent14Holdout11
