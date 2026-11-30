import AffineSplitSource

namespace BB6.Agent10.AffineSplit

/-- Certificate trees carry exact level bands separately from rounded enclosures. -/
inductive Cert (P : Nat) : Nat → Nat → Nat → Nat → Nat →
    Nat → Affine → Nat → Nat → Prop where
  | leaf {k xl m l u H d fl fu l1 u1 l2 u2 : Nat}
      (hlo : P*gate k<l*2^k)
      (hH : 0<H) (hm : H<m)
      (hv : ((xl+seam k)%2^m)%2^(H+1)=2^H)
      (hf : fl*2^k≤P*(2*k+5)) (hc : P*(2*k+5)≤fu*2^k)
      (hl : 2^H*l1≤3^(H-1)*(l+16*P+fl))
      (hu : 3^(H-1)*(u+16*P+fu)≤2^H*u1)
      (hgl : P*gate (k+d)≤l1*2^k)
      (hgu : u1*2^k<P*gate (k+d+1))
      (hrl : l2*2^d≤l1) (hru : u1≤u2*2^d) :
      Cert P k xl m l u 1 ⟨3^(H-1),3^(H-1)*(2*k+5),3^(H-1),H,k,k+d⟩ l2 u2
  | split {k xl m l u n1 n2 m1 m2 l1 u1 l2 u2 : Nat}
      {f g : Affine}
      (hm1 : m1≤m) (hm2 : f.h+m2≤m)
      (hk : f.k0=k) (hk' : k≤f.k1) (hg : g.k0=f.k1)
      (c1 : Cert P k (xl%2^m1) m1 l u n1 f l1 u1)
      (c2 : Cert P f.k1 ((f.p*xl+f.b+2^(f.k0+4)*f.c)/2^f.h%2^m2)
               m2 l1 u1 n2 g l2 u2) :
      Cert P k xl m l u (n1+n2) (f.join g) l2 u2

private theorem runBit_add_some (a b n m : Nat)
    (ha : CascadeFastReturn.runBit a n=some b) :
    CascadeFastReturn.runBit a (n+m)=CascadeFastReturn.runBit b m := by
  induction m with
  | zero => simpa [CascadeFastReturn.runBit] using ha
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega]
    simp only [CascadeFastReturn.runBit,ih]

theorem certificate_sound {P k xl m l u n l2 u2 : Nat} {f : Affine}
    (c : Cert P k xl m l u n f l2 u2) (hP : 0<P) (h : Nat)
    (hb : gate k≤2*h+5 ∧ 2*h+5<gate (k+1))
    (he : Encl P k l u (2*h+5))
    (hr : xl%2^m=(2*h+5)%2^m) :
    ∃ z, CascadeFastReturn.runBit h n=some z ∧ f.rel (2*h+5) (2*z+5) ∧
      Encl P f.k1 l2 u2 (2*z+5) ∧
      gate f.k1≤2*z+5 ∧ 2*z+5<gate (f.k1+1) := by
  induction c generalizing h with
  | @leaf k xl m l u H d fl fu l1 u1 l2 u2 hlo hH hm hv hf hc hl hu hgl hgu hrl hru =>
    have hlow := gate_nonfatal P k l u (2*h+5) (gate k) he hlo
    obtain ⟨z,hz,hrel⟩ := low_leaf_sound h k xl m H hlow hb.2 hr hH hm hv
    have hstep : 2^H*(2*z+5)=3^(H-1)*(2*h+5+16*2^k+(2*k+5)) := by
      unfold seam at hrel
      rw [show 2*h+5+16*2^k+(2*k+5)=2*h+5+(16*2^k+2*k+5) by omega]
      exact hrel
    have he1 := interval_step P k l u (2*h+5) (2*z+5) (3^(H-1)) H (2*k+5) fl fu l1 u1 he hf hc hstep hl hu
    have he2 := interval_rebase P k d l1 u1 l2 u2 (2*z+5) he1 hrl hru
    have hb2 := gate_band P k l1 u1 (2*z+5) (gate (k+d)) (gate (k+d+1)) hP he1 hgl hgu
    refine ⟨z,?_,?_,he2,hb2⟩
    · simpa [CascadeFastReturn.runBit] using hz
    · unfold Affine.rel
      dsimp
      rw [hstep,show k+4=k+4 by rfl,Nat.pow_add]
      grind
  | @split k xl m l u n1 n2 m1 m2 l1 u1 l2 u2 f g hm1 hm2 hk hk' hg c1 c2 ih1 ih2 =>
    have hr1 : (xl%2^m1)%2^m1=(2*h+5)%2^m1 := by
      have hd : 2^m1∣2^m := Nat.pow_dvd_pow 2 hm1
      have hh := congrArg (fun v : Nat => v%2^m1) hr
      simpa only [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod] using hh
    obtain ⟨y,hy,hf,he1,hb1⟩ := ih1 h hb he hr1
    have hr2 : xl%2^(f.h+m2)=(2*h+5)%2^(f.h+m2) := by
      have hd : 2^(f.h+m2)∣2^m := Nat.pow_dvd_pow 2 hm2
      have hh := congrArg (fun v : Nat => v%2^(f.h+m2)) hr
      simpa only [Nat.mod_mod_of_dvd _ hd] using hh
    have hmid := midpoint_residue f (2*h+5) (2*y+5) xl m2 hf hr2
    have hmid' : ((f.p*xl+f.b+2^(f.k0+4)*f.c)/2^f.h%2^m2)%2^m2=(2*y+5)%2^m2 := by simpa using hmid
    obtain ⟨z,hz,hgrel,he2,hb2⟩ := ih2 y hb1 he1 hmid'
    have hkg : f.k0≤g.k0 := by omega
    exact ⟨z,(runBit_add_some h y n1 n2 hy).trans hz,join_sound f g (2*h+5) (2*y+5) (2*z+5) hkg hf hgrel,he2,hb2⟩

#print axioms certificate_sound
end BB6.Agent10.AffineSplit
