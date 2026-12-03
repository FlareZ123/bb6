import PrimitiveClockReset
namespace BB6.Agent10.PrimitiveClock
open BB6Coverage

def x (h : Nat) := 2*h+5
def deficit (h k : Nat) := 8*2^k+k-h
def within (h k : Nat) := k+2-(deficit h k).log2

theorem deficit_pos {h k : Nat} (hb : Band h k) : 0<deficit h k := by
  have := hb.2
  unfold deficit
  omega

theorem within_le (h k : Nat) : within h k≤k+2 := by unfold within; omega

theorem within_fatal {h k : Nat} (hb : Band h k) (hf : Fatal h k) : within h k=0 := by
  have hp := deficit_pos hb
  have hl : 2^(k+2)≤deficit h k := by
    unfold deficit Fatal at *
    rw [Nat.pow_add]
    omega
  have hlog := (Nat.le_log2 (by omega : deficit h k ≠ 0)).2 hl
  unfold within
  omega

theorem exit_strict {h k : Nat} (hb : Band h k) : h<exitHeight h k := by
  have := hb.2
  unfold exitHeight
  omega

theorem exit_within {h k : Nat} (hb : Band h k) (hp : (h+k)%2=0)
    (hu : Band (exitHeight h k) k) : within (exitHeight h k) k=within h k+1 := by
  have hlow := band_low hb
  have hh := hb.2
  have hupos := deficit_pos hu
  have hd : deficit h k=2*deficit (exitHeight h k) k := by
    unfold deficit exitHeight
    omega
  have huLow := band_low hu
  have hstrict := exit_strict hb
  have hlinear := pow_linear k
  have hbound : deficit h k<2^(k+3) := by
    unfold deficit
    rw [Nat.pow_add]
    cases k with
    | zero => have huH := hu.2; simp [exitHeight] at huH; omega
    | succ k =>
      have hp := Nat.one_le_pow k 2 (by decide)
      rw [Nat.pow_succ] at *
      omega
  have hlog := (Nat.log2_lt (by omega : deficit h k ≠ 0)).2 hbound
  rw [hd,Nat.log2_two_mul (by omega)] at hlog
  unfold within
  rw [hd,Nat.log2_two_mul (by omega)]
  omega

def basePot (k : Nat) := 45*(k+2)*4^k
def sweepPot (h k : Nat) := basePot k+134*within h k*4^k

theorem basePot_mono {k l : Nat} (hle : k≤l) : basePot k≤basePot l := by
  unfold basePot
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 45 (by omega)) (Nat.pow_le_pow_right (by decide) hle)

theorem sweepPot_jump (h u k l : Nat) (hj : k<l) :
    sweepPot h k+134*4^k≤sweepPot u l := by
  have hw := Nat.mul_le_mul_right (4^k) (Nat.mul_le_mul_left 134 (within_le h k))
  have hm := basePot_mono (k:=k+1) (l:=l) (by omega)
  have hb : basePot k+134*(k+2)*4^k+134*4^k≤basePot (k+1) := by
    unfold basePot
    rw [Nat.pow_succ]
    generalize 4^k=p
    have he : 45*(k+1+2)*(p*4)=180*k*p+540*p := by grind
    have hf : 45*(k+2)*p+134*(k+2)*p+134*p=179*k*p+492*p := by grind
    rw [he,hf]
    have hp : 179*k*p≤180*k*p := Nat.mul_le_mul_right p (Nat.mul_le_mul_right k (by decide))
    omega
  unfold sweepPot
  omega

theorem sweepPot_even {h k l : Nat} (hb : Band h k) (hp : (h+k)%2=0)
    (hu : Band (exitHeight h k) l) : sweepPot h k+134*4^k≤sweepPot (exitHeight h k) l := by
  have hle := band_mono hb hu (Nat.le_of_lt (exit_strict hb))
  by_cases he : k=l
  · subst l
    have hw := exit_within hb hp hu
    unfold sweepPot
    rw [hw]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega
  · exact sweepPot_jump _ _ _ _ (by omega)

def oddHeight (t d : Nat) := (drainX t d-5)/2

theorem odd_exit_x {h k t d : Nat} (hb : Band h k) (hp : (h+k)%2=1)
    (hq : exitHeight h k+3=2^t*d) (hd : d%2=1) :
    x (oddHeight t d)=drainX t d ∧ 3*x h≤2*x (oddHeight t d) ∧ h<oddHeight t d ∧ 8*2^k≤oddHeight t d := by
  have hg := drainX_ge t d
  have ho := drainX_odd t d hd
  have hl := band_low hb
  have hh := hb.2
  unfold exitHeight at hq
  unfold oddHeight x
  omega

theorem odd_exit_jump {h k l t d : Nat} (hb : Band h k) (hp : (h+k)%2=1)
    (hq : exitHeight h k+3=2^t*d) (hd : d%2=1) (hu : Band (oddHeight t d) l) : k<l := by
  obtain ⟨_,_,hs,hbig⟩ := odd_exit_x hb hp hq hd
  have hm := band_mono hb hu (Nat.le_of_lt hs)
  by_cases hn : k<l
  · exact hn
  · have he : k=l := by omega
    subst l
    have := hu.2
    omega

def potens (h k : Nat) := sweepPot h k+2*x h*x h

inductive Edge : Nat → Nat → Nat → Prop where
  | even (h k : Nat) (hb : Band h k) (hn : ¬Fatal h k) (hp : (h+k)%2=0) :
      Edge h (exitHeight h k) (coreClock h k)
  | odd (h k t d : Nat) (hb : Band h k) (hn : ¬Fatal h k) (hp : (h+k)%2=1)
      (hq : exitHeight h k+3=2^t*d) (hd : d%2=1) :
      Edge h (oddHeight t d) (coreClock h k+drainClock t d)

theorem edge_sound {h u c : Nat} (he : Edge h u c) : ticks c (C h 1)=some (C u 1) := by
  cases he with
  | even k hb hn hp => simpa [hp] using coreClock_sound hb hn
  | odd k t d hb hn hp hq hd =>
    have hc := coreClock_sound hb hn
    simp only [show (h+k)%2≠0 by omega,ite_false] at hc
    have hpos : 3≤2^t*d := by omega
    have hdr := drain_sound t d hd hpos
    rw [← hq,show exitHeight h k+3-3=exitHeight h k by omega] at hdr
    exact join hc hdr

theorem edge_positive {h u c : Nat} (he : Edge h u c) : 0<c := by
  cases he <;> simp [coreClock] <;> omega

theorem edge_exists {h k : Nat} (hb : Band h k) (hn : ¬Fatal h k) : ∃ u c, Edge h u c := by
  by_cases hp : (h+k)%2=0
  · exact ⟨_,_,Edge.even h k hb hn hp⟩
  · obtain ⟨t,d,hq,hd⟩ := factor_twos (exitHeight h k+3) (by omega)
    exact ⟨_,_,Edge.odd h k t d hb hn (by omega) hq hd⟩

theorem edge_potential {h u c k l : Nat} (he : Edge h u c) (hb : Band h k) (hu : Band u l) :
    c+potens h k≤potens u l := by
  cases he with
  | even k' hb' hn hp =>
    have heq := band_unique hb' hb
    subst k'
    have hs := sweepPot_even hb hp hu
    have hc := coreClock_bound hb
    have hx : x h≤x (exitHeight h k) := by have := exit_strict hb; unfold x; omega
    have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) hx
    unfold potens
    omega
  | odd k' t d hb' hn hp hq hd =>
    have heq := band_unique hb' hb
    subst k'
    have hj := odd_exit_jump hb hp hq hd hu
    have hs := sweepPot_jump h (oddHeight t d) k l hj
    have hc := coreClock_bound hb
    obtain ⟨hx,hr,_,_⟩ := odd_exit_x hb hp hq hd
    have hsq := Nat.mul_le_mul hr hr
    have h1 : (3*x h)*(3*x h)=9*(x h*x h) := by generalize x h=y; grind
    have h2 : (2*x (oddHeight t d))*(2*x (oddHeight t d))=4*(x (oddHeight t d)*x (oddHeight t d)) := by generalize x (oddHeight t d)=y; grind
    rw [h1,h2] at hsq
    have hd' := drain_bound t d
    rw [← hx] at hd'
    unfold potens
    simp only [Nat.mul_assoc] at *
    omega

inductive Reach : Nat → Nat → Prop where
  | refl (h : Nat) : Reach h h
  | cons {h u v c : Nat} : Edge h u c → Reach u v → Reach h v

def HaltsAt (s : Cfg) (n : Nat) : Prop := (ticks n s).isSome=true ∧ ticks (n+1) s=none

theorem halts_prefix {s v : Cfg} {n c : Nat} (hh : HaltsAt s n) (hp : ticks c s=some v) :
    c≤n ∧ HaltsAt v (n-c) := by
  have hle : c≤n := by
    by_cases hn : c≤n
    · exact hn
    have hc : c=(n+1)+(c-(n+1)) := by omega
    rw [hc,ticks_add,hh.2] at hp
    contradiction
  have he : n=c+(n-c) := by omega
  have he' : n+1=c+(n-c+1) := by omega
  refine ⟨hle,?_,?_⟩
  · have h := hh.1
    rw [he,ticks_add,hp] at h
    exact h
  · have h := hh.2
    rw [he',ticks_add,hp] at h
    exact h

theorem halts_at_unique {s : Cfg} {n m : Nat} (hn : HaltsAt s n) (hm : HaltsAt s m) : n=m := by
  rcases Nat.lt_trichotomy n m with h|h|h
  · have he : m=(n+1)+(m-(n+1)) := by omega
    have hh := hm.1
    rw [he,ticks_add,hn.2] at hh
    contradiction
  · exact h
  · have he : n=(m+1)+(n-(m+1)) := by omega
    have hh := hn.1
    rw [he,ticks_add,hm.2] at hh
    contradiction

theorem fatal_halts {h k : Nat} (hb : Band h k) (hf : Fatal h k) : HaltsAt (C h 1) (terminalClock h k) := by
  have hs := fatalClock_sound hb hf
  constructor
  · rw [hs]; rfl
  · rw [ticks_add,hs]; rfl

theorem halted_reset_bound (n h k : Nat) (hb : Band h k) (hh : HaltsAt (C h 1) n) :
    ∃ H N, Reach h H ∧ Band H N ∧ Fatal H N ∧ n+1+potens h k≤terminalClock H N+1+potens H N := by
  induction n using Nat.strongRecOn generalizing h k with
  | ind n ih =>
    by_cases hf : Fatal h k
    · have he := halts_at_unique hh (fatal_halts hb hf)
      exact ⟨h,k,Reach.refl h,hb,hf,by omega⟩
    · obtain ⟨u,c,he⟩ := edge_exists hb hf
      obtain ⟨hle,hhalt⟩ := halts_prefix hh (edge_sound he)
      have hc := edge_positive he
      obtain ⟨l,hu⟩ := band_exists u
      obtain ⟨H,N,hr,hB,hF,hbudget⟩ := ih (n-c) (by omega) u l hu hhalt
      have hp := edge_potential he hb hu
      exact ⟨H,N,Reach.cons he hr,hB,hF,by omega⟩

theorem fatal_pot_bound {h k : Nat} (hb : Band h k) (hf : Fatal h k) :
    potens h k≤(45*(k+2)+128)*4^k := by
  have hw := within_fatal hb hf
  have hx : x h≤8*2^k := by unfold Fatal at hf; unfold x; omega
  have hs := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) hx
  have he : 2*(8*2^k)*(8*2^k)=128*4^k := by
    rw [show 4^k=(2^k)*(2^k) by rw [← Nat.mul_pow]]
    generalize 2^k=p
    grind
  rw [he] at hs
  unfold potens sweepPot basePot
  rw [hw]
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.add_mul]
  omega

theorem blank_fatal_bound (n : Nat) (hh : HaltsAfter machine n) :
    ∃ H N, Reach 2 H ∧ Band H N ∧ Fatal H N ∧ n+2≤48*(N+6)*4^N := by
  have hhalt : HaltsAt (hr 0 z z) n := (halts_iff n).1 hh
  obtain ⟨hn,hres⟩ := halts_prefix hhalt rootReset
  have hb : Band 2 0 := by simp [Band]
  obtain ⟨H,N,hr,hB,hF,hbudget⟩ := halted_reset_bound (n-19) 2 0 hb hres
  have hp := fatal_pot_bound hB hF
  have ht := terminalClock_bound hB hF
  have hg : 1≤4^N := Nat.one_le_pow N 4 (by decide)
  refine ⟨H,N,hr,hB,hF,?_⟩
  have hbig : 20+50*4^N+(45*(N+2)+128)*4^N≤48*(N+6)*4^N := by
    generalize 4^N=p at hg ⊢
    have he : 50*p+(45*(N+2)+128)*p=45*N*p+268*p := by grind
    have hf : 48*(N+6)*p=48*N*p+288*p := by grind
    rw [Nat.add_assoc,he,hf]
    have hp : 45*N*p≤48*N*p := Nat.mul_le_mul_right p (Nat.mul_le_mul_right N (by decide))
    omega
  omega

#print axioms edge_sound
#print axioms edge_potential
#print axioms halted_reset_bound
#print axioms blank_fatal_bound
end BB6.Agent10.PrimitiveClock
