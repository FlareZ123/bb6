import AffineExecutable

namespace BB6.Agent10.AffineSplit

deriving instance DecidableEq for Affine

/-- All data in a shard are supplied by an untrusted generator.
    The kernel checks each independent certificate and each merge. -/
structure Segment where
  k : Nat
  xl : Nat
  m : Nat
  l : Nat
  u : Nat
  n : Nat
  f : Affine
  lo : Nat
  hi : Nat

def Segment.Good (p : Nat) (a : Segment) : Prop :=
  Cert (2^p) a.k a.xl a.m a.l a.u a.n a.f a.lo a.hi

def evalSegment (p fuel : Nat) (a : Segment) : Option (Affine × Nat × Nat) :=
  (check p fuel a.k a.xl a.m a.l a.u a.n).map
    (fun c => (c.f,c.lo,c.hi))

theorem shard_cert (p fuel : Nat) (a : Segment)
    (h : evalSegment p fuel a = some (a.f,a.lo,a.hi)) : a.Good p := by
  unfold evalSegment at h
  cases hc : check p fuel a.k a.xl a.m a.l a.u a.n with
  | none => simp [hc] at h
  | some c =>
    have he : (c.f,c.lo,c.hi) = (a.f,a.lo,a.hi) := by
      simpa only [hc,Option.map_some,Option.some.injEq] using h
    have hf := congrArg Prod.fst he
    have hlo := congrArg (fun x : Affine × Nat × Nat => x.2.1) he
    have hhi := congrArg (fun x : Affine × Nat × Nat => x.2.2) he
    change c.f=a.f at hf
    change c.lo=a.lo at hlo
    change c.hi=a.hi at hhi
    unfold Segment.Good
    rw [←hf,←hlo,←hhi]
    exact c.cert

/-- All large powers of two in the merge checker are evaluated as shifts.
    This avoids the exponentiation threshold of the monolithic evaluator. -/
def fastMid (f : Affine) (xl m : Nat) : Nat :=
  let bits := f.h+m
  let c := if bits≤f.k0+4 then 0 else
    (f.c%(1 <<< (bits-(f.k0+4)))) <<< (f.k0+4)
  ((f.p*(xl%(1 <<< bits))+f.b+c)%(1 <<< bits)) >>> f.h

theorem fastMid_eq (f : Affine) (xl m : Nat) :
    fastMid f xl m=midpointLow f xl m := by
  simp [fastMid,midpointLow,lowHigh,Nat.shiftLeft_eq]

def MergeOK (a b c : Segment) : Prop :=
  a.k=c.k ∧ a.xl=c.xl%(1 <<< a.m) ∧ a.l=c.l ∧ a.u=c.u ∧
  a.m≤c.m ∧ a.f.h+b.m≤c.m ∧ a.f.k0=c.k ∧ c.k≤a.f.k1 ∧
  b.k=a.f.k1 ∧ b.f.k0=a.f.k1 ∧
  b.xl=fastMid a.f c.xl b.m ∧ b.l=a.lo ∧ b.u=a.hi ∧
  c.n=a.n+b.n ∧ c.f=fastJoin a.f b.f ∧ c.lo=b.lo ∧ c.hi=b.hi

instance (a b c : Segment) : Decidable (MergeOK a b c) := by
  unfold MergeOK
  infer_instance

theorem merge_cert (p : Nat) (a b c : Segment)
    (ha : a.Good p) (hb : b.Good p) (h : MergeOK a b c) : c.Good p := by
  rcases h with ⟨hak,hax,hal,hau,hm1,hm2,hfk,hmono,hbk,hgk,hbx,hbl,hbu,
    hn,hf,hlo,hhi⟩
  have ha' : Cert (2^p) c.k (c.xl%2^a.m) a.m c.l c.u a.n a.f a.lo a.hi := by
    unfold Segment.Good at ha
    rw [hak,hax,hal,hau,Nat.shiftLeft_eq,Nat.one_mul] at ha
    exact ha
  have hb' : Cert (2^p) a.f.k1
      ((a.f.p*c.xl+a.f.b+2^(a.f.k0+4)*a.f.c)/2^a.f.h%2^b.m)
      b.m a.lo a.hi b.n b.f b.lo b.hi := by
    unfold Segment.Good at hb
    rw [hbk,hbx,hbl,hbu,fastMid_eq,midpointLow_eq] at hb
    exact hb
  unfold Segment.Good
  rw [hn,hf,hlo,hhi,fastJoin_eq]
  exact Cert.split hm1 hm2 hfk hmono hgk ha' hb'

theorem root_shard_cutoff (a : Segment) (hc : a.Good 60)
    (hk : a.k=0) (hx : a.xl=9)
    (hl : a.l=9*2^60) (hu : a.u=9*2^60)
    (j : Nat) (hj : j<a.f.k1) :
    ¬ CascadeSweep.ReachC (2,0) (4*2^j-j-4,0) := by
  unfold Segment.Good at hc
  rw [hk,hx,hl,hu] at hc
  obtain ⟨z,hz,_,_,hlo,_⟩ := certificate_sound hc (by decide) 2
    (by decide) (by unfold Encl; decide) (by rfl)
  exact endpoint_fatal_exclusion a.n a.f.k1 j z hz hlo hj j (Nat.le_refl j)

#print axioms shard_cert
#print axioms fastMid_eq
#print axioms merge_cert
#print axioms root_shard_cutoff

end BB6.Agent10.AffineSplit
