import PackedHighCertificate

namespace CascadePeriodic.HighSharded
open CascadePeriodic

/-- A summary is certified without a low residue or an actual tape height.
    One odd integral endpoint will realize the whole represented reset word. -/
def Claim (s t : High) (q : Summary) : Prop :=
  Shape q ∧ ∀ h y : Nat, y%2=1 →
    Encloses (2*h+5) s.k scale s.lo s.hi →
    2^q.a*y=q.r*(2*h+5)+q.s*2^s.k+q.t →
    ∃ u, y=2*u+5 ∧ ResetPath q.steps h u ∧ t.k=s.k+q.d ∧
      Encloses y t.k scale t.lo t.hi

theorem claim_of_check (c : HighCert) (s t : High) (q : Summary)
    (hc : checkHigh s c=some (t,q)) : Claim s t q := by
  refine ⟨checkHigh_shape c s t q hc,?_⟩
  intro h y hy hg he
  exact checkHigh_sound c h y s t q hy hg he hc

/-- Composition is proved once, not by re-evaluating the full token tree. -/
theorem claim_join (s t u : High) (l r : Summary)
    (hl : Claim s t l) (hr : Claim t u r) : Claim s u (l.merge r) := by
  obtain ⟨hls,hla⟩ := hl
  obtain ⟨hrs,hra⟩ := hr
  refine ⟨shape_merge l r hls hrs,?_⟩
  intro h y hy hg he
  obtain ⟨m,hm,hleft,hright⟩ := split_congruence l r (2*h+5) y s.k hrs hy he
  obtain ⟨v,hv,hp,hk,hb⟩ := hla h m hm hg hleft
  rw [hv,←hk] at hright
  rw [hv] at hb
  obtain ⟨z,hz,hp',hk',hb'⟩ := hra v y hy hb hright
  exact ⟨z,hz,hp.append hp',by simp [Summary.merge]; omega,hb'⟩

deriving instance DecidableEq for High
deriving instance DecidableEq for Summary

structure Segment where
  start : High
  finish : High
  summary : Summary

def Segment.Good (p : Segment) : Prop := Claim p.start p.finish p.summary

theorem packed_claim_cert (p : Segment) (fuel count code : Nat)
    (h : checkHigh p.start (decodePacked fuel count code)=some (p.finish,p.summary)) :
    p.Good := claim_of_check _ _ _ _ h

def fastMerge (l r : Summary) : Summary :=
  ⟨l.a+r.a,l.d+r.d,l.r*r.r,r.r*l.s+(r.s <<< (l.a+l.d)),
    r.r*l.t+(r.t <<< l.a),l.steps+r.steps⟩

theorem fastMerge_eq_cert (l r : Summary) : fastMerge l r=l.merge r := by
  simp [fastMerge,Summary.merge,Nat.shiftLeft_eq,Nat.mul_comm]

def MergeOK (l r p : Segment) : Prop :=
  l.finish=r.start ∧ p.start=l.start ∧ p.finish=r.finish ∧
    p.summary=fastMerge l.summary r.summary

instance (l r p : Segment) : Decidable (MergeOK l r p) := by
  unfold MergeOK
  infer_instance

theorem merge_claim_cert (l r p : Segment) (hl : l.Good) (hr : r.Good)
    (he : MergeOK l r p) : p.Good := by
  obtain ⟨hm,hs,ht,hq⟩ := he
  unfold Segment.Good at *
  rw [←hm] at hr
  rw [hs,ht,hq,fastMerge_eq_cert]
  exact claim_join _ _ _ _ _ hl hr

/-- Root seam k=0, X=9. No division or full height is needed at any
    intermediate shard boundary, and only this final modulus is tested. -/
def rootNum (q : Summary) : Nat := q.r*9+q.s+q.t

def rootResidueOK (q : Summary) : Prop :=
  rootNum q%(1 <<< (q.a+1))=1 <<< q.a

instance (q : Summary) : Decidable (rootResidueOK q) := by
  unfold rootResidueOK
  infer_instance

theorem root_odd_integral_cert (q : Summary) (h : rootResidueOK q) :
    ∃ y, y%2=1 ∧ 2^q.a*y=rootNum q := by
  have hm : rootNum q%2^(q.a+1)=2^q.a := by
    simpa [rootResidueOK,Nat.shiftLeft_eq] using h
  have hlt : 2^q.a<2^(q.a+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨y,hy,ho,_⟩ := valuation_from_low (rootNum q) (2^q.a) (q.a+1) q.a
    (by omega) hm (Nat.mod_eq_of_lt hlt)
  exact ⟨y,ho,hy.symm⟩

private theorem fatal_nat_bound (N : Nat) : N+4≤4*2^N := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [Nat.pow_succ]
    have hp : 1≤2^N := Nat.one_le_pow _ _ (by decide)
    omega


/-- A successful final high-safe test excludes the endpoint fatal index
    as well, not only smaller levels. All claims use the original grammar. -/
theorem root_high_cutoff_cert (p : Segment) (hc : p.Good)
    (hstart : p.start=⟨0,9*scale,9*scale⟩)
    (hmod : rootResidueOK p.summary) (hfinish : highSafe p.finish)
    (j : Nat) (hj : j≤p.finish.k) :
    ¬ CascadeSweep.ReachC (2,0) (4*2^j-j-4,0) := by
  obtain ⟨y,hy,he⟩ := root_odd_integral_cert p.summary hmod
  unfold Segment.Good Claim at hc
  obtain ⟨_,hs⟩ := hc
  have hinit : Encloses (2*2+5) p.start.k scale p.start.lo p.start.hi := by
    rw [hstart]
    unfold Encloses
    decide
  have he' : 2^p.summary.a*y=p.summary.r*(2*2+5)+p.summary.s*2^p.start.k+p.summary.t := by
    rw [hstart]
    simpa [rootNum] using he
  obtain ⟨u,hu,hpath,_,hb⟩ := hs 2 y hy hinit he'
  rw [hu] at hb
  have hv := interval_nonfatal_band u p.finish.k scale p.finish.lo p.finish.hi _ _ hb
    (correction_sound p.finish.k 3 (by decide)).1
    (correction_sound p.finish.k 5 (by decide)).2 hfinish.1 hfinish.2
  have hlt : CascadeResetShield.fatal p.finish.k<u := by
    unfold Valid at hv
    unfold CascadeResetShield.fatal
    have hbnd := fatal_nat_bound p.finish.k
    omega
  exact source_fatal_exclusion_of_path u p.finish.k hpath.toShield hlt j hj

#print axioms packed_claim_cert
#print axioms fastMerge_eq_cert
#print axioms merge_claim_cert
#print axioms root_odd_integral_cert
#print axioms root_high_cutoff_cert

/-- A local exact-height checkpoint: the large affine equation and initial
    enclosure are checked independently, using shifts rather than constructing
    powers. The resulting path has no exposed affine summary. -/
def EndpointOK (p : Segment) (h u : Nat) : Prop :=
  (p.start.lo <<< p.start.k) ≤ ((2*h+5) <<< 64) ∧
  ((2*h+5) <<< 64) ≤ (p.start.hi <<< p.start.k) ∧
  ((2*u+5) <<< p.summary.a) =
    p.summary.r*(2*h+5)+(p.summary.s <<< p.start.k)+p.summary.t

instance (p : Segment) (h u : Nat) : Decidable (EndpointOK p h u) := by
  unfold EndpointOK
  infer_instance

theorem endpoint_path_cert (p : Segment) (h u : Nat)
    (hc : p.Good) (he : EndpointOK p h u) :
    CascadeResetShield.Path CascadeResetShield.Edge h u := by
  unfold EndpointOK at he
  obtain ⟨hl,hu,ha⟩ := he
  have hi : Encloses (2*h+5) p.start.k scale p.start.lo p.start.hi := by
    unfold Encloses scale
    simpa only [Nat.shiftLeft_eq] using And.intro hl hu
  have ha' : 2^p.summary.a*(2*u+5) =
      p.summary.r*(2*h+5)+p.summary.s*2^p.start.k+p.summary.t := by
    simpa only [Nat.shiftLeft_eq,Nat.mul_comm] using ha
  unfold Segment.Good Claim at hc
  obtain ⟨v,hv,hp,_,_⟩ := hc.2 h (2*u+5) (by omega) hi ha'
  have hv' : v=u := by omega
  subst v
  exact hp.toShield

/-- Prove the final height comparison inside the last independent shard,
    so the root module never has to compute large powers or affine products. -/
theorem endpoint_bound_sound (h k : Nat) (he : (4 <<< k)-k-4<h) :
    CascadeResetShield.fatal k < h := by
  simpa only [CascadeResetShield.fatal,Nat.shiftLeft_eq] using he

#print axioms endpoint_path_cert
#print axioms endpoint_bound_sound

end CascadePeriodic.HighSharded
