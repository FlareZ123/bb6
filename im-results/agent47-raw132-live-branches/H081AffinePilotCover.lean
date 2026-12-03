import H081ResidualCombined

namespace BB6Coverage.Agent47H081.Affine
open BB6Coverage Agent31Pump

def pilot_cert_0 : Certificate := ⟨⟨24,4,27,48⟩,⟨1,39,30⟩,⟨3,9,30⟩,[
  .even ⟨2,0,11⟩ ⟨0,0,0⟩ [] [⟨0,48,27⟩],
  .oddEnd ⟨0,24,13⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,14⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,13⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,13⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,6⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,7⟩ 0 [(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,36,20⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,6,3⟩ ⟨0,36,22⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,36,22⟩ ⟨0,3,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,39,23⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,9,6⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,39,23⟩ [(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,9,9⟩],
  .pairs ⟨0,39,25⟩ ⟨1,0,5⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,9,9⟩],
  .resetPos ⟨1,39,30⟩ 1 [] [⟨3,9,24⟩] false,
  .transfer ⟨0,0,0⟩ ⟨1,39,30⟩ [] [⟨3,9,27⟩],
  .resetPos ⟨1,39,30⟩ 0 [] [⟨3,9,27⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem pilot_cert_0_checked : pilot_cert_0.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold pilot_cert_0
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms pilot_cert_0_checked

def pilot_cert_1 : Certificate := ⟨⟨26,4,27,48⟩,⟨1,39,31⟩,⟨3,9,30⟩,[
  .even ⟨2,0,12⟩ ⟨0,0,0⟩ [] [⟨0,48,27⟩],
  .oddEnd ⟨0,24,13⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,14⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,13⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,13⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,6⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,7⟩ 0 [(⟨0,0,1⟩,⟨2,0,13⟩)] [⟨0,36,20⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,6,3⟩ ⟨0,36,22⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,36,22⟩ ⟨0,3,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,39,23⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,9,6⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,39,23⟩ [(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,9,9⟩],
  .pairs ⟨0,39,25⟩ ⟨1,0,6⟩ [] [⟨0,9,9⟩],
  .resetPos ⟨1,39,31⟩ 0 [] [⟨3,9,27⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem pilot_cert_1_checked : pilot_cert_1.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold pilot_cert_1
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms pilot_cert_1_checked


private theorem pilot_check_leaf (c : Cell) (cert : Certificate) (he : cert.cell=c) (hc : cert.check=true) :
    (CoverTree.leaf cert).check c=true := by simp [CoverTree.check,he,hc]
private theorem pilot_check_splitN (c : Cell) (lo hi : CoverTree)
    (hl : lo.check (c.splitN false)=true) (hh : hi.check (c.splitN true)=true) :
    (CoverTree.splitN lo hi).check c=true := by simp only [CoverTree.check,hl,hh,Bool.and_self]
private theorem pilot_check_splitM (c : Cell) (lo hi : CoverTree)
    (hl : lo.check (c.splitM false)=true) (hh : hi.check (c.splitM true)=true) :
    (CoverTree.splitM lo hi).check c=true := by simp only [CoverTree.check,hl,hh,Bool.and_self]

def pilotNode0 : CoverTree := .leaf pilot_cert_0
theorem pilotNode0_checked : pilotNode0.check ⟨24,4,27,48⟩=true :=
  pilot_check_leaf _ _ rfl pilot_cert_0_checked

def pilotNode1 : CoverTree := .splitM pilotNode0 CoverTree.openLeaf
theorem pilotNode1_checked : pilotNode1.check ⟨24,4,27,24⟩=true :=
  pilot_check_splitM _ _ _ (pilotNode0_checked) (rfl)

def pilotNode2 : CoverTree := .splitM pilotNode1 CoverTree.openLeaf
theorem pilotNode2_checked : pilotNode2.check ⟨24,4,27,12⟩=true :=
  pilot_check_splitM _ _ _ (pilotNode1_checked) (rfl)

def pilotNode3 : CoverTree := .splitM CoverTree.openLeaf pilotNode2
theorem pilotNode3_checked : pilotNode3.check ⟨24,4,21,6⟩=true :=
  pilot_check_splitM _ _ _ (rfl) (pilotNode2_checked)

def pilotNode4 : CoverTree := .splitM pilotNode3 CoverTree.openLeaf
theorem pilotNode4_checked : pilotNode4.check ⟨24,4,21,3⟩=true :=
  pilot_check_splitM _ _ _ (pilotNode3_checked) (rfl)

def pilotNode5 : CoverTree := .leaf pilot_cert_1
theorem pilotNode5_checked : pilotNode5.check ⟨26,4,27,48⟩=true :=
  pilot_check_leaf _ _ rfl pilot_cert_1_checked

def pilotNode6 : CoverTree := .splitM pilotNode5 CoverTree.openLeaf
theorem pilotNode6_checked : pilotNode6.check ⟨26,4,27,24⟩=true :=
  pilot_check_splitM _ _ _ (pilotNode5_checked) (rfl)

def pilotNode7 : CoverTree := .splitM pilotNode6 CoverTree.openLeaf
theorem pilotNode7_checked : pilotNode7.check ⟨26,4,27,12⟩=true :=
  pilot_check_splitM _ _ _ (pilotNode6_checked) (rfl)

def pilotNode8 : CoverTree := .splitM CoverTree.openLeaf pilotNode7
theorem pilotNode8_checked : pilotNode8.check ⟨26,4,21,6⟩=true :=
  pilot_check_splitM _ _ _ (rfl) (pilotNode7_checked)

def pilotNode9 : CoverTree := .splitM pilotNode8 CoverTree.openLeaf
theorem pilotNode9_checked : pilotNode9.check ⟨26,4,21,3⟩=true :=
  pilot_check_splitM _ _ _ (pilotNode8_checked) (rfl)

def pilotNode10 : CoverTree := .splitN pilotNode4 pilotNode9
theorem pilotNode10_checked : pilotNode10.check ⟨24,2,21,3⟩=true :=
  pilot_check_splitN _ _ _ (pilotNode4_checked) (pilotNode9_checked)

def pilotNode11 : CoverTree := .splitN CoverTree.openLeaf pilotNode10
theorem pilotNode11_checked : pilotNode11.check ⟨23,1,21,3⟩=true :=
  pilot_check_splitN _ _ _ (rfl) (pilotNode10_checked)

def pilotCover : CoverTree := pilotNode11
theorem pilotCover_checked : pilotCover.check rootCell=true := pilotNode11_checked

theorem pilot_cover_return (n m : Nat) (hb : BalancedPair n m)
    (hc : pilotCover.covered (n-23) ((m-21)/3)=true) : PairReturn n m :=
  root_covered_return pilotCover pilotCover_checked n m hb hc

#print axioms pilot_cover_return
end BB6Coverage.Agent47H081.Affine
