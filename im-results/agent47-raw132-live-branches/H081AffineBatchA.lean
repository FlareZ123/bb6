import H081AffineTrace

namespace BB6Coverage.Agent47H081.Affine

def cert_0 : Certificate := ⟨⟨24,4,27,48⟩,⟨1,39,30⟩,⟨3,9,30⟩,[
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
theorem cert_0_checked : cert_0.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_0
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

#print axioms cert_0_checked

def cert_1 : Certificate := ⟨⟨26,4,27,48⟩,⟨1,39,31⟩,⟨3,9,30⟩,[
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
theorem cert_1_checked : cert_1.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_1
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

#print axioms cert_1_checked

def cert_2 : Certificate := ⟨⟨26,16,33,48⟩,⟨13,39,58⟩,⟨3,9,21⟩,[
  .even ⟨8,0,12⟩ ⟨0,0,0⟩ [] [⟨0,48,33⟩],
  .oddEnd ⟨0,24,16⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,17⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,8⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,36,23⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,12,8⟩ [(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,36,26⟩,⟨0,0,3⟩],
  .pairs ⟨0,12,8⟩ ⟨4,0,6⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,26⟩,⟨0,0,3⟩],
  .resetPos ⟨4,12,14⟩ 1 [] [⟨12,36,44⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,14⟩ [] [⟨12,36,47⟩,⟨0,0,3⟩],
  .resetPos ⟨4,12,14⟩ 0 [] [⟨12,36,47⟩,⟨0,0,3⟩] false,
  .even ⟨2,6,6⟩ ⟨0,0,0⟩ [] [⟨12,36,50⟩,⟨0,0,3⟩],
  .even ⟨6,18,24⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨6,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨6,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨3,9,11⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨3,9,12⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨9,27,37⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,9,12⟩ [(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨9,27,40⟩,⟨0,0,6⟩],
  .pairs ⟨3,9,12⟩ ⟨1,3,3⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,27,40⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,15⟩ 1 [] [⟨12,36,49⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,15⟩ [] [⟨12,36,52⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,15⟩ 0 [] [⟨12,36,52⟩,⟨0,0,6⟩] false,
  .oddInner ⟨2,6,7⟩ ⟨12,36,54⟩ ⟨0,0,0⟩ [] [⟨0,0,6⟩],
  .pairs ⟨12,36,54⟩ ⟨1,3,4⟩ [] [⟨0,0,6⟩],
  .resetPos ⟨13,39,58⟩ 0 [] [⟨3,9,18⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_2_checked : cert_2.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_2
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_2_checked

def cert_3 : Certificate := ⟨⟨34,16,57,48⟩,⟨13,39,84⟩,⟨3,9,27⟩,[
  .even ⟨8,0,16⟩ ⟨0,0,0⟩ [] [⟨0,48,57⟩],
  .oddEnd ⟨0,24,28⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,29⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,28⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,28⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,13⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,14⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,36,41⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,12,14⟩ [(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,36,44⟩,⟨0,0,3⟩],
  .pairs ⟨0,12,14⟩ ⟨4,0,8⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,44⟩,⟨0,0,3⟩],
  .resetPos ⟨4,12,22⟩ 1 [] [⟨12,36,68⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,22⟩ [] [⟨12,36,71⟩,⟨0,0,3⟩],
  .resetPos ⟨4,12,22⟩ 0 [] [⟨12,36,71⟩,⟨0,0,3⟩] false,
  .even ⟨2,6,10⟩ ⟨0,0,0⟩ [] [⟨12,36,74⟩,⟨0,0,3⟩],
  .even ⟨6,18,36⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,37⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,37⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,37⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,37⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨6,18,37⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨6,18,36⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨6,18,36⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨3,9,17⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨3,9,18⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [⟨9,27,55⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,9,18⟩ [(⟨0,0,1⟩,⟨2,6,11⟩)] [⟨9,27,58⟩,⟨0,0,6⟩],
  .pairs ⟨3,9,18⟩ ⟨1,3,5⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,27,58⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,23⟩ 1 [] [⟨12,36,73⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,23⟩ [] [⟨12,36,76⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,23⟩ 0 [] [⟨12,36,76⟩,⟨0,0,6⟩] false,
  .oddInner ⟨2,6,11⟩ ⟨12,36,78⟩ ⟨0,0,0⟩ [] [⟨0,0,6⟩],
  .pairs ⟨12,36,78⟩ ⟨1,3,6⟩ [] [⟨0,0,6⟩],
  .resetPos ⟨13,39,84⟩ 0 [] [⟨3,9,24⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_3_checked : cert_3.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_3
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_3_checked

def cert_4 : Certificate := ⟨⟨30,16,45,48⟩,⟨13,39,71⟩,⟨3,9,24⟩,[
  .even ⟨8,0,14⟩ ⟨0,0,0⟩ [] [⟨0,48,45⟩],
  .oddEnd ⟨0,24,22⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,23⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,10⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,11⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,36,32⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,12,11⟩ [(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,36,35⟩,⟨0,0,3⟩],
  .pairs ⟨0,12,11⟩ ⟨4,0,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,35⟩,⟨0,0,3⟩],
  .resetPos ⟨4,12,18⟩ 1 [] [⟨12,36,56⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,18⟩ [] [⟨12,36,59⟩,⟨0,0,3⟩],
  .resetPos ⟨4,12,18⟩ 0 [] [⟨12,36,59⟩,⟨0,0,3⟩] false,
  .even ⟨2,6,8⟩ ⟨0,0,0⟩ [] [⟨12,36,62⟩,⟨0,0,3⟩],
  .even ⟨6,18,30⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨6,18,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨6,18,30⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨6,18,30⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨3,9,14⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨3,9,15⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,9⟩)] [⟨9,27,46⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,9,15⟩ [(⟨0,0,1⟩,⟨2,6,9⟩)] [⟨9,27,49⟩,⟨0,0,6⟩],
  .pairs ⟨3,9,15⟩ ⟨1,3,4⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,27,49⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,19⟩ 1 [] [⟨12,36,61⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,19⟩ [] [⟨12,36,64⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,19⟩ 0 [] [⟨12,36,64⟩,⟨0,0,6⟩] false,
  .oddInner ⟨2,6,9⟩ ⟨12,36,66⟩ ⟨0,0,0⟩ [] [⟨0,0,6⟩],
  .pairs ⟨12,36,66⟩ ⟨1,3,5⟩ [] [⟨0,0,6⟩],
  .resetPos ⟨13,39,71⟩ 0 [] [⟨3,9,21⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_4_checked : cert_4.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_4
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_4_checked

def cert_5 : Certificate := ⟨⟨38,16,21,48⟩,⟨13,39,58⟩,⟨3,9,21⟩,[
  .even ⟨8,0,18⟩ ⟨0,0,0⟩ [] [⟨0,48,21⟩],
  .oddEnd ⟨0,24,10⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,11⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,4⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,5⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)] [⟨0,36,14⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,12,5⟩ [(⟨0,0,1⟩,⟨8,0,19⟩)] [⟨0,36,17⟩,⟨0,0,3⟩],
  .pairs ⟨0,12,5⟩ ⟨4,0,9⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,17⟩,⟨0,0,3⟩],
  .resetPos ⟨4,12,14⟩ 1 [] [⟨12,36,44⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,14⟩ [] [⟨12,36,47⟩,⟨0,0,3⟩],
  .resetPos ⟨4,12,14⟩ 0 [] [⟨12,36,47⟩,⟨0,0,3⟩] false,
  .even ⟨2,6,6⟩ ⟨0,0,0⟩ [] [⟨12,36,50⟩,⟨0,0,3⟩],
  .even ⟨6,18,24⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨6,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨6,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨3,9,11⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨3,9,12⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨9,27,37⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,9,12⟩ [(⟨0,0,1⟩,⟨2,6,7⟩)] [⟨9,27,40⟩,⟨0,0,6⟩],
  .pairs ⟨3,9,12⟩ ⟨1,3,3⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,27,40⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,15⟩ 1 [] [⟨12,36,49⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,15⟩ [] [⟨12,36,52⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,15⟩ 0 [] [⟨12,36,52⟩,⟨0,0,6⟩] false,
  .oddInner ⟨2,6,7⟩ ⟨12,36,54⟩ ⟨0,0,0⟩ [] [⟨0,0,6⟩],
  .pairs ⟨12,36,54⟩ ⟨1,3,4⟩ [] [⟨0,0,6⟩],
  .resetPos ⟨13,39,58⟩ 0 [] [⟨3,9,18⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_5_checked : cert_5.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_5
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_5_checked

def cert_6 : Certificate := ⟨⟨28,16,51,48⟩,⟨13,39,65⟩,⟨3,9,24⟩,[
  .even ⟨8,0,13⟩ ⟨0,0,0⟩ [] [⟨0,48,51⟩],
  .oddEnd ⟨0,24,25⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,26⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,12⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,13⟩ 0 [(⟨0,0,1⟩,⟨8,0,14⟩)] [⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,6,6⟩ ⟨0,36,40⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,36,40⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,39,43⟩ 2 [(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,9,12⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,6⟩ [] [⟨0,39,43⟩,⟨0,9,15⟩],
  .resetPos ⟨4,0,7⟩ 0 [] [⟨12,39,61⟩,⟨0,9,15⟩] false,
  .oddInner ⟨2,0,3⟩ ⟨12,39,63⟩ ⟨0,0,0⟩ [] [⟨0,9,15⟩],
  .pairs ⟨12,39,63⟩ ⟨1,0,2⟩ [] [⟨0,9,15⟩],
  .resetPos ⟨13,39,65⟩ 0 [] [⟨3,9,21⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_6_checked : cert_6.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_6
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

#print axioms cert_6_checked

def cert_7 : Certificate := ⟨⟨36,16,51,48⟩,⟨13,39,71⟩,⟨3,9,27⟩,[
  .even ⟨8,0,17⟩ ⟨0,0,0⟩ [] [⟨0,48,51⟩],
  .oddEnd ⟨0,24,25⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,26⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,12⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,13⟩ 0 [(⟨0,0,1⟩,⟨8,0,18⟩)] [⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,6,6⟩ ⟨0,36,40⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,36,40⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,39,43⟩ 2 [(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,9,12⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,8⟩ [] [⟨0,39,43⟩,⟨0,9,15⟩],
  .resetPos ⟨4,0,9⟩ 0 [] [⟨12,39,67⟩,⟨0,9,15⟩] false,
  .oddInner ⟨2,0,4⟩ ⟨12,39,69⟩ ⟨0,0,0⟩ [] [⟨0,9,15⟩],
  .pairs ⟨12,39,69⟩ ⟨1,0,2⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,9,15⟩],
  .resetPos ⟨13,39,71⟩ 1 [] [⟨3,9,21⟩] false,
  .transfer ⟨0,0,0⟩ ⟨13,39,71⟩ [] [⟨3,9,24⟩],
  .resetPos ⟨13,39,71⟩ 0 [] [⟨3,9,24⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_7_checked : cert_7.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_7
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_7_checked

def cert_8 : Certificate := ⟨⟨30,16,51,48⟩,⟨13,39,68⟩,⟨3,9,24⟩,[
  .even ⟨8,0,14⟩ ⟨0,0,0⟩ [] [⟨0,48,51⟩],
  .oddEnd ⟨0,24,25⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,26⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,12⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,13⟩ 0 [(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,6,6⟩ ⟨0,36,40⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,14⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,36,40⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,39,43⟩ 2 [(⟨0,0,1⟩,⟨8,0,14⟩)] [⟨0,9,12⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,6⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,39,43⟩,⟨0,9,15⟩],
  .resetPos ⟨4,0,7⟩ 1 [] [⟨12,39,61⟩,⟨0,9,15⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,0,7⟩ [] [⟨12,39,64⟩,⟨0,9,15⟩],
  .resetPos ⟨4,0,7⟩ 0 [] [⟨12,39,64⟩,⟨0,9,15⟩] false,
  .oddInner ⟨2,0,3⟩ ⟨12,39,66⟩ ⟨0,0,0⟩ [] [⟨0,9,15⟩],
  .pairs ⟨12,39,66⟩ ⟨1,0,2⟩ [] [⟨0,9,15⟩],
  .resetPos ⟨13,39,68⟩ 0 [] [⟨3,9,21⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_8_checked : cert_8.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_8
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_8_checked

def cert_9 : Certificate := ⟨⟨38,16,51,48⟩,⟨13,39,74⟩,⟨3,9,27⟩,[
  .even ⟨8,0,18⟩ ⟨0,0,0⟩ [] [⟨0,48,51⟩],
  .oddEnd ⟨0,24,25⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,26⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,12⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,19⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,13⟩ 0 [(⟨0,0,1⟩,⟨8,0,19⟩)] [⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,6,6⟩ ⟨0,36,40⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,18⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,36,40⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,39,43⟩ 2 [(⟨0,0,1⟩,⟨8,0,18⟩)] [⟨0,9,12⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,8⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,39,43⟩,⟨0,9,15⟩],
  .resetPos ⟨4,0,9⟩ 1 [] [⟨12,39,67⟩,⟨0,9,15⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,0,9⟩ [] [⟨12,39,70⟩,⟨0,9,15⟩],
  .resetPos ⟨4,0,9⟩ 0 [] [⟨12,39,70⟩,⟨0,9,15⟩] false,
  .oddInner ⟨2,0,4⟩ ⟨12,39,72⟩ ⟨0,0,0⟩ [] [⟨0,9,15⟩],
  .pairs ⟨12,39,72⟩ ⟨1,0,2⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,9,15⟩],
  .resetPos ⟨13,39,74⟩ 1 [] [⟨3,9,21⟩] false,
  .transfer ⟨0,0,0⟩ ⟨13,39,74⟩ [] [⟨3,9,24⟩],
  .resetPos ⟨13,39,74⟩ 0 [] [⟨3,9,24⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_9_checked : cert_9.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_9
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_9_checked

def cert_10 : Certificate := ⟨⟨24,4,183,192⟩,⟨1,129,135⟩,⟨3,63,87⟩,[
  .even ⟨2,0,11⟩ ⟨0,0,0⟩ [] [⟨0,192,183⟩],
  .oddEnd ⟨0,96,91⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,96,92⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,96,91⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,96,91⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,48,45⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,48,46⟩ 0 [(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,144,137⟩,⟨0,0,3⟩] false,
  .even ⟨0,24,22⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,144,140⟩,⟨0,0,3⟩],
  .even ⟨0,72,69⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,72,69⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨0,72,69⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨0,36,34⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨0,36,35⟩ 0 [(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,108,106⟩,⟨0,0,6⟩] false,
  .oddInner ⟨0,18,17⟩ ⟨0,108,108⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,0,6⟩],
  .pairs ⟨0,108,108⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,0,6⟩],
  .resetPos ⟨0,117,116⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,27,30⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,117,116⟩ [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,27,33⟩],
  .pairs ⟨0,117,118⟩ ⟨0,12,10⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,27,33⟩],
  .resetPos ⟨0,129,128⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,63,63⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,129,128⟩ [(⟨0,0,1⟩,⟨2,0,11⟩)] [⟨0,63,66⟩],
  .pairs ⟨0,129,130⟩ ⟨1,0,5⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,63,66⟩],
  .resetPos ⟨1,129,135⟩ 1 [] [⟨3,63,81⟩] false,
  .transfer ⟨0,0,0⟩ ⟨1,129,135⟩ [] [⟨3,63,84⟩],
  .resetPos ⟨1,129,135⟩ 0 [] [⟨3,63,84⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_10_checked : cert_10.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_10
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

#print axioms cert_10_checked

def cert_11 : Certificate := ⟨⟨26,4,183,192⟩,⟨1,129,136⟩,⟨3,63,87⟩,[
  .even ⟨2,0,12⟩ ⟨0,0,0⟩ [] [⟨0,192,183⟩],
  .oddEnd ⟨0,96,91⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,96,92⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,96,91⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,96,91⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,48,45⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,13⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,48,46⟩ 0 [(⟨0,0,1⟩,⟨2,0,13⟩)] [⟨0,144,137⟩,⟨0,0,3⟩] false,
  .even ⟨0,24,22⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,144,140⟩,⟨0,0,3⟩],
  .even ⟨0,72,69⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,72,70⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,72,69⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨0,72,69⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨0,36,34⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨0,36,35⟩ 0 [(⟨0,0,1⟩,⟨0,24,22⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,108,106⟩,⟨0,0,6⟩] false,
  .oddInner ⟨0,18,17⟩ ⟨0,108,108⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,6⟩],
  .pairs ⟨0,108,108⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,0,6⟩],
  .resetPos ⟨0,117,116⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,27,30⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,117,116⟩ [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,27,33⟩],
  .pairs ⟨0,117,118⟩ ⟨0,12,10⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,27,33⟩],
  .resetPos ⟨0,129,128⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,63,63⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,129,128⟩ [(⟨0,0,1⟩,⟨2,0,12⟩)] [⟨0,63,66⟩],
  .pairs ⟨0,129,130⟩ ⟨1,0,6⟩ [] [⟨0,63,66⟩],
  .resetPos ⟨1,129,136⟩ 0 [] [⟨3,63,84⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_11_checked : cert_11.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_11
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

#print axioms cert_11_checked

def cert_12 : Certificate := ⟨⟨24,16,63,48⟩,⟨4,12,28⟩,⟨12,36,78⟩,[
  .even ⟨8,0,11⟩ ⟨0,0,0⟩ [] [⟨0,48,63⟩],
  .oddEnd ⟨0,24,31⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,32⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,15⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,16⟩ 0 [(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,36,47⟩,⟨0,0,3⟩] false,
  .even ⟨0,6,7⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,36,50⟩,⟨0,0,3⟩],
  .even ⟨0,18,24⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,11⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨0,9,12⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,27,37⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,12⟩ [(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .pairs ⟨0,9,12⟩ ⟨0,3,3⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .resetPos ⟨0,12,15⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,36,49⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,12,15⟩ [(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,36,52⟩,⟨0,0,6⟩],
  .pairs ⟨0,12,17⟩ ⟨4,0,5⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,52⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,22⟩ 1 [] [⟨12,36,67⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,22⟩ [] [⟨12,36,70⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,22⟩ 0 [] [⟨12,36,70⟩,⟨0,0,6⟩] false,
  .even ⟨2,6,10⟩ ⟨0,0,0⟩ [] [⟨12,36,73⟩,⟨0,0,6⟩],
  .oddInner ⟨6,18,36⟩ ⟨0,0,5⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [],
  .pairs ⟨0,0,5⟩ ⟨3,9,18⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [],
  .resetPos ⟨3,9,23⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,6,11⟩)] [⟨9,27,54⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,9,23⟩ [(⟨0,0,1⟩,⟨2,6,11⟩)] [⟨9,27,57⟩],
  .pairs ⟨3,9,23⟩ ⟨1,3,5⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,27,57⟩],
  .resetPos ⟨4,12,28⟩ 1 [] [⟨12,36,72⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,28⟩ [] [⟨12,36,75⟩],
  .resetPos ⟨4,12,28⟩ 0 [] [⟨12,36,75⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_12_checked : cert_12.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_12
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_12_checked

def cert_13 : Certificate := ⟨⟨28,16,63,48⟩,⟨13,39,81⟩,⟨3,9,27⟩,[
  .even ⟨8,0,13⟩ ⟨0,0,0⟩ [] [⟨0,48,63⟩],
  .oddEnd ⟨0,24,31⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,32⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,15⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,14⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,16⟩ 0 [(⟨0,0,1⟩,⟨8,0,14⟩)] [⟨0,36,47⟩,⟨0,0,3⟩] false,
  .even ⟨0,6,7⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,36,50⟩,⟨0,0,3⟩],
  .even ⟨0,18,24⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,11⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨0,9,12⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,27,37⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,12⟩ [(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .pairs ⟨0,9,12⟩ ⟨0,3,3⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .resetPos ⟨0,12,15⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,36,49⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,12,15⟩ [(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,36,52⟩,⟨0,0,6⟩],
  .pairs ⟨0,12,17⟩ ⟨4,0,6⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,52⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,23⟩ 1 [] [⟨12,36,70⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,23⟩ [] [⟨12,36,73⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,23⟩ 0 [] [⟨12,36,73⟩,⟨0,0,6⟩] false,
  .oddInner ⟨2,6,11⟩ ⟨12,36,75⟩ ⟨0,0,0⟩ [] [⟨0,0,6⟩],
  .pairs ⟨12,36,75⟩ ⟨1,3,6⟩ [] [⟨0,0,6⟩],
  .resetPos ⟨13,39,81⟩ 0 [] [⟨3,9,24⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_13_checked : cert_13.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_13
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

#print axioms cert_13_checked

def cert_14 : Certificate := ⟨⟨36,16,63,48⟩,⟨13,39,87⟩,⟨3,9,30⟩,[
  .even ⟨8,0,17⟩ ⟨0,0,0⟩ [] [⟨0,48,63⟩],
  .oddEnd ⟨0,24,31⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,32⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,15⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,18⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,16⟩ 0 [(⟨0,0,1⟩,⟨8,0,18⟩)] [⟨0,36,47⟩,⟨0,0,3⟩] false,
  .even ⟨0,6,7⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,36,50⟩,⟨0,0,3⟩],
  .even ⟨0,18,24⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,11⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨0,9,12⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,27,37⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,12⟩ [(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .pairs ⟨0,9,12⟩ ⟨0,3,3⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .resetPos ⟨0,12,15⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,36,49⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,12,15⟩ [(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,36,52⟩,⟨0,0,6⟩],
  .pairs ⟨0,12,17⟩ ⟨4,0,8⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,52⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,25⟩ 1 [] [⟨12,36,76⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,12,25⟩ [] [⟨12,36,79⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,25⟩ 0 [] [⟨12,36,79⟩,⟨0,0,6⟩] false,
  .oddInner ⟨2,6,12⟩ ⟨12,36,81⟩ ⟨0,0,0⟩ [] [⟨0,0,6⟩],
  .pairs ⟨12,36,81⟩ ⟨1,3,6⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,0,6⟩],
  .resetPos ⟨13,39,87⟩ 1 [] [⟨3,9,24⟩] false,
  .transfer ⟨0,0,0⟩ ⟨13,39,87⟩ [] [⟨3,9,27⟩],
  .resetPos ⟨13,39,87⟩ 0 [] [⟨3,9,27⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_14_checked : cert_14.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_14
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_14_checked

def cert_15 : Certificate := ⟨⟨26,16,63,48⟩,⟨13,39,78⟩,⟨3,9,27⟩,[
  .even ⟨8,0,12⟩ ⟨0,0,0⟩ [] [⟨0,48,63⟩],
  .oddEnd ⟨0,24,31⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,32⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,15⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,16⟩ 0 [(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,36,47⟩,⟨0,0,3⟩] false,
  .even ⟨0,6,7⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,36,50⟩,⟨0,0,3⟩],
  .even ⟨0,18,24⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,11⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨0,9,12⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,27,37⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,12⟩ [(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .pairs ⟨0,9,12⟩ ⟨0,3,3⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .resetPos ⟨0,12,15⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,36,49⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,12,15⟩ [(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,36,52⟩,⟨0,0,6⟩],
  .pairs ⟨0,12,17⟩ ⟨4,0,6⟩ [] [⟨0,36,52⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,23⟩ 0 [] [⟨12,36,70⟩,⟨0,0,6⟩] false,
  .oddInner ⟨2,6,11⟩ ⟨12,36,72⟩ ⟨0,0,0⟩ [] [⟨0,0,6⟩],
  .pairs ⟨12,36,72⟩ ⟨1,3,6⟩ [] [⟨0,0,6⟩],
  .resetPos ⟨13,39,78⟩ 0 [] [⟨3,9,24⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_15_checked : cert_15.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_15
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

#print axioms cert_15_checked

def cert_16 : Certificate := ⟨⟨34,16,63,48⟩,⟨13,39,84⟩,⟨3,9,30⟩,[
  .even ⟨8,0,16⟩ ⟨0,0,0⟩ [] [⟨0,48,63⟩],
  .oddEnd ⟨0,24,31⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,24,32⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,24,31⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,15⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,16⟩ 0 [(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,36,47⟩,⟨0,0,3⟩] false,
  .even ⟨0,6,7⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,36,50⟩,⟨0,0,3⟩],
  .even ⟨0,18,24⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨0,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,11⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨0,9,12⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,27,37⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,12⟩ [(⟨0,0,1⟩,⟨0,6,7⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .pairs ⟨0,9,12⟩ ⟨0,3,3⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,27,40⟩,⟨0,0,6⟩],
  .resetPos ⟨0,12,15⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,36,49⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,2⟩ ⟨0,12,15⟩ [(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,36,52⟩,⟨0,0,6⟩],
  .pairs ⟨0,12,17⟩ ⟨4,0,8⟩ [] [⟨0,36,52⟩,⟨0,0,6⟩],
  .resetPos ⟨4,12,25⟩ 0 [] [⟨12,36,76⟩,⟨0,0,6⟩] false,
  .oddInner ⟨2,6,12⟩ ⟨12,36,78⟩ ⟨0,0,0⟩ [] [⟨0,0,6⟩],
  .pairs ⟨12,36,78⟩ ⟨1,3,6⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,0,6⟩],
  .resetPos ⟨13,39,84⟩ 1 [] [⟨3,9,24⟩] false,
  .transfer ⟨0,0,0⟩ ⟨13,39,84⟩ [] [⟨3,9,27⟩],
  .resetPos ⟨13,39,84⟩ 0 [] [⟨3,9,27⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_16_checked : cert_16.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_16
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

#print axioms cert_16_checked

def cert_17 : Certificate := ⟨⟨24,16,42,48⟩,⟨4,39,45⟩,⟨12,9,36⟩,[
  .even ⟨8,0,11⟩ ⟨0,0,0⟩ [] [⟨0,48,42⟩],
  .even ⟨0,24,20⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,24,20⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,12,10⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [],
  .resetPos ⟨0,12,14⟩ 0 [(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,36,30⟩] false,
  .even ⟨0,6,6⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,36,33⟩],
  .oddEnd ⟨0,18,16⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,17⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,9,8⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,27,23⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .pairs ⟨0,9,8⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,11⟩ 2 [(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,36,35⟩,⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,5⟩ [] [⟨0,12,11⟩,⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨4,0,6⟩ 0 [] [⟨12,12,26⟩,⟨0,36,38⟩,⟨0,0,3⟩] false,
  .even ⟨2,0,2⟩ ⟨0,0,0⟩ [] [⟨12,12,29⟩,⟨0,36,38⟩,⟨0,0,3⟩],
  .oddInner ⟨6,6,14⟩ ⟨0,36,37⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,36,37⟩ ⟨3,3,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨0,0,3⟩],
  .resetPos ⟨3,39,44⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨9,9,24⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,39,44⟩ [(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨9,9,27⟩],
  .pairs ⟨3,39,44⟩ ⟨1,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,9,27⟩],
  .resetPos ⟨4,39,45⟩ 1 [] [⟨12,9,30⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,39,45⟩ [] [⟨12,9,33⟩],
  .resetPos ⟨4,39,45⟩ 0 [] [⟨12,9,33⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_17_checked : cert_17.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_17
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

#print axioms cert_17_checked

def cert_18 : Certificate := ⟨⟨24,16,51,192⟩,⟨4,75,30⟩,⟨12,117,57⟩,[
  .even ⟨8,0,11⟩ ⟨0,0,0⟩ [] [⟨0,192,51⟩],
  .oddEnd ⟨0,96,25⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,96,26⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,96,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,96,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,48,12⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,48,13⟩ 0 [(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,144,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,24,6⟩ ⟨0,144,40⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,144,40⟩ ⟨0,12,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,156,43⟩ 2 [(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,36,12⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,5⟩ [] [⟨0,156,43⟩,⟨0,36,15⟩],
  .resetPos ⟨4,0,6⟩ 0 [] [⟨12,156,58⟩,⟨0,36,15⟩] false,
  .even ⟨2,0,2⟩ ⟨0,0,0⟩ [] [⟨12,156,61⟩,⟨0,36,15⟩],
  .oddInner ⟨6,78,30⟩ ⟨0,36,14⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [],
  .pairs ⟨0,36,14⟩ ⟨3,39,15⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [],
  .resetPos ⟨3,75,29⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨9,117,45⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,75,29⟩ [(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨9,117,48⟩],
  .pairs ⟨3,75,29⟩ ⟨1,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,117,48⟩],
  .resetPos ⟨4,75,30⟩ 1 [] [⟨12,117,51⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,75,30⟩ [] [⟨12,117,54⟩],
  .resetPos ⟨4,75,30⟩ 0 [] [⟨12,117,54⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_18_checked : cert_18.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_18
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_18_checked

def cert_19 : Certificate := ⟨⟨32,16,147,192⟩,⟨4,75,70⟩,⟨12,117,120⟩,[
  .even ⟨8,0,15⟩ ⟨0,0,0⟩ [] [⟨0,192,147⟩],
  .oddEnd ⟨0,96,73⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,96,74⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,96,73⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,96,73⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,48,36⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,48,37⟩ 0 [(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,144,110⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,24,18⟩ ⟨0,144,112⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,144,112⟩ ⟨0,12,9⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,156,121⟩ 2 [(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,36,30⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,7⟩ [] [⟨0,156,121⟩,⟨0,36,33⟩],
  .resetPos ⟨4,0,8⟩ 0 [] [⟨12,156,142⟩,⟨0,36,33⟩] false,
  .even ⟨2,0,3⟩ ⟨0,0,0⟩ [] [⟨12,156,145⟩,⟨0,36,33⟩],
  .oddInner ⟨6,78,72⟩ ⟨0,36,32⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [],
  .pairs ⟨0,36,32⟩ ⟨3,39,36⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [],
  .resetPos ⟨3,75,68⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,117,108⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,75,68⟩ [(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,117,111⟩],
  .pairs ⟨3,75,68⟩ ⟨1,0,2⟩ [] [⟨9,117,111⟩],
  .resetPos ⟨4,75,70⟩ 0 [] [⟨12,117,117⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_19_checked : cert_19.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_19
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_19_checked

def cert_20 : Certificate := ⟨⟨32,16,99,192⟩,⟨4,48,37⟩,⟨12,144,108⟩,[
  .even ⟨8,0,15⟩ ⟨0,0,0⟩ [] [⟨0,192,99⟩],
  .oddEnd ⟨0,96,49⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,96,50⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,96,49⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,96,49⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,48,24⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,48,25⟩ 0 [(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,144,74⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,24,12⟩ ⟨0,144,76⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,144,76⟩ ⟨0,12,6⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,156,82⟩ 2 [(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,36,21⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,7⟩ [] [⟨0,156,82⟩,⟨0,36,24⟩],
  .resetPos ⟨4,0,8⟩ 0 [] [⟨12,156,103⟩,⟨0,36,24⟩] false,
  .even ⟨2,0,3⟩ ⟨0,0,0⟩ [] [⟨12,156,106⟩,⟨0,36,24⟩],
  .even ⟨6,78,52⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,36,24⟩],
  .even ⟨0,18,11⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,53⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,18,12⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,53⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,18,11⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,53⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,9,5⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,53⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [],
  .resetPos ⟨0,9,9⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,53⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,27,15⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,9⟩ [(⟨0,0,1⟩,⟨6,78,53⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,27,18⟩],
  .pairs ⟨0,9,9⟩ ⟨3,39,26⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,27,18⟩],
  .resetPos ⟨3,48,35⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,144,96⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,48,35⟩ [(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,144,99⟩],
  .pairs ⟨3,48,35⟩ ⟨1,0,2⟩ [] [⟨9,144,99⟩],
  .resetPos ⟨4,48,37⟩ 0 [] [⟨12,144,105⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_20_checked : cert_20.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_20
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

#print axioms cert_20_checked

def cert_21 : Certificate := ⟨⟨26,16,195,192⟩,⟨4,75,87⟩,⟨12,117,147⟩,[
  .even ⟨8,0,12⟩ ⟨0,0,0⟩ [] [⟨0,192,195⟩],
  .oddEnd ⟨0,96,97⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,96,98⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,96,97⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,96,97⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,48,48⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,48,49⟩ 0 [(⟨0,0,1⟩,⟨8,0,13⟩)] [⟨0,144,146⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,24,24⟩ ⟨0,144,148⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,144,148⟩ ⟨0,12,12⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,156,160⟩ 2 [(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,36,39⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,5⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,156,160⟩,⟨0,36,42⟩],
  .resetPos ⟨4,0,6⟩ 1 [] [⟨12,156,175⟩,⟨0,36,42⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,0,6⟩ [] [⟨12,156,178⟩,⟨0,36,42⟩],
  .resetPos ⟨4,0,6⟩ 0 [] [⟨12,156,178⟩,⟨0,36,42⟩] false,
  .even ⟨2,0,2⟩ ⟨0,0,0⟩ [] [⟨12,156,181⟩,⟨0,36,42⟩],
  .oddInner ⟨6,78,90⟩ ⟨0,36,41⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [],
  .pairs ⟨0,36,41⟩ ⟨3,39,45⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [],
  .resetPos ⟨3,75,86⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨9,117,135⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,75,86⟩ [(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨9,117,138⟩],
  .pairs ⟨3,75,86⟩ ⟨1,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,117,138⟩],
  .resetPos ⟨4,75,87⟩ 1 [] [⟨12,117,141⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,75,87⟩ [] [⟨12,117,144⟩],
  .resetPos ⟨4,75,87⟩ 0 [] [⟨12,117,144⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_21_checked : cert_21.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_21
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

#print axioms cert_21_checked

def cert_22 : Certificate := ⟨⟨34,16,99,192⟩,⟨4,75,52⟩,⟨12,117,93⟩,[
  .even ⟨8,0,16⟩ ⟨0,0,0⟩ [] [⟨0,192,99⟩],
  .oddEnd ⟨0,96,49⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,96,50⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,96,49⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,96,49⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,48,24⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,48,25⟩ 0 [(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,144,74⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,24,12⟩ ⟨0,144,76⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,3⟩],
  .pairs ⟨0,144,76⟩ ⟨0,12,6⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,156,82⟩ 2 [(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,36,21⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,156,82⟩,⟨0,36,24⟩],
  .resetPos ⟨4,0,8⟩ 1 [] [⟨12,156,103⟩,⟨0,36,24⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,0,8⟩ [] [⟨12,156,106⟩,⟨0,36,24⟩],
  .resetPos ⟨4,0,8⟩ 0 [] [⟨12,156,106⟩,⟨0,36,24⟩] false,
  .even ⟨2,0,3⟩ ⟨0,0,0⟩ [] [⟨12,156,109⟩,⟨0,36,24⟩],
  .oddInner ⟨6,78,54⟩ ⟨0,36,23⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [],
  .pairs ⟨0,36,23⟩ ⟨3,39,27⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [],
  .resetPos ⟨3,75,50⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,117,81⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,75,50⟩ [(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,117,84⟩],
  .pairs ⟨3,75,50⟩ ⟨1,0,2⟩ [] [⟨9,117,84⟩],
  .resetPos ⟨4,75,52⟩ 0 [] [⟨12,117,90⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_22_checked : cert_22.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_22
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_22_checked

def cert_23 : Certificate := ⟨⟨32,16,87,192⟩,⟨4,156,81⟩,⟨12,36,54⟩,[
  .even ⟨8,0,15⟩ ⟨0,0,0⟩ [] [⟨0,192,87⟩],
  .oddEnd ⟨0,96,43⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,96,44⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,96,43⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,96,43⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,48,21⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,48,22⟩ 0 [(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,144,65⟩,⟨0,0,3⟩] false,
  .even ⟨0,24,10⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,144,68⟩,⟨0,0,3⟩],
  .even ⟨0,72,33⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,34⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,34⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,34⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,72,34⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,72,34⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,72,33⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨0,72,33⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨0,36,16⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨0,36,17⟩ 0 [(⟨0,0,1⟩,⟨0,24,10⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,108,52⟩,⟨0,0,6⟩] false,
  .oddInner ⟨0,18,8⟩ ⟨0,108,54⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,24,9⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,6⟩],
  .pairs ⟨0,108,54⟩ ⟨0,9,4⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,24,9⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,0,6⟩],
  .resetPos ⟨0,117,58⟩ 2 [(⟨0,0,1⟩,⟨0,24,9⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,27,18⟩] false,
  .pairs ⟨0,0,1⟩ ⟨0,12,4⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,117,58⟩,⟨0,27,21⟩],
  .resetPos ⟨0,12,5⟩ 2 [(⟨0,0,1⟩,⟨8,0,15⟩)] [⟨0,153,70⟩,⟨0,27,21⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,7⟩ [] [⟨0,12,5⟩,⟨0,153,73⟩,⟨0,27,21⟩],
  .resetPos ⟨4,0,8⟩ 0 [] [⟨12,12,26⟩,⟨0,153,73⟩,⟨0,27,21⟩] false,
  .even ⟨2,0,3⟩ ⟨0,0,0⟩ [] [⟨12,12,29⟩,⟨0,153,73⟩,⟨0,27,21⟩],
  .oddInner ⟨6,6,14⟩ ⟨0,153,72⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,27,21⟩],
  .pairs ⟨0,153,72⟩ ⟨3,3,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,27,21⟩],
  .resetPos ⟨3,156,79⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,36,42⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,156,79⟩ [(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,36,45⟩],
  .pairs ⟨3,156,79⟩ ⟨1,0,2⟩ [] [⟨9,36,45⟩],
  .resetPos ⟨4,156,81⟩ 0 [] [⟨12,36,51⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_23_checked : cert_23.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_23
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    rfl
  · rfl

#print axioms cert_23_checked

def cert_24 : Certificate := ⟨⟨24,16,102,192⟩,⟨4,48,35⟩,⟨12,144,105⟩,[
  .even ⟨8,0,11⟩ ⟨0,0,0⟩ [] [⟨0,192,102⟩],
  .even ⟨0,96,50⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,96,51⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,96,50⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,48,25⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,12⟩)] [],
  .resetPos ⟨0,48,29⟩ 0 [(⟨0,0,1⟩,⟨8,0,12⟩)] [⟨0,144,75⟩] false,
  .oddInner ⟨0,24,14⟩ ⟨0,144,77⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,11⟩)] [],
  .pairs ⟨0,144,77⟩ ⟨0,12,7⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,11⟩)] [],
  .resetPos ⟨0,156,84⟩ 2 [(⟨0,0,1⟩,⟨8,0,11⟩)] [⟨0,36,21⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,5⟩ [] [⟨0,156,84⟩,⟨0,36,24⟩],
  .resetPos ⟨4,0,6⟩ 0 [] [⟨12,156,99⟩,⟨0,36,24⟩] false,
  .even ⟨2,0,2⟩ ⟨0,0,0⟩ [] [⟨12,156,102⟩,⟨0,36,24⟩],
  .even ⟨6,78,50⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨0,36,24⟩],
  .even ⟨0,18,11⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,51⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,18,12⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,51⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,18,11⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,51⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,9,5⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,51⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [],
  .resetPos ⟨0,9,9⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,51⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨0,27,15⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,9⟩ [(⟨0,0,1⟩,⟨6,78,51⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨0,27,18⟩],
  .pairs ⟨0,9,9⟩ ⟨3,39,25⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨0,27,18⟩],
  .resetPos ⟨3,48,34⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨9,144,93⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,48,34⟩ [(⟨0,0,1⟩,⟨2,0,3⟩)] [⟨9,144,96⟩],
  .pairs ⟨3,48,34⟩ ⟨1,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,144,96⟩],
  .resetPos ⟨4,48,35⟩ 1 [] [⟨12,144,99⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,48,35⟩ [] [⟨12,144,102⟩],
  .resetPos ⟨4,48,35⟩ 0 [] [⟨12,144,102⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_24_checked : cert_24.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_24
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

#print axioms cert_24_checked

def cert_25 : Certificate := ⟨⟨34,16,150,192⟩,⟨13,156,160⟩,⟨3,36,42⟩,[
  .even ⟨8,0,16⟩ ⟨0,0,0⟩ [] [⟨0,192,150⟩],
  .even ⟨0,96,74⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,96,75⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,96,74⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,48,37⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,17⟩)] [],
  .resetPos ⟨0,48,41⟩ 0 [(⟨0,0,1⟩,⟨8,0,17⟩)] [⟨0,144,111⟩] false,
  .oddInner ⟨0,24,20⟩ ⟨0,144,113⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,0,16⟩)] [],
  .pairs ⟨0,144,113⟩ ⟨0,12,10⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,0,16⟩)] [],
  .resetPos ⟨0,156,123⟩ 2 [(⟨0,0,1⟩,⟨8,0,16⟩)] [⟨0,36,30⟩] false,
  .pairs ⟨0,0,1⟩ ⟨4,0,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,156,123⟩,⟨0,36,33⟩],
  .resetPos ⟨4,0,8⟩ 1 [] [⟨12,156,144⟩,⟨0,36,33⟩] false,
  .transfer ⟨0,0,0⟩ ⟨4,0,8⟩ [] [⟨12,156,147⟩,⟨0,36,33⟩],
  .resetPos ⟨4,0,8⟩ 0 [] [⟨12,156,147⟩,⟨0,36,33⟩] false,
  .even ⟨2,0,3⟩ ⟨0,0,0⟩ [] [⟨12,156,150⟩,⟨0,36,33⟩],
  .even ⟨6,78,74⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,36,33⟩],
  .oddEnd ⟨0,18,16⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,75⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,17⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,75⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,75⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,75⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,75⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,9,8⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,78,75⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,27,23⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨6,78,75⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .pairs ⟨0,9,8⟩ ⟨3,39,37⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .resetPos ⟨3,48,45⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,144,137⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,48,45⟩ [(⟨0,0,1⟩,⟨2,0,4⟩)] [⟨9,144,140⟩,⟨0,0,3⟩],
  .pairs ⟨3,48,45⟩ ⟨1,0,2⟩ [] [⟨9,144,140⟩,⟨0,0,3⟩],
  .resetPos ⟨4,48,47⟩ 0 [] [⟨12,144,146⟩,⟨0,0,3⟩] false,
  .oddInner ⟨2,24,23⟩ ⟨12,144,148⟩ ⟨0,0,0⟩ [] [⟨0,0,3⟩],
  .pairs ⟨12,144,148⟩ ⟨1,12,12⟩ [] [⟨0,0,3⟩],
  .resetPos ⟨13,156,160⟩ 0 [] [⟨3,36,39⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_25_checked : cert_25.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_25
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

#print axioms cert_25_checked

def cert_26 : Certificate := ⟨⟨28,64,42,48⟩,⟨25,39,54⟩,⟨39,9,33⟩,[
  .even ⟨32,0,13⟩ ⟨0,0,0⟩ [] [⟨0,48,42⟩],
  .even ⟨0,24,20⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,14⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,14⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,24,20⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,14⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,12,10⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,14⟩)] [],
  .resetPos ⟨0,12,14⟩ 0 [(⟨0,0,1⟩,⟨32,0,14⟩)] [⟨0,36,30⟩] false,
  .even ⟨0,6,6⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨32,0,13⟩)] [⟨0,36,33⟩],
  .oddEnd ⟨0,18,16⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,13⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,17⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,13⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,13⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,13⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,13⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,9,8⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,13⟩)] [⟨0,27,23⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,13⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .pairs ⟨0,9,8⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,13⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,11⟩ 2 [(⟨0,0,1⟩,⟨32,0,13⟩)] [⟨0,36,35⟩,⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨16,0,6⟩ [] [⟨0,12,11⟩,⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨16,0,7⟩ 0 [] [⟨48,12,29⟩,⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨8,0,3⟩ ⟨48,12,31⟩ ⟨0,0,0⟩ [] [⟨0,36,38⟩,⟨0,0,3⟩],
  .pairs ⟨48,12,31⟩ ⟨4,0,2⟩ [] [⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨52,12,33⟩ 0 [] [⟨12,36,44⟩,⟨0,0,3⟩] false,
  .oddInner ⟨26,6,16⟩ ⟨12,36,46⟩ ⟨0,0,0⟩ [] [⟨0,0,3⟩],
  .pairs ⟨12,36,46⟩ ⟨13,3,8⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,0,3⟩],
  .resetPos ⟨25,39,54⟩ 1 [] [⟨39,9,27⟩] false,
  .transfer ⟨0,0,0⟩ ⟨25,39,54⟩ [] [⟨39,9,30⟩],
  .resetPos ⟨25,39,54⟩ 0 [] [⟨39,9,30⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_26_checked : cert_26.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_26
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

#print axioms cert_26_checked

def cert_27 : Certificate := ⟨⟨60,64,42,48⟩,⟨25,39,67⟩,⟨39,9,51⟩,[
  .even ⟨32,0,29⟩ ⟨0,0,0⟩ [] [⟨0,48,42⟩],
  .even ⟨0,24,20⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,30⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,30⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,24,20⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,30⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,12,10⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,30⟩)] [],
  .resetPos ⟨0,12,14⟩ 0 [(⟨0,0,1⟩,⟨32,0,30⟩)] [⟨0,36,30⟩] false,
  .even ⟨0,6,6⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨32,0,29⟩)] [⟨0,36,33⟩],
  .oddEnd ⟨0,18,16⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,29⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,17⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,29⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,29⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,29⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,29⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,9,8⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,29⟩)] [⟨0,27,23⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,29⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .pairs ⟨0,9,8⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,29⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,11⟩ 2 [(⟨0,0,1⟩,⟨32,0,29⟩)] [⟨0,36,35⟩,⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨16,0,14⟩ [] [⟨0,12,11⟩,⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨16,0,15⟩ 0 [] [⟨48,12,53⟩,⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨8,0,7⟩ ⟨48,12,55⟩ ⟨0,0,0⟩ [] [⟨0,36,38⟩,⟨0,0,3⟩],
  .pairs ⟨48,12,55⟩ ⟨4,0,4⟩ [] [⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨52,12,59⟩ 0 [] [⟨12,36,50⟩,⟨0,0,3⟩] false,
  .oddInner ⟨26,6,29⟩ ⟨12,36,52⟩ ⟨0,0,0⟩ [] [⟨0,0,3⟩],
  .pairs ⟨12,36,52⟩ ⟨13,3,15⟩ [] [⟨0,0,3⟩],
  .resetPos ⟨25,39,67⟩ 0 [] [⟨39,9,48⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_27_checked : cert_27.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_27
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

#print axioms cert_27_checked

def cert_28 : Certificate := ⟨⟨44,64,42,48⟩,⟨52,39,84⟩,⟨12,9,27⟩,[
  .even ⟨32,0,21⟩ ⟨0,0,0⟩ [] [⟨0,48,42⟩],
  .even ⟨0,24,20⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,22⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,22⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,24,20⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,22⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,12,10⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,22⟩)] [],
  .resetPos ⟨0,12,14⟩ 0 [(⟨0,0,1⟩,⟨32,0,22⟩)] [⟨0,36,30⟩] false,
  .even ⟨0,6,6⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨32,0,21⟩)] [⟨0,36,33⟩],
  .oddEnd ⟨0,18,16⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,21⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,17⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,21⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,21⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,21⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,21⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,9,8⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,21⟩)] [⟨0,27,23⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,21⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .pairs ⟨0,9,8⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,21⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,11⟩ 2 [(⟨0,0,1⟩,⟨32,0,21⟩)] [⟨0,36,35⟩,⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨16,0,10⟩ [] [⟨0,12,11⟩,⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨16,0,11⟩ 0 [] [⟨48,12,41⟩,⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨8,0,5⟩ ⟨48,12,43⟩ ⟨0,0,0⟩ [] [⟨0,36,38⟩,⟨0,0,3⟩],
  .pairs ⟨48,12,43⟩ ⟨4,0,3⟩ [] [⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨52,12,46⟩ 0 [] [⟨12,36,47⟩,⟨0,0,3⟩] false,
  .even ⟨26,6,22⟩ ⟨0,0,0⟩ [] [⟨12,36,50⟩,⟨0,0,3⟩],
  .even ⟨6,18,24⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)] [⟨0,0,3⟩],
  .oddEnd ⟨0,0,1⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,0,2⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)] [] false,
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨6,18,25⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)] [⟨0,0,2⟩,⟨0,0,3⟩] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,4⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨6,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)] [⟨0,0,3⟩],
  .resetPos ⟨0,0,4⟩ 2 [(⟨0,0,1⟩,⟨6,18,24⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)] [⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨3,9,11⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)] [⟨0,0,4⟩,⟨0,0,6⟩],
  .resetPos ⟨3,9,12⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,23⟩)] [⟨9,27,37⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,9,12⟩ [(⟨0,0,1⟩,⟨26,6,23⟩)] [⟨9,27,40⟩,⟨0,0,6⟩],
  .pairs ⟨3,9,12⟩ ⟨13,3,11⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨9,27,40⟩,⟨0,0,6⟩],
  .resetPos ⟨16,12,23⟩ 1 [] [⟨48,36,73⟩,⟨0,0,6⟩] false,
  .transfer ⟨0,0,0⟩ ⟨16,12,23⟩ [] [⟨48,36,76⟩,⟨0,0,6⟩],
  .resetPos ⟨16,12,23⟩ 0 [] [⟨48,36,76⟩,⟨0,0,6⟩] false,
  .oddInner ⟨8,6,11⟩ ⟨48,36,78⟩ ⟨0,0,0⟩ [] [⟨0,0,6⟩],
  .pairs ⟨48,36,78⟩ ⟨4,3,6⟩ [] [⟨0,0,6⟩],
  .resetPos ⟨52,39,84⟩ 0 [] [⟨12,9,24⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_28_checked : cert_28.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_28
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

#print axioms cert_28_checked

def cert_29 : Certificate := ⟨⟨36,64,42,48⟩,⟨25,39,59⟩,⟨39,9,36⟩,[
  .even ⟨32,0,17⟩ ⟨0,0,0⟩ [] [⟨0,48,42⟩],
  .even ⟨0,24,20⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,18⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,18⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,24,20⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,18⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,12,10⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,18⟩)] [],
  .resetPos ⟨0,12,14⟩ 0 [(⟨0,0,1⟩,⟨32,0,18⟩)] [⟨0,36,30⟩] false,
  .even ⟨0,6,6⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨32,0,17⟩)] [⟨0,36,33⟩],
  .oddEnd ⟨0,18,16⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,17⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,17⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,17⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,17⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,17⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,17⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,9,8⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,17⟩)] [⟨0,27,23⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,17⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .pairs ⟨0,9,8⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,17⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,11⟩ 2 [(⟨0,0,1⟩,⟨32,0,17⟩)] [⟨0,36,35⟩,⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨16,0,8⟩ [] [⟨0,12,11⟩,⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨16,0,9⟩ 0 [] [⟨48,12,35⟩,⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨8,0,4⟩ ⟨48,12,37⟩ ⟨0,0,0⟩ [] [⟨0,36,38⟩,⟨0,0,3⟩],
  .pairs ⟨48,12,37⟩ ⟨4,0,2⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨52,12,39⟩ 1 [] [⟨12,36,44⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨52,12,39⟩ [] [⟨12,36,47⟩,⟨0,0,3⟩],
  .resetPos ⟨52,12,39⟩ 0 [] [⟨12,36,47⟩,⟨0,0,3⟩] false,
  .oddInner ⟨26,6,19⟩ ⟨12,36,49⟩ ⟨0,0,0⟩ [] [⟨0,0,3⟩],
  .pairs ⟨12,36,49⟩ ⟨13,3,10⟩ [] [⟨0,0,3⟩],
  .resetPos ⟨25,39,59⟩ 0 [] [⟨39,9,33⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_29_checked : cert_29.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_29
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

#print axioms cert_29_checked

def cert_30 : Certificate := ⟨⟨68,64,42,48⟩,⟨25,39,71⟩,⟨39,9,57⟩,[
  .even ⟨32,0,33⟩ ⟨0,0,0⟩ [] [⟨0,48,42⟩],
  .even ⟨0,24,20⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,34⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,34⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,24,20⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,34⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,12,10⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,34⟩)] [],
  .resetPos ⟨0,12,14⟩ 0 [(⟨0,0,1⟩,⟨32,0,34⟩)] [⟨0,36,30⟩] false,
  .even ⟨0,6,6⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨32,0,33⟩)] [⟨0,36,33⟩],
  .oddEnd ⟨0,18,16⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,33⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,17⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,33⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,33⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,33⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,33⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,9,8⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,33⟩)] [⟨0,27,23⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,33⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .pairs ⟨0,9,8⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,33⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,11⟩ 2 [(⟨0,0,1⟩,⟨32,0,33⟩)] [⟨0,36,35⟩,⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨16,0,16⟩ [] [⟨0,12,11⟩,⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨16,0,17⟩ 0 [] [⟨48,12,59⟩,⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨8,0,8⟩ ⟨48,12,61⟩ ⟨0,0,0⟩ [] [⟨0,36,38⟩,⟨0,0,3⟩],
  .pairs ⟨48,12,61⟩ ⟨4,0,4⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨52,12,65⟩ 1 [] [⟨12,36,50⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨52,12,65⟩ [] [⟨12,36,53⟩,⟨0,0,3⟩],
  .resetPos ⟨52,12,65⟩ 0 [] [⟨12,36,53⟩,⟨0,0,3⟩] false,
  .oddInner ⟨26,6,32⟩ ⟨12,36,55⟩ ⟨0,0,0⟩ [] [⟨0,0,3⟩],
  .pairs ⟨12,36,55⟩ ⟨13,3,16⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,0,3⟩],
  .resetPos ⟨25,39,71⟩ 1 [] [⟨39,9,51⟩] false,
  .transfer ⟨0,0,0⟩ ⟨25,39,71⟩ [] [⟨39,9,54⟩],
  .resetPos ⟨25,39,71⟩ 0 [] [⟨39,9,54⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_30_checked : cert_30.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_30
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

#print axioms cert_30_checked

def cert_31 : Certificate := ⟨⟨52,64,42,48⟩,⟨16,12,28⟩,⟨48,36,84⟩,[
  .even ⟨32,0,25⟩ ⟨0,0,0⟩ [] [⟨0,48,42⟩],
  .even ⟨0,24,20⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,26⟩)] [],
  .resetZero 0 [(⟨0,0,1⟩,⟨0,24,21⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,26⟩)] [] false,
  .transfer ⟨0,0,1⟩ ⟨0,0,3⟩ [(⟨0,0,1⟩,⟨0,24,20⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,26⟩)] [],
  .pairs ⟨0,0,4⟩ ⟨0,12,10⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,26⟩)] [],
  .resetPos ⟨0,12,14⟩ 0 [(⟨0,0,1⟩,⟨32,0,26⟩)] [⟨0,36,30⟩] false,
  .even ⟨0,6,6⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨32,0,25⟩)] [⟨0,36,33⟩],
  .oddEnd ⟨0,18,16⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,25⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,18,17⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,25⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,25⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,18,16⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,25⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,9,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,25⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,9,8⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,25⟩)] [⟨0,27,23⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,9,8⟩ [(⟨0,0,1⟩,⟨0,6,6⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,25⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .pairs ⟨0,9,8⟩ ⟨0,3,3⟩ [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,25⟩)] [⟨0,27,26⟩,⟨0,0,3⟩],
  .resetPos ⟨0,12,11⟩ 2 [(⟨0,0,1⟩,⟨32,0,25⟩)] [⟨0,36,35⟩,⟨0,0,3⟩] false,
  .pairs ⟨0,0,1⟩ ⟨16,0,12⟩ [] [⟨0,12,11⟩,⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨16,0,13⟩ 0 [] [⟨48,12,47⟩,⟨0,36,38⟩,⟨0,0,3⟩] false,
  .oddInner ⟨8,0,6⟩ ⟨48,12,49⟩ ⟨0,0,0⟩ [] [⟨0,36,38⟩,⟨0,0,3⟩],
  .pairs ⟨48,12,49⟩ ⟨4,0,3⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,36,38⟩,⟨0,0,3⟩],
  .resetPos ⟨52,12,52⟩ 1 [] [⟨12,36,47⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨52,12,52⟩ [] [⟨12,36,50⟩,⟨0,0,3⟩],
  .resetPos ⟨52,12,52⟩ 0 [] [⟨12,36,50⟩,⟨0,0,3⟩] false,
  .even ⟨26,6,25⟩ ⟨0,0,0⟩ [] [⟨12,36,53⟩,⟨0,0,3⟩],
  .oddInner ⟨6,18,26⟩ ⟨0,0,2⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,26⟩)] [],
  .pairs ⟨0,0,2⟩ ⟨3,9,13⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,26⟩)] [],
  .resetPos ⟨3,9,15⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨26,6,26⟩)] [⟨9,27,39⟩] false,
  .transfer ⟨0,0,0⟩ ⟨3,9,15⟩ [(⟨0,0,1⟩,⟨26,6,26⟩)] [⟨9,27,42⟩],
  .pairs ⟨3,9,15⟩ ⟨13,3,13⟩ [] [⟨9,27,42⟩],
  .resetPos ⟨16,12,28⟩ 0 [] [⟨48,36,81⟩] false
]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem cert_31_checked : cert_31.check=true := by
  apply certificate_check_of_parts
  · rfl
  · unfold cert_31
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

#print axioms cert_31_checked

end BB6Coverage.Agent47H081.Affine
