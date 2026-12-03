import H081AffineTrace

namespace BB6Coverage.Agent47H081.Affine
open BB6Coverage Agent31Pump

def cert_0 : Certificate := ⟨⟨24,64,129,192⟩,⟨52,156,134⟩,⟨12,36,39⟩,[
  .even ⟨32,0,11⟩ ⟨0,0,0⟩ [] [⟨0,192,129⟩],
  .oddEnd ⟨0,96,64⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,12⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨0,96,65⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,12⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨0,96,64⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,12⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨0,96,64⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,12⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨0,48,31⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,12⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨0,48,32⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨32,0,12⟩)] [⟨0,144,95⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨0,48,32⟩ [(⟨0,0,1⟩,⟨32,0,12⟩)] [⟨0,144,98⟩,⟨0,0,3⟩],
  .pairs ⟨0,48,32⟩ ⟨16,0,6⟩ [] [⟨0,144,98⟩,⟨0,0,3⟩],
  .resetPos ⟨16,48,38⟩ 0 [] [⟨48,144,116⟩,⟨0,0,3⟩] false,
  .even ⟨8,24,18⟩ ⟨0,0,0⟩ [] [⟨48,144,119⟩,⟨0,0,3⟩],
  .oddInner ⟨24,72,59⟩ ⟨0,0,2⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,19⟩)] [],
  .pairs ⟨0,0,2⟩ ⟨12,36,30⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,19⟩)] [],
  .resetPos ⟨12,36,32⟩ 0 [(⟨0,0,1⟩,⟨8,24,19⟩)] [⟨36,108,90⟩] false,
  .even ⟨6,18,15⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨8,24,18⟩)] [⟨36,108,93⟩],
  .oddEnd ⟨18,54,46⟩ ⟨0,0,0⟩ [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,15⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,18⟩)],
  .resetPos ⟨0,0,1⟩ 0 [(⟨0,0,1⟩,⟨18,54,47⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,15⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,18⟩)] [] false,
  .oddInner ⟨0,0,0⟩ ⟨0,0,2⟩ ⟨0,0,1⟩ [(⟨0,0,1⟩,⟨18,54,46⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,15⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,18⟩)] [],
  .resetPos ⟨0,0,2⟩ 2 [(⟨0,0,1⟩,⟨18,54,46⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,15⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,18⟩)] [] false,
  .pairs ⟨0,0,1⟩ ⟨9,27,22⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,15⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,18⟩)] [⟨0,0,2⟩,⟨0,0,3⟩],
  .resetPos ⟨9,27,23⟩ 1 [(⟨0,0,0⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨6,18,15⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,18⟩)] [⟨27,81,68⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,0⟩ ⟨9,27,23⟩ [(⟨0,0,1⟩,⟨6,18,15⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,18⟩)] [⟨27,81,71⟩,⟨0,0,3⟩],
  .pairs ⟨9,27,23⟩ ⟨3,9,7⟩ [(⟨0,0,1⟩,⟨0,0,1⟩),(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,18⟩)] [⟨27,81,71⟩,⟨0,0,3⟩],
  .resetPos ⟨12,36,30⟩ 1 [(⟨0,0,2⟩,⟨0,0,1⟩),(⟨0,0,1⟩,⟨8,24,18⟩)] [⟨36,108,92⟩,⟨0,0,3⟩] false,
  .transfer ⟨0,0,2⟩ ⟨12,36,30⟩ [(⟨0,0,1⟩,⟨8,24,18⟩)] [⟨36,108,95⟩,⟨0,0,3⟩],
  .pairs ⟨12,36,32⟩ ⟨4,12,9⟩ [] [⟨36,108,95⟩,⟨0,0,3⟩],
  .resetPos ⟨16,48,41⟩ 0 [] [⟨48,144,122⟩,⟨0,0,3⟩] false,
  .oddInner ⟨8,24,20⟩ ⟨48,144,124⟩ ⟨0,0,0⟩ [] [⟨0,0,3⟩],
  .pairs ⟨48,144,124⟩ ⟨4,12,10⟩ [(⟨0,0,1⟩,⟨0,0,1⟩)] [⟨0,0,3⟩],
  .resetPos ⟨52,156,134⟩ 1 [] [⟨12,36,33⟩] false,
  .transfer ⟨0,0,0⟩ ⟨52,156,134⟩ [] [⟨12,36,36⟩],
  .resetPos ⟨52,156,134⟩ 0 [] [⟨12,36,36⟩] false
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
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
    refine trace_cons_checked _ _ _ _ _ (by rfl) (by rfl) ?_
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

theorem example_0_return (x y : Nat)
    (hb : BalancedPair (24+64*x) (129+192*y)) :
    ∃ k a b, 0<k ∧ BalancedPair a b ∧
      LiveAt k (sect [] 1 [24+64*x,129+192*y]) (sect [] 1 [a,b]) :=
  checked_cell_return cert_0 cert_0_checked x y hb


#print axioms example_0_return
#print axioms cert_0_checked
#print axioms checked_cell_return

end BB6Coverage.Agent47H081.Affine
