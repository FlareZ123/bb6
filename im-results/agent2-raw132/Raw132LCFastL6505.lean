import Raw132LCFastBridge
import Raw132RunStackFastChunks
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LCFastBank.L6505
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2RunStackFast BB6.Agent2RunStackEncoding
/-- 1RB1RD1RC---0RD1LF0RE1RE1LC0LF1RA1LD; generated from a finite unbounded-stack closure. -/
def table : PartialMachine := FAR.fromCodes [7,15,11,24,13,22,17,19,10,20,3,14]
def part4 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1],[(5,2),(1,2)]) ()
(.node (0,[1],[(4,2)]) ()
(.node (0,[],[]) ()
.empty
.empty)
.empty)
(.node (0,[1],[(5,2),(11,2),(2,2)]) ()
(.node (0,[1],[(5,2),(8,2)]) ()
.empty
.empty)
.empty))
def part5 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1],[(17,2),(2,2)]) ()
(.node (0,[1],[(14,2)]) ()
(.node (0,[1],[(7,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1],[(17,2),(5,2),(5,2)]) ()
(.node (0,[1],[(17,2),(5,2),(2,2)]) ()
.empty
.empty)
.empty))
def part3 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1],[(5,2),(11,2),(5,2)]) () part4 part5
def part7 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,6],[(11,2),(2,2)]) ()
(.node (0,[1,6],[(8,2)]) ()
(.node (0,[1,6],[(1,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1,6],[(11,2),(5,2),(5,2)]) ()
(.node (0,[1,6],[(11,2),(5,2),(2,2)]) ()
.empty
.empty)
.empty))
def part8 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,6,6],[(5,2),(5,2),(5,2)]) ()
(.node (0,[1,6,6],[(5,2),(5,2),(2,2)]) ()
(.node (0,[1,6,6],[(5,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1,6,12],[(5,2),(2,2)]) ()
(.node (0,[1,6,12],[(2,2)]) ()
.empty
.empty)
.empty))
def part6 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,6,6],[(2,2)]) () part7 part8
def part2 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,3],[(1,1)]) () part3 part6
def part11 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,12],[(5,2),(2,2)]) ()
(.node (0,[1,12],[(2,2)]) ()
(.node (0,[1,6,12],[(5,2),(5,2),(5,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1,12],[(5,2),(5,2),(5,2)]) ()
(.node (0,[1,12],[(5,2),(5,2),(2,2)]) ()
.empty
.empty)
.empty))
def part12 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4],[(1,2),(11,2),(2,2)]) ()
(.node (0,[4],[(1,2),(8,2)]) ()
(.node (0,[4],[(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4],[(2,1)]) ()
(.node (0,[4],[(1,2),(11,2),(5,2)]) ()
.empty
.empty)
.empty))
def part10 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[3],[(1,2)]) () part11 part12
def part14 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4],[(3,1),(11,2),(5,2)]) ()
(.node (0,[4],[(3,1),(11,2),(2,2)]) ()
(.node (0,[4],[(3,1),(8,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,6],[(1,2),(5,2),(2,2)]) ()
(.node (0,[4,6],[(1,2),(2,2)]) ()
.empty
.empty)
.empty))
def part15 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,6,6],[(3,1),(5,2),(2,2)]) ()
(.node (0,[4,6,6],[(3,1),(2,2)]) ()
(.node (0,[4,6,6],[]) ()
.empty
.empty)
.empty)
(.node (0,[4,6,12],[]) ()
(.node (0,[4,6,6],[(3,1),(5,2),(5,2)]) ()
.empty
.empty)
.empty))
def part13 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,6],[(1,2),(5,2),(5,2)]) () part14 part15
def part9 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4],[(3,1),(1,2)]) () part10 part13
def part1 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,6,12],[(5,2),(5,2),(2,2)]) () part2 part9
def part19 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,12],[]) ()
(.node (0,[4,6,12],[(3,1),(5,2),(5,2)]) ()
(.node (0,[4,6,12],[(3,1),(5,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,12],[(3,1),(5,2),(2,2)]) ()
(.node (0,[4,12],[(3,1),(2,2)]) ()
.empty
.empty)
.empty))
def part20 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[7],[(5,2),(5,2),(2,2)]) ()
(.node (0,[7],[(5,2),(2,2)]) ()
(.node (0,[7],[(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[7,6,6],[(1,2)]) ()
(.node (0,[7],[(5,2),(5,2),(5,2)]) ()
.empty
.empty)
.empty))
def part18 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,12],[(3,1),(5,2),(5,2)]) () part19 part20
def part22 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[7,6,6],[(11,2),(5,2),(5,2)]) ()
(.node (0,[7,6,6],[(11,2),(5,2),(2,2)]) ()
(.node (0,[7,6,6],[(11,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[7,6,12],[(8,2)]) ()
(.node (0,[7,6,12],[(1,2)]) ()
.empty
.empty)
.empty))
def part23 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[7,12],[(1,2)]) ()
(.node (0,[7,6,12],[(11,2),(5,2),(5,2)]) ()
(.node (0,[7,6,12],[(11,2),(5,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[7,12],[(11,2),(2,2)]) ()
(.node (0,[7,12],[(8,2)]) ()
.empty
.empty)
.empty))
def part21 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[7,6,12],[(11,2),(2,2)]) () part22 part23
def part17 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[7,6,6],[(8,2)]) () part18 part21
def part26 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[10],[(3,1),(2,2)]) ()
(.node (0,[10],[]) ()
(.node (0,[7,12],[(11,2),(5,2),(5,2)]) ()
.empty
.empty)
.empty)
(.node (0,[10],[(3,1),(5,2),(5,2)]) ()
(.node (0,[10],[(3,1),(5,2),(2,2)]) ()
.empty
.empty)
.empty))
def part27 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[10,6,12],[(1,2),(2,2)]) ()
(.node (0,[10,6,6],[(1,2),(5,2),(5,2)]) ()
(.node (0,[10,6,6],[(1,2),(5,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[10,6,12],[(1,2),(5,2),(5,2)]) ()
(.node (0,[10,6,12],[(1,2),(5,2),(2,2)]) ()
.empty
.empty)
.empty))
def part25 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[10,6,6],[(1,2),(2,2)]) () part26 part27
def part28 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[13],[(11,2),(5,2),(2,2)]) ()
(.node (0,[13],[(1,2)]) ()
(.node (0,[10,12],[(1,2),(5,2),(5,2)]) ()
(.node (0,[10,12],[(1,2),(5,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[13],[(11,2),(2,2)]) ()
(.node (0,[13],[(8,2)]) ()
.empty
.empty)
.empty))
(.node (0,[16],[(1,2),(5,2),(2,2)]) ()
(.node (0,[16],[(1,2),(2,2)]) ()
(.node (0,[13],[(11,2),(5,2),(5,2)]) ()
.empty
.empty)
.empty)
(.node (0,[16],[(1,2),(5,2),(5,2)]) ()
.empty
.empty)))
def part24 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[10,12],[(1,2),(2,2)]) () part25 part28
def part16 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[7,12],[(11,2),(5,2),(2,2)]) () part17 part24
def part0 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,6,12],[(3,1),(2,2)]) () part1 part16

def cert : Certificate := {
  depth := 3
  ctxL := 2
  ctxR := 2
  states := part0
  leftEdges := (.node [6,6,6] [[6,6,12],[6,6,6]]
(.node [3] [[]]
(.node [1,6] [[6]]
(.node [1] [[]]
(.node [] [[]]
.empty
.empty)
(.node [1,3] [[3]]
.empty
.empty))
(.node [1,6,12] [[6,12]]
(.node [1,6,6] [[6,6,12],[6,6,6]]
.empty
.empty)
(.node [1,12] [[12]]
.empty
.empty)))
(.node [4,6,12] [[6,12]]
(.node [4,6] [[6]]
(.node [4] [[]]
.empty
.empty)
(.node [4,6,6] [[6,6,12],[6,6,6]]
.empty
.empty))
(.node [6] [[]]
(.node [4,12] [[12]]
.empty
.empty)
.empty)))
(.node [10] [[]]
(.node [7,6,6] [[6,6,12],[6,6,6]]
(.node [6,12] [[12]]
(.node [6,6,12] [[6,12]]
.empty
.empty)
(.node [7] [[]]
.empty
.empty))
(.node [7,12] [[12]]
(.node [7,6,12] [[6,12]]
.empty
.empty)
.empty))
(.node [12] [[]]
(.node [10,6,12] [[6,12]]
(.node [10,6,6] [[6,6,12],[6,6,6]]
.empty
.empty)
(.node [10,12] [[12]]
.empty
.empty))
(.node [16] [[]]
(.node [13] [[]]
.empty
.empty)
.empty))))
  rightEdges := (.node [(3,1),(11,2),(5,2)] [[(11,2),(5,2),(2,2)],[(11,2),(5,2),(5,2)]]
(.node [(1,2),(11,2),(5,2)] [[(11,2),(5,2),(2,2)],[(11,2),(5,2),(5,2)]]
(.node [(1,2),(2,2)] [[(2,2)]]
(.node [(1,2)] [[]]
(.node [(1,1)] [[]]
(.node [] [[]]
.empty
.empty)
.empty)
(.node [(1,2),(1,2)] [[(1,2)]]
.empty
.empty))
(.node [(1,2),(8,2)] [[(8,2)]]
(.node [(1,2),(5,2),(5,2)] [[(5,2),(5,2),(2,2)],[(5,2),(5,2),(5,2)]]
(.node [(1,2),(5,2),(2,2)] [[(5,2),(2,2)]]
.empty
.empty)
.empty)
(.node [(1,2),(11,2),(2,2)] [[(11,2),(2,2)]]
.empty
.empty)))
(.node [(3,1),(5,2),(2,2)] [[(5,2),(2,2)]]
(.node [(3,1),(1,2)] [[(1,2)]]
(.node [(2,2)] [[]]
(.node [(2,1)] [[]]
.empty
.empty)
.empty)
(.node [(3,1),(2,2)] [[(2,2)]]
.empty
.empty))
(.node [(3,1),(8,2)] [[(8,2)]]
(.node [(3,1),(5,2),(5,2)] [[(5,2),(5,2),(2,2)],[(5,2),(5,2),(5,2)]]
.empty
.empty)
(.node [(3,1),(11,2),(2,2)] [[(11,2),(2,2)]]
.empty
.empty))))
(.node [(7,2)] [[]]
(.node [(5,2),(5,2),(5,2)] [[(5,2),(5,2),(2,2)],[(5,2),(5,2),(5,2)]]
(.node [(5,2),(2,2)] [[(2,2)]]
(.node [(5,2),(1,2)] [[(1,2)]]
(.node [(4,2)] [[]]
.empty
.empty)
.empty)
(.node [(5,2),(5,2),(2,2)] [[(5,2),(2,2)]]
.empty
.empty))
(.node [(5,2),(11,2),(2,2)] [[(11,2),(2,2)]]
(.node [(5,2),(8,2)] [[(8,2)]]
.empty
.empty)
(.node [(5,2),(11,2),(5,2)] [[(11,2),(5,2),(2,2)],[(11,2),(5,2),(5,2)]]
.empty
.empty)))
(.node [(14,2)] [[]]
(.node [(11,2),(5,2),(2,2)] [[(5,2),(2,2)]]
(.node [(11,2),(2,2)] [[(2,2)]]
(.node [(8,2)] [[]]
.empty
.empty)
.empty)
(.node [(11,2),(5,2),(5,2)] [[(5,2),(5,2),(2,2)],[(5,2),(5,2),(5,2)]]
.empty
.empty))
(.node [(17,2),(5,2),(2,2)] [[(5,2),(2,2)]]
(.node [(17,2),(2,2)] [[(2,2)]]
.empty
.empty)
(.node [(17,2),(5,2),(5,2)] [[(5,2),(5,2),(2,2)],[(5,2),(5,2),(5,2)]]
.empty
.empty)))))
  plans := (.node (0,[4,6],[(1,2),(5,2)]) ⟨0,2,2,[7],[(5,2),(5,2)],22⟩
(.node (0,[1,6],[(11,2),(2,2)]) ⟨0,2,2,[4,6],[(1,2),(5,2),(2,2)],21⟩
(.node (0,[1],[(17,2),(2,2)]) ⟨0,2,2,[4],[(1,2),(11,2),(2,2)],21⟩
(.node (0,[1],[(5,2),(8,2)]) ⟨0,2,2,[4],[(3,1),(8,2)],23⟩
(.node (0,[1],[(4,2)]) ⟨0,2,2,[1,3],[(1,1)],12⟩
(.node (0,[],[]) ⟨0,2,2,[3],[(1,2)],21⟩
.empty
.empty)
(.node (0,[1],[(5,2),(1,2)]) ⟨0,2,2,[4],[(3,1),(1,2)],23⟩
.empty
.empty))
(.node (0,[1],[(7,2)]) ⟨0,2,2,[4],[(1,2),(1,2)],21⟩
(.node (0,[1],[(5,2),(11,2)]) ⟨0,2,2,[4],[(3,1),(11,2)],23⟩
.empty
.empty)
(.node (0,[1],[(14,2)]) ⟨0,2,2,[4],[(1,2),(8,2)],21⟩
.empty
.empty)))
(.node (0,[1,6],[(2,2)]) ⟨0,2,2,[4,6],[],9⟩
(.node (0,[1,3],[(1,1)]) ⟨0,2,2,[4],[(2,1)],13⟩
(.node (0,[1],[(17,2),(5,2)]) ⟨0,2,2,[4],[(1,2),(11,2),(5,2)],21⟩
.empty
.empty)
(.node (0,[1,6],[(1,2)]) ⟨0,2,2,[7],[(2,2)],13⟩
.empty
.empty))
(.node (0,[1,6],[(5,2),(5,2)]) ⟨0,2,2,[4,6],[(3,1),(5,2)],23⟩
(.node (0,[1,6],[(5,2),(2,2)]) ⟨0,2,2,[4,6],[(3,1),(2,2)],23⟩
.empty
.empty)
(.node (0,[1,6],[(8,2)]) ⟨0,2,2,[4,6],[(1,2),(2,2)],21⟩
.empty
.empty))))
(.node (0,[4],[(1,2),(11,2)]) ⟨0,2,2,[1],[(5,2),(11,2)],22⟩
(.node (0,[1,12],[(5,2),(5,2)]) ⟨0,2,2,[4,12],[(3,1),(5,2)],23⟩
(.node (0,[1,12],[(2,2)]) ⟨0,2,2,[4,12],[],9⟩
(.node (0,[1,6],[(11,2),(5,2)]) ⟨0,2,2,[4,6],[(1,2),(5,2),(5,2)],21⟩
.empty
.empty)
(.node (0,[1,12],[(5,2),(2,2)]) ⟨0,2,2,[4,12],[(3,1),(2,2)],23⟩
.empty
.empty))
(.node (0,[4],[(1,2),(1,2)]) ⟨0,2,2,[1],[(5,2),(1,2)],22⟩
(.node (0,[3],[(1,2)]) ⟨0,2,2,[1],[(4,2)],19⟩
.empty
.empty)
(.node (0,[4],[(1,2),(8,2)]) ⟨0,2,2,[1],[(5,2),(8,2)],22⟩
.empty
.empty)))
(.node (0,[4],[(3,1),(11,2)]) ⟨0,2,2,[1,6],[(11,2)],6⟩
(.node (0,[4],[(3,1),(1,2)]) ⟨0,2,2,[1,6],[(1,2)],6⟩
(.node (0,[4],[(2,1)]) ⟨0,2,2,[1],[(7,2)],36⟩
.empty
.empty)
(.node (0,[4],[(3,1),(8,2)]) ⟨0,2,2,[1,6],[(8,2)],6⟩
.empty
.empty))
(.node (0,[4,6],[(1,2),(2,2)]) ⟨0,2,2,[7],[(5,2),(2,2)],22⟩
(.node (0,[4,6],[]) ⟨0,2,2,[7,6],[(1,2)],21⟩
.empty
.empty)
.empty))))
(.node (0,[7,12],[(11,2),(2,2)]) ⟨0,2,2,[10,12],[(1,2),(5,2),(2,2)],21⟩
(.node (0,[7],[(5,2),(5,2)]) ⟨0,2,2,[10],[(3,1),(5,2)],23⟩
(.node (0,[4,12],[(3,1),(2,2)]) ⟨0,2,2,[1,6,12],[(2,2)],6⟩
(.node (0,[4,6],[(3,1),(5,2)]) ⟨0,2,2,[1,6,6],[(5,2)],6⟩
(.node (0,[4,6],[(3,1),(2,2)]) ⟨0,2,2,[1,6,6],[(2,2)],6⟩
.empty
.empty)
(.node (0,[4,12],[]) ⟨0,2,2,[7,12],[(1,2)],21⟩
.empty
.empty))
(.node (0,[7],[(2,2)]) ⟨0,2,2,[10],[],9⟩
(.node (0,[4,12],[(3,1),(5,2)]) ⟨0,2,2,[1,6,12],[(5,2)],6⟩
.empty
.empty)
(.node (0,[7],[(5,2),(2,2)]) ⟨0,2,2,[10],[(3,1),(2,2)],23⟩
.empty
.empty)))
(.node (0,[7,6],[(11,2),(5,2)]) ⟨0,2,2,[10,6],[(1,2),(5,2),(5,2)],21⟩
(.node (0,[7,6],[(8,2)]) ⟨0,2,2,[10,6],[(1,2),(2,2)],21⟩
(.node (0,[7,6],[(1,2)]) ⟨0,2,2,[7],[(8,2)],31⟩
.empty
.empty)
(.node (0,[7,6],[(11,2),(2,2)]) ⟨0,2,2,[10,6],[(1,2),(5,2),(2,2)],21⟩
.empty
.empty))
(.node (0,[7,12],[(8,2)]) ⟨0,2,2,[10,12],[(1,2),(2,2)],21⟩
(.node (0,[7,12],[(1,2)]) ⟨0,2,2,[13],[(8,2)],31⟩
.empty
.empty)
.empty)))
(.node (0,[10,12],[(1,2),(5,2)]) ⟨0,2,2,[13],[(11,2),(5,2)],40⟩
(.node (0,[10],[(3,1),(5,2)]) ⟨0,2,2,[1,12],[(5,2)],6⟩
(.node (0,[10],[]) ⟨0,2,2,[13],[(1,2)],21⟩
(.node (0,[7,12],[(11,2),(5,2)]) ⟨0,2,2,[10,12],[(1,2),(5,2),(5,2)],21⟩
.empty
.empty)
(.node (0,[10],[(3,1),(2,2)]) ⟨0,2,2,[1,12],[(2,2)],6⟩
.empty
.empty))
(.node (0,[10,6],[(1,2),(5,2)]) ⟨0,2,2,[7],[(11,2),(5,2)],40⟩
(.node (0,[10,6],[(1,2),(2,2)]) ⟨0,2,2,[7],[(11,2),(2,2)],40⟩
.empty
.empty)
(.node (0,[10,12],[(1,2),(2,2)]) ⟨0,2,2,[13],[(11,2),(2,2)],40⟩
.empty
.empty)))
(.node (0,[13],[(11,2),(5,2)]) ⟨0,2,2,[16],[(1,2),(5,2),(5,2)],21⟩
(.node (0,[13],[(8,2)]) ⟨0,2,2,[16],[(1,2),(2,2)],21⟩
(.node (0,[13],[(1,2)]) ⟨0,2,2,[1],[(14,2)],49⟩
.empty
.empty)
(.node (0,[13],[(11,2),(2,2)]) ⟨0,2,2,[16],[(1,2),(5,2),(2,2)],21⟩
.empty
.empty))
(.node (0,[16],[(1,2),(5,2)]) ⟨0,2,2,[1],[(17,2),(5,2)],58⟩
(.node (0,[16],[(1,2),(2,2)]) ⟨0,2,2,[1],[(17,2),(2,2)],58⟩
.empty
.empty)
.empty)))))
}
theorem part4_checked : part4.all (fun s _ => checkState cert s) = true := by decide
theorem part5_checked : part5.all (fun s _ => checkState cert s) = true := by decide
theorem part3_key : checkState cert (0,[1],[(5,2),(11,2),(5,2)]) = true := by decide
theorem part3_checked : part3.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1],[(5,2),(11,2),(5,2)]) () part4 part5 part3_key part4_checked part5_checked
theorem part7_checked : part7.all (fun s _ => checkState cert s) = true := by decide
theorem part8_checked : part8.all (fun s _ => checkState cert s) = true := by decide
theorem part6_key : checkState cert (0,[1,6,6],[(2,2)]) = true := by decide
theorem part6_checked : part6.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,6,6],[(2,2)]) () part7 part8 part6_key part7_checked part8_checked
theorem part2_key : checkState cert (0,[1,3],[(1,1)]) = true := by decide
theorem part2_checked : part2.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,3],[(1,1)]) () part3 part6 part2_key part3_checked part6_checked
theorem part11_checked : part11.all (fun s _ => checkState cert s) = true := by decide
theorem part12_checked : part12.all (fun s _ => checkState cert s) = true := by decide
theorem part10_key : checkState cert (0,[3],[(1,2)]) = true := by decide
theorem part10_checked : part10.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[3],[(1,2)]) () part11 part12 part10_key part11_checked part12_checked
theorem part14_checked : part14.all (fun s _ => checkState cert s) = true := by decide
theorem part15_checked : part15.all (fun s _ => checkState cert s) = true := by decide
theorem part13_key : checkState cert (0,[4,6],[(1,2),(5,2),(5,2)]) = true := by decide
theorem part13_checked : part13.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,6],[(1,2),(5,2),(5,2)]) () part14 part15 part13_key part14_checked part15_checked
theorem part9_key : checkState cert (0,[4],[(3,1),(1,2)]) = true := by decide
theorem part9_checked : part9.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4],[(3,1),(1,2)]) () part10 part13 part9_key part10_checked part13_checked
theorem part1_key : checkState cert (0,[1,6,12],[(5,2),(5,2),(2,2)]) = true := by decide
theorem part1_checked : part1.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,6,12],[(5,2),(5,2),(2,2)]) () part2 part9 part1_key part2_checked part9_checked
theorem part19_checked : part19.all (fun s _ => checkState cert s) = true := by decide
theorem part20_checked : part20.all (fun s _ => checkState cert s) = true := by decide
theorem part18_key : checkState cert (0,[4,12],[(3,1),(5,2),(5,2)]) = true := by decide
theorem part18_checked : part18.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,12],[(3,1),(5,2),(5,2)]) () part19 part20 part18_key part19_checked part20_checked
theorem part22_checked : part22.all (fun s _ => checkState cert s) = true := by decide
theorem part23_checked : part23.all (fun s _ => checkState cert s) = true := by decide
theorem part21_key : checkState cert (0,[7,6,12],[(11,2),(2,2)]) = true := by decide
theorem part21_checked : part21.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[7,6,12],[(11,2),(2,2)]) () part22 part23 part21_key part22_checked part23_checked
theorem part17_key : checkState cert (0,[7,6,6],[(8,2)]) = true := by decide
theorem part17_checked : part17.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[7,6,6],[(8,2)]) () part18 part21 part17_key part18_checked part21_checked
theorem part26_checked : part26.all (fun s _ => checkState cert s) = true := by decide
theorem part27_checked : part27.all (fun s _ => checkState cert s) = true := by decide
theorem part25_key : checkState cert (0,[10,6,6],[(1,2),(2,2)]) = true := by decide
theorem part25_checked : part25.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[10,6,6],[(1,2),(2,2)]) () part26 part27 part25_key part26_checked part27_checked
theorem part28_checked : part28.all (fun s _ => checkState cert s) = true := by decide
theorem part24_key : checkState cert (0,[10,12],[(1,2),(2,2)]) = true := by decide
theorem part24_checked : part24.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[10,12],[(1,2),(2,2)]) () part25 part28 part24_key part25_checked part28_checked
theorem part16_key : checkState cert (0,[7,12],[(11,2),(5,2),(2,2)]) = true := by decide
theorem part16_checked : part16.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[7,12],[(11,2),(5,2),(2,2)]) () part17 part24 part16_key part17_checked part24_checked
theorem part0_key : checkState cert (0,[4,6,12],[(3,1),(2,2)]) = true := by decide
theorem part0_checked : part0.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,6,12],[(3,1),(2,2)]) () part1 part16 part0_key part1_checked part16_checked

theorem graph_checked : check cert = true :=
  check_from_parts cert (by decide) part0_checked
theorem local_checked : checkLocalAll chunkEncoding table cert = true := by decide
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,15,11,24,13,22,17,19,10,20,3,14]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert chunkEncoding table cert graph_checked local_checked m hm)
#print axioms cover
end BB6.Agent2Raw132LCFastBank.L6505
