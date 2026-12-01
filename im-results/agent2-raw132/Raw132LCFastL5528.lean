import Raw132LCFastBridge
import Raw132RunStackFastChunks
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LCFastBank.L5528
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2RunStackFast BB6.Agent2RunStackEncoding
/-- 1RB0LA1RC---0RD1LE0RE1RF1LC1LA1LC0LA; generated from a finite unbounded-stack closure. -/
def table : PartialMachine := FAR.fromCodes [7,0,11,24,13,18,17,23,10,2,10,0]
def part4 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[],[(4,5),(2,5),(2,5)]) ()
(.node (0,[],[(4,5)]) ()
(.node (0,[],[(2,5)]) ()
(.node (0,[],[]) ()
.empty
.empty)
.empty)
(.node (0,[],[(4,5),(2,5)]) ()
.empty
.empty))
(.node (0,[],[(4,5),(2,10)]) ()
(.node (0,[],[(4,5),(2,5),(2,10)]) ()
.empty
.empty)
(.node (0,[],[(4,10)]) ()
.empty
.empty)))
def part5 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2],[(2,4),(2,10)]) ()
(.node (0,[0,2],[(2,4),(2,5),(2,5)]) ()
(.node (0,[0,2],[(2,4),(2,5)]) ()
.empty
.empty)
(.node (0,[0,2],[(2,4),(2,5),(2,10)]) ()
.empty
.empty))
(.node (0,[0,6,2],[(2,4)]) ()
(.node (0,[0,2],[(2,9)]) ()
.empty
.empty)
(.node (0,[0,6,2],[(2,4),(2,5)]) ()
.empty
.empty)))
def part3 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2],[(2,4)]) () part4 part5
def part7 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,6,6],[(2,4)]) ()
(.node (0,[0,6,2],[(2,4),(2,10)]) ()
(.node (0,[0,6,2],[(2,4),(2,5),(2,10)]) ()
.empty
.empty)
(.node (0,[0,6,2],[(2,9)]) ()
.empty
.empty))
(.node (0,[0,6,6],[(2,4),(2,5),(2,5)]) ()
(.node (0,[0,6,6],[(2,4),(2,5)]) ()
.empty
.empty)
(.node (0,[0,6,6],[(2,4),(2,5),(2,10)]) ()
.empty
.empty)))
def part8 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2],[(6,5)]) ()
(.node (0,[2],[(2,1)]) ()
(.node (0,[0,6,6],[(2,9)]) ()
.empty
.empty)
(.node (0,[2],[(2,3)]) ()
.empty
.empty))
(.node (0,[2],[(8,5),(2,5)]) ()
(.node (0,[2],[(8,5)]) ()
.empty
.empty)
(.node (0,[2],[(8,5),(2,5),(2,5)]) ()
.empty
.empty)))
def part6 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,6,6],[(2,4),(2,10)]) () part7 part8
def part2 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,6,2],[(2,4),(2,5),(2,5)]) () part3 part6
def part11 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2],[(2,2),(2,5)]) ()
(.node (0,[2],[(8,10)]) ()
(.node (0,[2],[(8,5),(2,10)]) ()
.empty
.empty)
(.node (0,[2,2],[(2,2)]) ()
.empty
.empty))
(.node (0,[2,2],[(2,2),(2,5),(2,10)]) ()
(.node (0,[2,2],[(2,2),(2,5),(2,5)]) ()
.empty
.empty)
(.node (0,[2,2],[(2,2),(2,10)]) ()
.empty
.empty)))
def part12 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,6,2],[(2,2),(2,5),(2,10)]) ()
(.node (0,[2,6,2],[(2,2),(2,5)]) ()
(.node (0,[2,6,2],[(2,2)]) ()
.empty
.empty)
(.node (0,[2,6,2],[(2,2),(2,5),(2,5)]) ()
.empty
.empty))
(.node (0,[2,6,2],[(2,7)]) ()
(.node (0,[2,6,2],[(2,2),(2,10)]) ()
.empty
.empty)
(.node (0,[2,6,6],[(2,2)]) ()
.empty
.empty)))
def part10 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2],[(2,7)]) () part11 part12
def part14 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,6,6],[(2,7)]) ()
(.node (0,[2,6,6],[(2,2),(2,5),(2,10)]) ()
(.node (0,[2,6,6],[(2,2),(2,5),(2,5)]) ()
.empty
.empty)
(.node (0,[2,6,6],[(2,2),(2,10)]) ()
.empty
.empty))
(.node (0,[4],[(2,1),(1,5)]) ()
(.node (0,[4],[(2,1)]) ()
.empty
.empty)
(.node (0,[4],[(2,1),(3,5)]) ()
.empty
.empty)))
def part15 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2],[(2,5)]) ()
(.node (0,[4],[(2,1),(3,10)]) ()
(.node (0,[4],[(2,1),(3,5),(2,10)]) ()
.empty
.empty)
(.node (0,[4,2],[]) ()
.empty
.empty))
(.node (0,[4,2],[(4,5),(2,5)]) ()
(.node (0,[4,2],[(4,5)]) ()
.empty
.empty)
(.node (0,[4,2],[(4,5),(2,5),(2,5)]) ()
.empty
.empty)))
def part13 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4],[(2,1),(3,5),(2,5)]) () part14 part15
def part9 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,6,6],[(2,2),(2,5)]) () part10 part13
def part1 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2],[(8,5),(2,5),(2,10)]) () part2 part9
def part19 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,6,2],[(2,5)]) ()
(.node (0,[4,2],[(4,10)]) ()
(.node (0,[4,2],[(4,5),(2,10)]) ()
.empty
.empty)
(.node (0,[4,6,2],[]) ()
.empty
.empty))
(.node (0,[4,6,2],[(4,5),(2,5)]) ()
(.node (0,[4,6,2],[(4,5)]) ()
.empty
.empty)
(.node (0,[4,6,2],[(4,5),(2,5),(2,5)]) ()
.empty
.empty)))
def part20 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,6,6],[(2,5)]) ()
(.node (0,[4,6,2],[(4,10)]) ()
(.node (0,[4,6,2],[(4,5),(2,10)]) ()
.empty
.empty)
(.node (0,[4,6,6],[]) ()
.empty
.empty))
(.node (0,[4,6,6],[(4,5),(2,5)]) ()
(.node (0,[4,6,6],[(4,5)]) ()
.empty
.empty)
(.node (0,[4,6,6],[(4,5),(2,5),(2,5)]) ()
.empty
.empty)))
def part18 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,6,2],[(4,5),(2,5),(2,10)]) () part19 part20
def part22 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[6,2],[(2,3)]) ()
(.node (0,[4,6,6],[(4,10)]) ()
(.node (0,[4,6,6],[(4,5),(2,10)]) ()
.empty
.empty)
(.node (0,[6,2],[(2,1)]) ()
.empty
.empty))
(.node (0,[6,2],[(8,5)]) ()
(.node (0,[6,2],[(6,5)]) ()
.empty
.empty)
(.node (0,[6,2],[(8,5),(2,5)]) ()
.empty
.empty)))
def part23 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[6,6,2],[(2,1)]) ()
(.node (0,[6,2],[(8,5),(2,10)]) ()
(.node (0,[6,2],[(8,5),(2,5),(2,10)]) ()
.empty
.empty)
(.node (0,[6,2],[(8,10)]) ()
.empty
.empty))
(.node (0,[6,6,2],[(6,5)]) ()
(.node (0,[6,6,2],[(2,3)]) ()
.empty
.empty)
(.node (0,[6,6,2],[(8,5)]) ()
.empty
.empty)))
def part21 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[6,2],[(8,5),(2,5),(2,5)]) () part22 part23
def part17 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,6,6],[(4,5),(2,5),(2,10)]) () part18 part21
def part26 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[6,6,2],[(8,10)]) ()
(.node (0,[6,6,2],[(8,5),(2,5),(2,10)]) ()
(.node (0,[6,6,2],[(8,5),(2,5),(2,5)]) ()
.empty
.empty)
(.node (0,[6,6,2],[(8,5),(2,10)]) ()
.empty
.empty))
(.node (0,[6,6,6],[(2,3)]) ()
(.node (0,[6,6,6],[(2,1)]) ()
.empty
.empty)
(.node (0,[6,6,6],[(6,5)]) ()
.empty
.empty)))
def part27 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[6,6,6],[(8,5),(2,10)]) ()
(.node (0,[6,6,6],[(8,5),(2,5),(2,5)]) ()
(.node (0,[6,6,6],[(8,5),(2,5)]) ()
.empty
.empty)
(.node (0,[6,6,6],[(8,5),(2,5),(2,10)]) ()
.empty
.empty))
(.node (0,[8,2],[(2,1)]) ()
(.node (0,[6,6,6],[(8,10)]) ()
.empty
.empty)
(.node (0,[8,2],[(2,1),(1,5)]) ()
.empty
.empty)))
def part25 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[6,6,6],[(8,5)]) () part26 part27
def part29 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[8,6,2],[(2,1)]) ()
(.node (0,[8,2],[(2,1),(3,5),(2,10)]) ()
(.node (0,[8,2],[(2,1),(3,5),(2,5)]) ()
.empty
.empty)
(.node (0,[8,2],[(2,1),(3,10)]) ()
.empty
.empty))
(.node (0,[8,6,2],[(2,1),(3,5)]) ()
(.node (0,[8,6,2],[(2,1),(1,5)]) ()
.empty
.empty)
(.node (0,[8,6,2],[(2,1),(3,5),(2,5)]) ()
.empty
.empty)))
def part30 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[8,6,6],[(2,1),(3,5)]) ()
(.node (0,[8,6,6],[(2,1)]) ()
(.node (0,[8,6,2],[(2,1),(3,10)]) ()
.empty
.empty)
(.node (0,[8,6,6],[(2,1),(1,5)]) ()
.empty
.empty))
(.node (0,[8,6,6],[(2,1),(3,5),(2,10)]) ()
(.node (0,[8,6,6],[(2,1),(3,5),(2,5)]) ()
.empty
.empty)
(.node (0,[8,6,6],[(2,1),(3,10)]) ()
.empty
.empty)))
def part28 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[8,6,2],[(2,1),(3,5),(2,10)]) () part29 part30
def part24 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[8,2],[(2,1),(3,5)]) () part25 part28
def part16 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[6,6,2],[(8,5),(2,5)]) () part17 part24
def part0 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2],[(4,5),(2,5),(2,10)]) () part1 part16

def cert : Certificate := {
  depth := 3
  ctxL := 1
  ctxR := 2
  states := part0
  leftEdges := (.node [4,2] [[2]]
(.node [2] [[]]
(.node [0,6,2] [[6,2]]
(.node [0,2] [[2]]
(.node [] [[]]
.empty
.empty)
.empty)
(.node [0,6,6] [[6,6,2],[6,6,6]]
.empty
.empty))
(.node [2,6,6] [[6,6,2],[6,6,6]]
(.node [2,6,2] [[6,2]]
(.node [2,2] [[2]]
.empty
.empty)
.empty)
(.node [4] [[]]
.empty
.empty)))
(.node [6,6,6] [[6,6,2],[6,6,6]]
(.node [6,2] [[2]]
(.node [4,6,6] [[6,6,2],[6,6,6]]
(.node [4,6,2] [[6,2]]
.empty
.empty)
.empty)
(.node [6,6,2] [[6,2]]
.empty
.empty))
(.node [8,6,2] [[6,2]]
(.node [8,2] [[2]]
.empty
.empty)
(.node [8,6,6] [[6,6,2],[6,6,6]]
.empty
.empty))))
  rightEdges := (.node [(2,5),(2,10)] [[(2,10)]]
(.node [(2,2),(2,5),(2,10)] [[(2,5),(2,10)]]
(.node [(2,1),(3,5),(2,5)] [[(3,5),(2,5)],[(3,5),(2,5),(2,5)],[(3,5),(2,5),(2,10)]]
(.node [(2,1)] [[]]
(.node [(1,5)] [[]]
(.node [] [[]]
.empty
.empty)
.empty)
(.node [(2,1),(3,5)] [[(3,5)]]
(.node [(2,1),(1,5)] [[(1,5)]]
.empty
.empty)
.empty))
(.node [(2,2)] [[]]
(.node [(2,1),(3,10)] [[(3,10)]]
(.node [(2,1),(3,5),(2,10)] [[(3,5),(2,10)]]
.empty
.empty)
.empty)
(.node [(2,2),(2,5),(2,5)] [[(2,5),(2,5)],[(2,5),(2,5),(2,5)],[(2,5),(2,5),(2,10)]]
(.node [(2,2),(2,5)] [[(2,5)]]
.empty
.empty)
.empty)))
(.node [(2,4),(2,5),(2,10)] [[(2,5),(2,10)]]
(.node [(2,4)] [[]]
(.node [(2,3)] [[]]
(.node [(2,2),(2,10)] [[(2,10)]]
.empty
.empty)
.empty)
(.node [(2,4),(2,5),(2,5)] [[(2,5),(2,5)],[(2,5),(2,5),(2,5)],[(2,5),(2,5),(2,10)]]
(.node [(2,4),(2,5)] [[(2,5)]]
.empty
.empty)
.empty))
(.node [(2,5),(2,5)] [[(2,5)]]
(.node [(2,5)] [[]]
(.node [(2,4),(2,10)] [[(2,10)]]
.empty
.empty)
.empty)
(.node [(2,5),(2,5),(2,10)] [[(2,5),(2,10)]]
(.node [(2,5),(2,5),(2,5)] [[(2,5),(2,5)],[(2,5),(2,5),(2,5)],[(2,5),(2,5),(2,10)]]
.empty
.empty)
.empty))))
(.node [(4,5),(2,5),(2,5)] [[(2,5),(2,5)],[(2,5),(2,5),(2,5)],[(2,5),(2,5),(2,10)]]
(.node [(3,5),(2,5),(2,5)] [[(2,5),(2,5)],[(2,5),(2,5),(2,5)],[(2,5),(2,5),(2,10)]]
(.node [(2,10)] [[]]
(.node [(2,9)] [[]]
(.node [(2,7)] [[]]
.empty
.empty)
.empty)
(.node [(3,5),(2,5)] [[(2,5)]]
(.node [(3,5)] [[]]
.empty
.empty)
.empty))
(.node [(3,10)] [[]]
(.node [(3,5),(2,10)] [[(2,10)]]
(.node [(3,5),(2,5),(2,10)] [[(2,5),(2,10)]]
.empty
.empty)
.empty)
(.node [(4,5),(2,5)] [[(2,5)]]
(.node [(4,5)] [[]]
.empty
.empty)
.empty)))
(.node [(8,5),(2,5)] [[(2,5)]]
(.node [(4,10)] [[]]
(.node [(4,5),(2,10)] [[(2,10)]]
(.node [(4,5),(2,5),(2,10)] [[(2,5),(2,10)]]
.empty
.empty)
.empty)
(.node [(8,5)] [[]]
(.node [(6,5)] [[]]
.empty
.empty)
.empty))
(.node [(8,5),(2,10)] [[(2,10)]]
(.node [(8,5),(2,5),(2,10)] [[(2,5),(2,10)]]
(.node [(8,5),(2,5),(2,5)] [[(2,5),(2,5)],[(2,5),(2,5),(2,5)],[(2,5),(2,5),(2,10)]]
.empty
.empty)
.empty)
(.node [(8,10)] [[]]
.empty
.empty)))))
  plans := (.node (0,[4],[]) ⟨0,1,2,[6],[(2,1)],14⟩
(.node (0,[2],[(2,1)]) ⟨0,1,2,[],[(2,5)],11⟩
(.node (0,[],[(4,10)]) ⟨0,1,2,[0,2],[(2,9)],9⟩
(.node (0,[],[(4,5)]) ⟨0,1,2,[0,2],[(2,4)],9⟩
(.node (0,[],[(2,5)]) ⟨0,1,2,[2],[(2,3)],6⟩
(.node (0,[],[]) ⟨0,1,2,[2],[(2,1)],14⟩
.empty
.empty)
.empty)
(.node (0,[],[(4,5),(2,10)]) ⟨0,1,2,[0,2],[(2,4),(2,10)],9⟩
(.node (0,[],[(4,5),(2,5)]) ⟨0,1,2,[0,2],[(2,4),(2,5)],9⟩
.empty
.empty)
.empty))
(.node (0,[0],[(2,4),(2,10)]) ⟨0,1,2,[2],[(2,2),(2,10)],6⟩
(.node (0,[0],[(2,4),(2,5)]) ⟨0,1,2,[2],[(2,2),(2,5)],6⟩
(.node (0,[0],[(2,4)]) ⟨0,1,2,[2],[(2,2)],6⟩
.empty
.empty)
.empty)
(.node (0,[0],[(2,9)]) ⟨0,1,2,[2],[(2,7)],6⟩
.empty
.empty)))
(.node (0,[2],[(6,5)]) ⟨0,1,2,[4],[(2,1),(1,5)],14⟩
(.node (0,[2],[(2,2),(2,10)]) ⟨0,1,2,[4],[(4,10)],6⟩
(.node (0,[2],[(2,2),(2,5)]) ⟨0,1,2,[4],[(4,5)],6⟩
(.node (0,[2],[(2,2)]) ⟨0,1,2,[4],[],6⟩
.empty
.empty)
.empty)
(.node (0,[2],[(2,7)]) ⟨0,1,2,[4],[(2,5)],6⟩
(.node (0,[2],[(2,3)]) ⟨0,1,2,[4],[(2,1)],6⟩
.empty
.empty)
.empty))
(.node (0,[2],[(8,5),(2,10)]) ⟨0,1,2,[4],[(2,1),(3,5),(2,10)],14⟩
(.node (0,[2],[(8,5),(2,5)]) ⟨0,1,2,[4],[(2,1),(3,5),(2,5)],14⟩
(.node (0,[2],[(8,5)]) ⟨0,1,2,[4],[(2,1),(3,5)],14⟩
.empty
.empty)
.empty)
(.node (0,[2],[(8,10)]) ⟨0,1,2,[4],[(2,1),(3,10)],14⟩
.empty
.empty))))
(.node (0,[6],[(2,3)]) ⟨0,1,2,[8],[(2,1)],6⟩
(.node (0,[4],[(4,5)]) ⟨0,1,2,[0,6],[(2,4)],9⟩
(.node (0,[4],[(2,1),(3,5)]) ⟨0,1,2,[],[(4,5),(2,5)],13⟩
(.node (0,[4],[(2,1),(1,5)]) ⟨0,1,2,[],[(4,10)],13⟩
(.node (0,[4],[(2,1)]) ⟨0,1,2,[],[(4,5)],13⟩
.empty
.empty)
.empty)
(.node (0,[4],[(2,5)]) ⟨0,1,2,[6],[(2,3)],6⟩
(.node (0,[4],[(2,1),(3,10)]) ⟨0,1,2,[],[(4,5),(2,10)],13⟩
.empty
.empty)
.empty))
(.node (0,[4],[(4,10)]) ⟨0,1,2,[0,6],[(2,9)],9⟩
(.node (0,[4],[(4,5),(2,10)]) ⟨0,1,2,[0,6],[(2,4),(2,10)],9⟩
(.node (0,[4],[(4,5),(2,5)]) ⟨0,1,2,[0,6],[(2,4),(2,5)],9⟩
.empty
.empty)
.empty)
(.node (0,[6],[(2,1)]) ⟨0,1,2,[],[(6,5)],15⟩
.empty
.empty)))
(.node (0,[6],[(8,10)]) ⟨0,1,2,[8],[(2,1),(3,10)],14⟩
(.node (0,[6],[(8,5),(2,5)]) ⟨0,1,2,[8],[(2,1),(3,5),(2,5)],14⟩
(.node (0,[6],[(8,5)]) ⟨0,1,2,[8],[(2,1),(3,5)],14⟩
(.node (0,[6],[(6,5)]) ⟨0,1,2,[8],[(2,1),(1,5)],14⟩
.empty
.empty)
.empty)
(.node (0,[6],[(8,5),(2,10)]) ⟨0,1,2,[8],[(2,1),(3,5),(2,10)],14⟩
.empty
.empty))
(.node (0,[8],[(2,1),(3,5)]) ⟨0,1,2,[],[(8,5),(2,5)],17⟩
(.node (0,[8],[(2,1),(1,5)]) ⟨0,1,2,[],[(8,10)],17⟩
(.node (0,[8],[(2,1)]) ⟨0,1,2,[],[(8,5)],17⟩
.empty
.empty)
.empty)
(.node (0,[8],[(2,1),(3,10)]) ⟨0,1,2,[],[(8,5),(2,10)],17⟩
.empty
.empty)))))
}
theorem part4_checked : part4.all (fun s _ => checkState cert s) = true := by decide
theorem part5_checked : part5.all (fun s _ => checkState cert s) = true := by decide
theorem part3_key : checkState cert (0,[0,2],[(2,4)]) = true := by decide
theorem part3_checked : part3.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2],[(2,4)]) () part4 part5 part3_key part4_checked part5_checked
theorem part7_checked : part7.all (fun s _ => checkState cert s) = true := by decide
theorem part8_checked : part8.all (fun s _ => checkState cert s) = true := by decide
theorem part6_key : checkState cert (0,[0,6,6],[(2,4),(2,10)]) = true := by decide
theorem part6_checked : part6.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,6,6],[(2,4),(2,10)]) () part7 part8 part6_key part7_checked part8_checked
theorem part2_key : checkState cert (0,[0,6,2],[(2,4),(2,5),(2,5)]) = true := by decide
theorem part2_checked : part2.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,6,2],[(2,4),(2,5),(2,5)]) () part3 part6 part2_key part3_checked part6_checked
theorem part11_checked : part11.all (fun s _ => checkState cert s) = true := by decide
theorem part12_checked : part12.all (fun s _ => checkState cert s) = true := by decide
theorem part10_key : checkState cert (0,[2,2],[(2,7)]) = true := by decide
theorem part10_checked : part10.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2],[(2,7)]) () part11 part12 part10_key part11_checked part12_checked
theorem part14_checked : part14.all (fun s _ => checkState cert s) = true := by decide
theorem part15_checked : part15.all (fun s _ => checkState cert s) = true := by decide
theorem part13_key : checkState cert (0,[4],[(2,1),(3,5),(2,5)]) = true := by decide
theorem part13_checked : part13.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4],[(2,1),(3,5),(2,5)]) () part14 part15 part13_key part14_checked part15_checked
theorem part9_key : checkState cert (0,[2,6,6],[(2,2),(2,5)]) = true := by decide
theorem part9_checked : part9.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,6,6],[(2,2),(2,5)]) () part10 part13 part9_key part10_checked part13_checked
theorem part1_key : checkState cert (0,[2],[(8,5),(2,5),(2,10)]) = true := by decide
theorem part1_checked : part1.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2],[(8,5),(2,5),(2,10)]) () part2 part9 part1_key part2_checked part9_checked
theorem part19_checked : part19.all (fun s _ => checkState cert s) = true := by decide
theorem part20_checked : part20.all (fun s _ => checkState cert s) = true := by decide
theorem part18_key : checkState cert (0,[4,6,2],[(4,5),(2,5),(2,10)]) = true := by decide
theorem part18_checked : part18.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,6,2],[(4,5),(2,5),(2,10)]) () part19 part20 part18_key part19_checked part20_checked
theorem part22_checked : part22.all (fun s _ => checkState cert s) = true := by decide
theorem part23_checked : part23.all (fun s _ => checkState cert s) = true := by decide
theorem part21_key : checkState cert (0,[6,2],[(8,5),(2,5),(2,5)]) = true := by decide
theorem part21_checked : part21.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[6,2],[(8,5),(2,5),(2,5)]) () part22 part23 part21_key part22_checked part23_checked
theorem part17_key : checkState cert (0,[4,6,6],[(4,5),(2,5),(2,10)]) = true := by decide
theorem part17_checked : part17.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,6,6],[(4,5),(2,5),(2,10)]) () part18 part21 part17_key part18_checked part21_checked
theorem part26_checked : part26.all (fun s _ => checkState cert s) = true := by decide
theorem part27_checked : part27.all (fun s _ => checkState cert s) = true := by decide
theorem part25_key : checkState cert (0,[6,6,6],[(8,5)]) = true := by decide
theorem part25_checked : part25.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[6,6,6],[(8,5)]) () part26 part27 part25_key part26_checked part27_checked
theorem part29_checked : part29.all (fun s _ => checkState cert s) = true := by decide
theorem part30_checked : part30.all (fun s _ => checkState cert s) = true := by decide
theorem part28_key : checkState cert (0,[8,6,2],[(2,1),(3,5),(2,10)]) = true := by decide
theorem part28_checked : part28.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[8,6,2],[(2,1),(3,5),(2,10)]) () part29 part30 part28_key part29_checked part30_checked
theorem part24_key : checkState cert (0,[8,2],[(2,1),(3,5)]) = true := by decide
theorem part24_checked : part24.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[8,2],[(2,1),(3,5)]) () part25 part28 part24_key part25_checked part28_checked
theorem part16_key : checkState cert (0,[6,6,2],[(8,5),(2,5)]) = true := by decide
theorem part16_checked : part16.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[6,6,2],[(8,5),(2,5)]) () part17 part24 part16_key part17_checked part24_checked
theorem part0_key : checkState cert (0,[4,2],[(4,5),(2,5),(2,10)]) = true := by decide
theorem part0_checked : part0.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2],[(4,5),(2,5),(2,10)]) () part1 part16 part0_key part1_checked part16_checked

theorem graph_checked : check cert = true :=
  check_from_parts cert (by decide) part0_checked
theorem local_checked : checkLocalAll chunkEncoding table cert = true := by decide
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,18,17,23,10,2,10,0]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert chunkEncoding table cert graph_checked local_checked m hm)
#print axioms cover
end BB6.Agent2Raw132LCFastBank.L5528
