import Raw132LCFastBridge
import Raw132RunStackFastChunks
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LCFastBank.L8060
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2RunStackFast BB6.Agent2RunStackEncoding
/-- 1RB1RD1RC---0RD1LF0RE1RE1LC1RA0LD0LF; generated from a finite unbounded-stack closure. -/
def table : PartialMachine := FAR.fromCodes [7,15,11,24,13,22,17,19,10,3,12,20]
def part7 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4,4],[(2,2),(3,2)]) ()
(.node (0,[2,4,4],[(1,4)]) ()
(.node (0,[2,4,4],[]) ()
(.node (0,[],[]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,4],[(2,2),(2,4)]) ()
(.node (0,[2,4,4],[(2,2)]) ()
.empty
.empty)
.empty))
(.node (0,[2,4,4],[(2,2),(3,2),(3,4)]) ()
(.node (0,[2,4,4],[(2,2),(3,2),(3,2)]) ()
(.node (0,[2,4,4],[(2,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,4],[(2,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part8 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4,6],[(1,4)]) ()
(.node (0,[2,4,4],[(3,4)]) ()
(.node (0,[2,4,4],[(2,4),(4,2),(2,4)]) ()
(.node (0,[2,4,4],[(2,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,6],[]) ()
.empty
.empty))
(.node (0,[2,4,6],[(2,2),(3,2)]) ()
(.node (0,[2,4,6],[(2,2),(2,4)]) ()
(.node (0,[2,4,6],[(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,6],[(2,2),(3,2),(2,4)]) ()
.empty
.empty)))
def part6 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4,4],[(2,2),(3,4),(4,2)]) () part7 part8
def part10 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4,6],[(2,4),(4,2),(2,4)]) ()
(.node (0,[2,4,6],[(2,2),(3,4),(4,2)]) ()
(.node (0,[2,4,6],[(2,2),(3,2),(4,4)]) ()
(.node (0,[2,4,6],[(2,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,6],[(2,2),(4,4)]) ()
.empty
.empty))
(.node (0,[2,6,2],[(2,2),(2,4)]) ()
(.node (0,[2,6,2],[(2,2)]) ()
(.node (0,[2,4,6],[(3,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,6,2],[(2,2),(3,2)]) ()
.empty
.empty)))
def part11 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,6,2],[(2,2),(4,4)]) ()
(.node (0,[2,6,2],[(2,2),(3,2),(4,4)]) ()
(.node (0,[2,6,2],[(2,2),(3,2),(3,4)]) ()
(.node (0,[2,6,2],[(2,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (0,[2,6,2],[(2,2),(3,4),(4,2)]) ()
.empty
.empty))
(.node (0,[4,2,2],[(1,2),(3,2),(2,4)]) ()
(.node (0,[4,2,2],[(1,2),(3,2)]) ()
(.node (0,[4,0,4],[]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,2],[(1,2),(3,2),(3,2)]) ()
.empty
.empty)))
def part9 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,6,2],[(2,2),(3,2),(2,4)]) () part10 part11
def part5 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4,6],[(2,2),(3,2),(3,2)]) () part6 part9
def part14 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,2],[(2,2),(3,2),(4,4)]) ()
(.node (0,[4,2,2],[(2,2),(3,2),(2,4)]) ()
(.node (0,[4,2,2],[(2,2),(3,2)]) ()
(.node (0,[4,2,2],[(1,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,2],[(2,2),(3,2),(3,4)]) ()
(.node (0,[4,2,2],[(2,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty))
(.node (0,[4,2,3],[(1,2),(3,2),(3,2)]) ()
(.node (0,[4,2,3],[(1,2),(3,2),(2,4)]) ()
(.node (0,[4,2,3],[(1,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,3],[(1,2),(3,2),(3,4)]) ()
.empty
.empty)))
def part15 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,3],[(2,2),(3,2),(4,4)]) ()
(.node (0,[4,2,3],[(2,2),(3,2),(3,2)]) ()
(.node (0,[4,2,3],[(2,2),(3,2),(2,4)]) ()
(.node (0,[4,2,3],[(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,3],[(2,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (1,[1,0,4],[(0,2)]) ()
(.node (0,[5],[(1,4)]) ()
(.node (0,[4,3],[(2,4)]) ()
.empty
.empty)
.empty)
(.node (1,[1,2,2],[(0,2),(2,2),(3,2)]) ()
.empty
.empty)))
def part13 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,3],[(1,2),(3,2),(4,4)]) () part14 part15
def part17 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,2,2],[(1,2),(1,4),(2,2)]) ()
(.node (1,[1,2,2],[(1,2),(1,2),(5,2)]) ()
(.node (1,[1,2,2],[(1,2),(1,2),(1,4)]) ()
(.node (1,[1,2,2],[(1,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,2,2],[(1,2),(1,2),(6,2)]) ()
.empty
.empty))
(.node (1,[1,2,2],[(1,2),(6,2),(3,2)]) ()
(.node (1,[1,2,2],[(1,2),(5,2),(3,2)]) ()
(.node (1,[1,2,2],[(1,2),(1,4),(3,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,2,2],[(1,4),(2,2),(3,2)]) ()
.empty
.empty)))
def part18 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,2,2],[(6,2),(3,2)]) ()
(.node (1,[1,2,2],[(5,2),(3,2),(3,4)]) ()
(.node (1,[1,2,2],[(5,2),(3,2),(3,2)]) ()
(.node (1,[1,2,2],[(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,2,2],[(5,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (1,[1,2,2],[(6,2),(3,2),(3,4)]) ()
(.node (1,[1,2,2],[(6,2),(3,2),(3,2)]) ()
(.node (1,[1,2,2],[(6,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (1,[1,2,2],[(6,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part16 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,2,2],[(1,4),(3,2),(3,2)]) () part17 part18
def part12 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,2,2],[(0,2),(3,2),(3,2)]) () part13 part16
def part4 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,2],[(1,2),(3,2),(3,4)]) () part5 part12
def part22 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,2,3],[(1,2),(1,4),(2,2)]) ()
(.node (1,[1,2,3],[(1,2),(1,2),(1,4)]) ()
(.node (1,[1,2,3],[(1,2),(1,2),(1,2)]) ()
(.node (1,[1,2,3],[(0,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,2,3],[(1,2),(1,2),(6,2)]) ()
(.node (1,[1,2,3],[(1,2),(1,2),(5,2)]) ()
.empty
.empty)
.empty))
(.node (1,[1,2,3],[(1,2),(6,2),(3,2)]) ()
(.node (1,[1,2,3],[(1,2),(5,2),(3,2)]) ()
(.node (1,[1,2,3],[(1,2),(1,4),(3,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,2,3],[(1,4),(2,2),(3,2)]) ()
.empty
.empty)))
def part23 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,2,3],[(6,2),(3,2)]) ()
(.node (1,[1,2,3],[(5,2),(3,2),(3,4)]) ()
(.node (1,[1,2,3],[(5,2),(3,2),(3,2)]) ()
(.node (1,[1,2,3],[(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,2,3],[(5,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (1,[1,2,3],[(6,2),(3,2),(3,4)]) ()
(.node (1,[1,2,3],[(6,2),(3,2),(3,2)]) ()
(.node (1,[1,2,3],[(6,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (1,[1,2,3],[(6,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part21 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,2,3],[(1,4),(3,2),(3,2)]) () part22 part23
def part25 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,3],[(1,2),(1,4),(2,2)]) ()
(.node (1,[1,3],[(1,2),(1,2),(5,2)]) ()
(.node (1,[1,3],[(1,2),(1,2),(1,4)]) ()
(.node (1,[1,3],[(1,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,3],[(1,2),(1,2),(6,2)]) ()
.empty
.empty))
(.node (1,[1,3],[(1,2),(6,2),(3,2)]) ()
(.node (1,[1,3],[(1,2),(5,2),(3,2)]) ()
(.node (1,[1,3],[(1,2),(1,4),(3,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,3],[(1,4),(2,2),(3,2)]) ()
.empty
.empty)))
def part26 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2],[(0,2),(2,4)]) ()
(.node (1,[1,3],[(5,2),(3,2),(3,4)]) ()
(.node (1,[1,3],[(5,2),(3,2),(3,2)]) ()
(.node (1,[1,3],[(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,3],[(5,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (1,[2],[(1,2),(1,2),(5,2)]) ()
(.node (1,[2],[(1,2),(1,2),(1,4)]) ()
(.node (1,[2],[(1,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (1,[2],[(1,2),(1,2),(6,2)]) ()
.empty
.empty)))
def part24 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,3],[(1,4),(3,2),(3,2)]) () part25 part26
def part20 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,3],[(0,2),(3,4)]) () part21 part24
def part29 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2,4,4],[]) ()
(.node (1,[2],[(1,4),(3,4)]) ()
(.node (1,[2],[(1,2),(5,2),(3,2)]) ()
(.node (1,[2],[(1,2),(1,4),(3,2)]) ()
.empty
.empty)
.empty)
(.node (1,[2,2],[]) ()
(.node (1,[2],[(6,4)]) ()
.empty
.empty)
.empty))
(.node (1,[2,6,3],[(0,1)]) ()
(.node (1,[2,6,0],[]) ()
(.node (1,[2,4,4],[(0,1),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (2,[1],[]) ()
.empty
.empty)))
def part30 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3,4,4],[(1,2),(3,2),(2,4)]) ()
(.node (2,[3,4,4],[(1,2),(2,4)]) ()
(.node (2,[3,4,4],[(1,2)]) ()
(.node (2,[3,4,4],[(0,4)]) ()
.empty
.empty)
.empty)
(.node (2,[3,4,4],[(1,2),(3,2)]) ()
.empty
.empty))
(.node (2,[3,4,4],[(1,2),(3,2),(4,4)]) ()
(.node (2,[3,4,4],[(1,2),(3,2),(3,4)]) ()
(.node (2,[3,4,4],[(1,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (2,[3,4,4],[(1,2),(3,4),(4,2)]) ()
.empty
.empty)))
def part28 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3,4,4],[]) () part29 part30
def part32 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3,4,6],[(1,2)]) ()
(.node (2,[3,4,6],[]) ()
(.node (2,[3,4,4],[(2,4)]) ()
(.node (2,[3,4,4],[(1,4),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (2,[3,4,6],[(0,4)]) ()
.empty
.empty))
(.node (2,[3,4,6],[(1,2),(3,2),(2,4)]) ()
(.node (2,[3,4,6],[(1,2),(3,2)]) ()
(.node (2,[3,4,6],[(1,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (2,[3,4,6],[(1,2),(3,2),(3,2)]) ()
.empty
.empty)))
def part33 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3,4,6],[(2,4)]) ()
(.node (2,[3,4,6],[(1,2),(4,4)]) ()
(.node (2,[3,4,6],[(1,2),(3,4),(4,2)]) ()
(.node (2,[3,4,6],[(1,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (2,[3,4,6],[(1,4),(4,2),(2,4)]) ()
.empty
.empty))
(.node (2,[3,6,2],[(1,2),(3,2)]) ()
(.node (2,[3,6,2],[(1,2),(2,4)]) ()
(.node (2,[3,6,2],[(1,2)]) ()
.empty
.empty)
.empty)
(.node (2,[3,6,2],[(1,2),(3,2),(2,4)]) ()
.empty
.empty)))
def part31 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3,4,6],[(1,2),(3,2),(3,4)]) () part32 part33
def part27 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3,4,4],[(1,2),(4,4)]) () part28 part31
def part19 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2],[(1,2),(1,4),(2,2)]) () part20 part27
def part3 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,2,3],[(0,2),(2,2),(3,2)]) () part4 part19
def part38 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[5,2,2],[(0,2),(3,2)]) ()
(.node (2,[3,6,2],[(1,2),(3,4),(4,2)]) ()
(.node (2,[3,6,2],[(1,2),(3,2),(4,4)]) ()
(.node (2,[3,6,2],[(1,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (2,[5,0,4],[]) ()
(.node (2,[3,6,2],[(1,2),(4,4)]) ()
.empty
.empty)
.empty))
(.node (2,[5,2,2],[(0,2),(3,2),(3,4)]) ()
(.node (2,[5,2,2],[(0,2),(3,2),(3,2)]) ()
(.node (2,[5,2,2],[(0,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (2,[5,2,2],[(0,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part39 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[5,2,3],[(0,2),(3,2)]) ()
(.node (2,[5,2,2],[(1,2),(3,2),(3,4)]) ()
(.node (2,[5,2,2],[(1,2),(3,2),(3,2)]) ()
(.node (2,[5,2,2],[(1,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (2,[5,2,2],[(1,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (2,[5,2,3],[(0,2),(3,2),(3,4)]) ()
(.node (2,[5,2,3],[(0,2),(3,2),(3,2)]) ()
(.node (2,[5,2,3],[(0,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (2,[5,2,3],[(0,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part37 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[5,2,2],[(1,2),(3,2)]) () part38 part39
def part41 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[5,3],[(1,4)]) ()
(.node (2,[5,2,3],[(1,2),(3,2),(3,4)]) ()
(.node (2,[5,2,3],[(1,2),(3,2),(3,2)]) ()
(.node (2,[5,2,3],[(1,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (2,[5,2,3],[(1,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (4,[],[(0,1),(2,2),(1,2)]) ()
(.node (4,[],[(0,1),(1,2),(2,4)]) ()
(.node (2,[6],[(0,4)]) ()
.empty
.empty)
.empty)
(.node (4,[],[(0,1),(2,2),(1,4)]) ()
.empty
.empty)))
def part42 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[],[(0,3),(1,2),(5,2)]) ()
(.node (4,[],[(0,3),(1,2),(1,2)]) ()
(.node (4,[],[(0,1),(7,4)]) ()
(.node (4,[],[(0,1),(2,4),(3,4)]) ()
.empty
.empty)
.empty)
(.node (4,[],[(0,3),(1,2),(1,4)]) ()
.empty
.empty))
(.node (4,[],[(0,5),(2,4)]) ()
(.node (4,[],[(0,3),(6,4)]) ()
(.node (4,[],[(0,3),(1,4),(3,4)]) ()
.empty
.empty)
.empty)
(.node (4,[0,2],[(0,1)]) ()
.empty
.empty)))
def part40 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[],[(0,1),(2,2),(5,2)]) () part41 part42
def part36 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[5,2,3],[(1,2),(3,2)]) () part37 part40
def part45 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[2,2,3],[(0,1),(3,2),(3,2)]) ()
(.node (4,[2],[(0,3)]) ()
(.node (4,[2],[]) ()
(.node (4,[0,6,0],[(0,1)]) ()
.empty
.empty)
.empty)
(.node (4,[2,2,2],[(0,1),(4,2),(3,2)]) ()
(.node (4,[2,2,2],[(0,1),(3,2),(3,2)]) ()
.empty
.empty)
.empty))
(.node (4,[3],[(0,1),(4,4)]) ()
(.node (4,[2,3],[(0,1),(3,2),(3,2)]) ()
(.node (4,[2,2,3],[(0,1),(4,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (4,[3,2],[(0,1)]) ()
.empty
.empty)))
def part46 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[4,4,4],[(0,2),(2,4)]) ()
(.node (4,[4,4,4],[(0,1),(5,2),(2,4)]) ()
(.node (4,[4,4,4],[]) ()
(.node (4,[3,6,0],[(0,1)]) ()
.empty
.empty)
.empty)
(.node (4,[4,4,4],[(0,2)]) ()
.empty
.empty))
(.node (4,[4,4,4],[(0,2),(3,2),(3,2)]) ()
(.node (4,[4,4,4],[(0,2),(3,2),(2,4)]) ()
(.node (4,[4,4,4],[(0,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (4,[4,4,4],[(0,2),(3,2),(3,4)]) ()
.empty
.empty)))
def part44 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[3,4,4],[(0,1)]) () part45 part46
def part48 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[4,4,4],[(1,4)]) ()
(.node (4,[4,4,4],[(0,3)]) ()
(.node (4,[4,4,4],[(0,2),(4,4)]) ()
(.node (4,[4,4,4],[(0,2),(3,4),(4,2)]) ()
.empty
.empty)
.empty)
(.node (4,[4,4,4],[(0,4),(4,2),(2,4)]) ()
.empty
.empty))
(.node (4,[4,4,6],[(0,2)]) ()
(.node (4,[4,4,6],[(0,1),(5,2),(2,4)]) ()
(.node (4,[4,4,6],[]) ()
.empty
.empty)
.empty)
(.node (4,[4,4,6],[(0,2),(2,4)]) ()
.empty
.empty)))
def part49 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[4,4,6],[(0,2),(3,4),(4,2)]) ()
(.node (4,[4,4,6],[(0,2),(3,2),(3,4)]) ()
(.node (4,[4,4,6],[(0,2),(3,2),(3,2)]) ()
(.node (4,[4,4,6],[(0,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (4,[4,4,6],[(0,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (4,[4,4,6],[(0,4),(4,2),(2,4)]) ()
(.node (4,[4,4,6],[(0,3)]) ()
(.node (4,[4,4,6],[(0,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (4,[4,4,6],[(1,4)]) ()
.empty
.empty)))
def part47 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[4,4,6],[(0,2),(3,2)]) () part48 part49
def part43 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[4,4,4],[(0,2),(3,2),(4,4)]) () part44 part47
def part35 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,4,4],[(0,1)]) () part36 part43
def part53 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[4,6,2],[(0,2),(3,2),(4,4)]) ()
(.node (4,[4,6,2],[(0,2),(3,2),(2,4)]) ()
(.node (4,[4,6,2],[(0,2),(3,2)]) ()
(.node (4,[4,6,2],[(0,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (4,[4,6,2],[(0,2),(3,2),(3,4)]) ()
(.node (4,[4,6,2],[(0,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty))
(.node (4,[6,0,4],[]) ()
(.node (4,[4,6,2],[(0,2),(4,4)]) ()
(.node (4,[4,6,2],[(0,2),(3,4),(4,2)]) ()
.empty
.empty)
.empty)
(.node (4,[6,0,4],[(0,3)]) ()
.empty
.empty)))
def part54 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[6,2,3],[(0,2),(3,2)]) ()
(.node (4,[6,2,2],[(0,2),(3,2),(3,4)]) ()
(.node (4,[6,2,2],[(0,2),(3,2),(3,2)]) ()
(.node (4,[6,2,2],[(0,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (4,[6,2,2],[(0,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (4,[6,2,3],[(0,2),(3,2),(3,4)]) ()
(.node (4,[6,2,3],[(0,2),(3,2),(3,2)]) ()
(.node (4,[6,2,3],[(0,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (4,[6,2,3],[(0,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part52 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[6,2,2],[(0,2),(3,2)]) () part53 part54
def part56 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0],[(0,1),(6,4)]) ()
(.node (5,[0],[(0,1),(1,2),(5,2)]) ()
(.node (5,[0],[(0,1),(1,2),(1,4)]) ()
(.node (5,[0],[(0,1),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (5,[0],[(0,1),(1,4),(3,4)]) ()
.empty
.empty))
(.node (5,[0,0,4],[(0,1)]) ()
(.node (5,[0,0,2],[(0,1)]) ()
(.node (5,[0],[(0,3),(2,4)]) ()
.empty
.empty)
.empty)
(.node (5,[0,0,6],[(0,1)]) ()
.empty
.empty)))
def part57 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,3,4],[(0,1)]) ()
(.node (5,[0,3],[(0,1),(3,4)]) ()
(.node (5,[0,2,3],[(0,1),(2,2),(3,2)]) ()
(.node (5,[0,2,2],[(0,1),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (5,[0,3,2],[(0,1)]) ()
.empty
.empty))
(.node (5,[1],[(0,1),(2,4)]) ()
(.node (5,[0,4,4],[(0,1),(4,2),(2,4)]) ()
(.node (5,[0,3,6],[(0,1)]) ()
.empty
.empty)
.empty)
(.node (5,[1,2,2],[(0,1),(1,2),(1,2)]) ()
.empty
.empty)))
def part55 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,2,2],[(0,1),(2,2),(3,2)]) () part56 part57
def part51 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[6,3],[(0,4)]) () part52 part55
def part60 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,2,2],[(0,1),(6,2),(3,2)]) ()
(.node (5,[1,2,2],[(0,1),(1,4),(2,2)]) ()
(.node (5,[1,2,2],[(0,1),(1,2),(6,2)]) ()
(.node (5,[1,2,2],[(0,1),(1,2),(5,2)]) ()
.empty
.empty)
.empty)
(.node (5,[1,2,2],[(0,1),(5,2),(3,2)]) ()
(.node (5,[1,2,2],[(0,1),(1,4),(3,2)]) ()
.empty
.empty)
.empty))
(.node (5,[1,2,3],[(0,1),(1,2),(1,2)]) ()
(.node (5,[1,2,2],[(0,3),(3,2),(3,2)]) ()
(.node (5,[1,2,2],[(0,3),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (5,[1,2,3],[(0,1),(1,2),(1,4)]) ()
.empty
.empty)))
def part61 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,2,3],[(0,1),(6,2),(3,2)]) ()
(.node (5,[1,2,3],[(0,1),(1,4),(3,2)]) ()
(.node (5,[1,2,3],[(0,1),(1,4),(2,2)]) ()
(.node (5,[1,2,3],[(0,1),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (5,[1,2,3],[(0,1),(5,2),(3,2)]) ()
.empty
.empty))
(.node (5,[1,3],[(0,1),(1,2),(1,2)]) ()
(.node (5,[1,2,3],[(0,3),(3,2),(3,2)]) ()
(.node (5,[1,2,3],[(0,3),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (5,[1,3],[(0,1),(1,2),(1,4)]) ()
.empty
.empty)))
def part59 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,2,3],[(0,1),(1,2),(5,2)]) () part60 part61
def part63 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,3],[(0,1),(6,2),(3,2)]) ()
(.node (5,[1,3],[(0,1),(1,4),(3,2)]) ()
(.node (5,[1,3],[(0,1),(1,4),(2,2)]) ()
(.node (5,[1,3],[(0,1),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (5,[1,3],[(0,1),(5,2),(3,2)]) ()
.empty
.empty))
(.node (5,[2],[(0,1),(1,2),(1,4)]) ()
(.node (5,[2],[(0,1),(1,2),(1,2)]) ()
(.node (5,[1,3],[(0,3),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (5,[2],[(0,1),(1,2),(5,2)]) ()
.empty
.empty)))
def part64 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[2,4,4],[(0,3)]) ()
(.node (5,[2],[(0,3),(3,4)]) ()
(.node (5,[2],[(0,1),(5,2),(3,2)]) ()
(.node (5,[2],[(0,1),(1,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (5,[2,2],[(0,3)]) ()
.empty
.empty))
(.node (5,[3,4,4],[(0,1),(3,2),(2,4)]) ()
(.node (5,[3,4,4],[(0,1),(2,4)]) ()
(.node (5,[2,6,0],[(0,3)]) ()
.empty
.empty)
.empty)
(.node (5,[3,4,4],[(0,1),(3,2),(3,2)]) ()
.empty
.empty)))
def part62 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[2],[(0,1),(1,2),(6,2)]) () part63 part64
def part58 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,3],[(0,1),(1,2),(5,2)]) () part59 part62
def part50 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,2,2],[(0,1),(1,2),(1,4)]) () part51 part58
def part34 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[4,6,2],[(0,2)]) () part35 part50
def part2 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3,6,2],[(1,2),(3,2),(3,2)]) () part3 part34
def part70 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[3,4,6],[(0,1),(3,2),(2,4)]) ()
(.node (5,[3,4,4],[(0,1),(4,4)]) ()
(.node (5,[3,4,4],[(0,1),(3,4),(4,2)]) ()
(.node (5,[3,4,4],[(0,1),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (5,[3,4,6],[(0,1),(2,4)]) ()
(.node (5,[3,4,4],[(0,3),(4,2),(2,4)]) ()
.empty
.empty)
.empty))
(.node (5,[3,4,6],[(0,1),(3,2),(4,4)]) ()
(.node (5,[3,4,6],[(0,1),(3,2),(3,4)]) ()
(.node (5,[3,4,6],[(0,1),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (5,[3,4,6],[(0,1),(3,4),(4,2)]) ()
.empty
.empty)))
def part71 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[3,6,2],[(0,1),(3,2),(4,4)]) ()
(.node (5,[3,6,2],[(0,1),(3,2),(3,2)]) ()
(.node (5,[3,6,2],[(0,1),(3,2),(2,4)]) ()
(.node (5,[3,4,6],[(0,3),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (5,[3,6,2],[(0,1),(3,2),(3,4)]) ()
.empty
.empty))
(.node (5,[3,6,3],[(0,1)]) ()
(.node (5,[3,6,2],[(0,1),(4,4)]) ()
(.node (5,[3,6,2],[(0,1),(3,4),(4,2)]) ()
.empty
.empty)
.empty)
(.node (5,[4,4,4],[(0,3)]) ()
.empty
.empty)))
def part69 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[3,4,6],[(0,1),(4,4)]) () part70 part71
def part73 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[5,2,3],[(0,1),(3,2),(3,2)]) ()
(.node (5,[5,2,2],[(0,1),(3,2),(3,4)]) ()
(.node (5,[5,2,2],[(0,1),(3,2),(3,2)]) ()
(.node (5,[5,0,4],[(0,1),(2,4)]) ()
.empty
.empty)
.empty)
(.node (5,[5,2,2],[(0,1),(3,2),(4,4)]) ()
.empty
.empty))
(.node (5,[5,3],[(0,1),(3,2)]) ()
(.node (5,[5,2,3],[(0,1),(3,2),(4,4)]) ()
(.node (5,[5,2,3],[(0,1),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (5,[6,2,2],[(0,1),(3,2)]) ()
.empty
.empty)))
def part74 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[6,2,3],[(0,1),(3,2),(2,4)]) ()
(.node (5,[6,2,2],[(0,1),(3,2),(4,4)]) ()
(.node (5,[6,2,2],[(0,1),(3,2),(3,4)]) ()
(.node (5,[6,2,2],[(0,1),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (5,[6,2,3],[(0,1),(3,2)]) ()
.empty
.empty))
(.node (5,[6,2,3],[(0,1),(3,2),(4,4)]) ()
(.node (5,[6,2,3],[(0,1),(3,2),(3,4)]) ()
(.node (5,[6,2,3],[(0,1),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (5,[7],[(0,3)]) ()
.empty
.empty)))
def part72 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[6,2,2],[(0,1),(3,2),(2,4)]) () part73 part74
def part68 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[4,4,6],[(0,3)]) () part69 part72
def part77 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[],[(2,2),(2,4)]) ()
(.node (6,[],[(1,2),(1,4),(3,4)]) ()
(.node (6,[],[(1,2),(1,2),(5,2)]) ()
(.node (6,[],[(1,2),(1,2),(1,4)]) ()
.empty
.empty)
.empty)
(.node (6,[],[(1,4),(2,4)]) ()
(.node (6,[],[(1,2),(6,4)]) ()
.empty
.empty)
.empty))
(.node (6,[],[(3,2),(1,2),(5,2)]) ()
(.node (6,[],[(3,2),(1,2),(1,4)]) ()
(.node (6,[],[(3,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (6,[],[(3,2),(1,2),(6,2)]) ()
.empty
.empty)))
def part78 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,4,4],[]) ()
(.node (6,[],[(8,4)]) ()
(.node (6,[],[(3,4),(3,4)]) ()
(.node (6,[],[(3,2),(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (6,[0,2],[]) ()
.empty
.empty))
(.node (6,[2],[(1,2)]) ()
(.node (6,[0,6,0],[]) ()
(.node (6,[0,4,4],[(0,4)]) ()
.empty
.empty)
.empty)
(.node (6,[2,2,2],[(0,2),(1,2),(1,2)]) ()
.empty
.empty)))
def part76 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[],[(3,2),(1,4),(2,2)]) () part77 part78
def part80 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[2,2,2],[(0,2),(5,2),(3,2)]) ()
(.node (6,[2,2,2],[(0,2),(1,4),(2,2)]) ()
(.node (6,[2,2,2],[(0,2),(1,2),(6,2)]) ()
(.node (6,[2,2,2],[(0,2),(1,2),(5,2)]) ()
.empty
.empty)
.empty)
(.node (6,[2,2,2],[(0,2),(1,4),(3,2)]) ()
.empty
.empty))
(.node (6,[2,2,2],[(0,4),(3,2),(3,2)]) ()
(.node (6,[2,2,2],[(0,4),(2,2),(3,2)]) ()
(.node (6,[2,2,2],[(0,2),(6,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (6,[2,2,2],[(4,2),(3,2)]) ()
.empty
.empty)))
def part81 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[2,2,2],[(5,2),(3,2),(3,2)]) ()
(.node (6,[2,2,2],[(5,2),(3,2)]) ()
(.node (6,[2,2,2],[(4,2),(3,2),(4,4)]) ()
(.node (6,[2,2,2],[(4,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (6,[2,2,2],[(5,2),(3,2),(2,4)]) ()
.empty
.empty))
(.node (6,[2,2,3],[(0,2),(1,2),(1,2)]) ()
(.node (6,[2,2,2],[(5,2),(3,2),(4,4)]) ()
(.node (6,[2,2,2],[(5,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (6,[2,2,3],[(0,2),(1,2),(1,4)]) ()
.empty
.empty)))
def part79 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[2,2,2],[(4,2),(3,2),(3,2)]) () part80 part81
def part75 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[2,2,2],[(0,2),(1,2),(1,4)]) () part76 part79
def part67 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[],[(1,2),(1,2),(1,2)]) () part68 part75
def part85 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[2,2,3],[(0,4),(2,2),(3,2)]) ()
(.node (6,[2,2,3],[(0,2),(1,4),(3,2)]) ()
(.node (6,[2,2,3],[(0,2),(1,4),(2,2)]) ()
(.node (6,[2,2,3],[(0,2),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (6,[2,2,3],[(0,2),(6,2),(3,2)]) ()
(.node (6,[2,2,3],[(0,2),(5,2),(3,2)]) ()
.empty
.empty)
.empty))
(.node (6,[2,2,3],[(4,2),(3,2),(3,2)]) ()
(.node (6,[2,2,3],[(4,2),(3,2)]) ()
(.node (6,[2,2,3],[(0,4),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (6,[2,2,3],[(4,2),(3,2),(3,4)]) ()
.empty
.empty)))
def part86 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[2,2,3],[(5,2),(3,2),(4,4)]) ()
(.node (6,[2,2,3],[(5,2),(3,2),(3,2)]) ()
(.node (6,[2,2,3],[(5,2),(3,2),(2,4)]) ()
(.node (6,[2,2,3],[(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (6,[2,2,3],[(5,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (6,[2,3],[(0,2),(1,2),(5,2)]) ()
(.node (6,[2,3],[(0,2),(1,2),(1,4)]) ()
(.node (6,[2,3],[(0,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (6,[2,3],[(0,2),(1,2),(6,2)]) ()
.empty
.empty)))
def part84 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[2,2,3],[(4,2),(3,2),(4,4)]) () part85 part86
def part88 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[2,3],[(0,4),(3,2),(3,2)]) ()
(.node (6,[2,3],[(0,2),(6,2),(3,2)]) ()
(.node (6,[2,3],[(0,2),(5,2),(3,2)]) ()
(.node (6,[2,3],[(0,2),(1,4),(3,2)]) ()
.empty
.empty)
.empty)
(.node (6,[2,3],[(0,4),(2,2),(3,2)]) ()
.empty
.empty))
(.node (6,[2,3],[(4,2),(3,2),(3,4)]) ()
(.node (6,[2,3],[(4,2),(3,2),(3,2)]) ()
(.node (6,[2,3],[(4,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (6,[2,3],[(4,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part89 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[3],[(0,2),(1,4),(3,2)]) ()
(.node (6,[3],[(0,2),(1,2),(6,2)]) ()
(.node (6,[3],[(0,2),(1,2),(5,2)]) ()
(.node (6,[3],[(0,2),(1,2),(1,4)]) ()
.empty
.empty)
.empty)
(.node (6,[3],[(0,2),(1,4),(2,2)]) ()
.empty
.empty))
(.node (6,[3],[(5,4)]) ()
(.node (6,[3],[(0,4),(3,4)]) ()
(.node (6,[3],[(0,2),(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (6,[3,2],[]) ()
.empty
.empty)))
def part87 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[3],[(0,2),(1,2),(1,2)]) () part88 part89
def part83 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[2,3],[(0,2),(1,4),(2,2)]) () part84 part87
def part92 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[6,0,4],[(1,2)]) ()
(.node (6,[4,4,4],[(6,2),(2,4)]) ()
(.node (6,[4,4,4],[(1,2)]) ()
(.node (6,[3,6,0],[]) ()
.empty
.empty)
.empty)
(.node (6,[4,4,6],[(6,2),(2,4)]) ()
(.node (6,[4,4,6],[(1,2)]) ()
.empty
.empty)
.empty))
(.node (7,[],[(0,2),(1,2),(5,2)]) ()
(.node (7,[],[(0,2),(1,2),(1,4)]) ()
(.node (7,[],[(0,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (7,[],[(0,2),(1,4),(3,4)]) ()
.empty
.empty)))
def part93 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[],[(2,2),(1,2),(5,2)]) ()
(.node (7,[],[(2,2),(1,2),(1,2)]) ()
(.node (7,[],[(1,2),(2,4)]) ()
(.node (7,[],[(0,4),(2,4)]) ()
.empty
.empty)
.empty)
(.node (7,[],[(2,2),(1,2),(1,4)]) ()
.empty
.empty))
(.node (7,[],[(2,2),(5,2),(3,2)]) ()
(.node (7,[],[(2,2),(1,4),(2,2)]) ()
(.node (7,[],[(2,2),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (7,[],[(2,4),(3,4)]) ()
.empty
.empty)))
def part91 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[],[(0,2),(6,4)]) () part92 part93
def part95 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,2,2],[(3,2),(3,2)]) ()
(.node (7,[0,0,6],[]) ()
(.node (7,[0,0,4],[]) ()
(.node (7,[0,0,2],[]) ()
.empty
.empty)
.empty)
(.node (7,[0,2],[(0,2)]) ()
.empty
.empty))
(.node (7,[0,2,2],[(3,2),(3,2),(3,4)]) ()
(.node (7,[0,2,2],[(3,2),(3,2),(3,2)]) ()
(.node (7,[0,2,2],[(3,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (7,[0,2,2],[(3,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part96 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,2,3],[(3,2),(3,2)]) ()
(.node (7,[0,2,2],[(4,2),(3,2),(3,4)]) ()
(.node (7,[0,2,2],[(4,2),(3,2),(3,2)]) ()
(.node (7,[0,2,2],[(4,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (7,[0,2,2],[(4,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (7,[0,2,3],[(3,2),(3,2),(3,4)]) ()
(.node (7,[0,2,3],[(3,2),(3,2),(3,2)]) ()
(.node (7,[0,2,3],[(3,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (7,[0,2,3],[(3,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part94 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,2,2],[(4,2),(3,2)]) () part95 part96
def part90 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[],[(7,4)]) () part91 part94
def part82 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[3,4,4],[]) () part83 part90
def part66 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[2,2,3],[(0,2),(1,2),(5,2)]) () part67 part82
def part101 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,4,4],[(0,1),(3,2)]) ()
(.node (7,[0,3,6],[]) ()
(.node (7,[0,3,4],[]) ()
(.node (7,[0,3,2],[]) ()
.empty
.empty)
.empty)
(.node (7,[0,4,4],[(0,1),(2,4)]) ()
(.node (7,[0,4,4],[(0,1)]) ()
.empty
.empty)
.empty))
(.node (7,[0,4,4],[(0,1),(3,2),(3,4)]) ()
(.node (7,[0,4,4],[(0,1),(3,2),(3,2)]) ()
(.node (7,[0,4,4],[(0,1),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (7,[0,4,4],[(0,1),(3,2),(4,4)]) ()
.empty
.empty)))
def part102 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,4,6],[(0,1)]) ()
(.node (7,[0,4,4],[(0,3),(4,2),(2,4)]) ()
(.node (7,[0,4,4],[(0,2)]) ()
(.node (7,[0,4,4],[(0,1),(4,4)]) ()
.empty
.empty)
.empty)
(.node (7,[0,4,4],[(5,2),(2,4)]) ()
.empty
.empty))
(.node (7,[0,4,6],[(0,1),(3,2),(2,4)]) ()
(.node (7,[0,4,6],[(0,1),(3,2)]) ()
(.node (7,[0,4,6],[(0,1),(2,4)]) ()
.empty
.empty)
.empty)
(.node (7,[0,4,6],[(0,1),(3,2),(3,2)]) ()
.empty
.empty)))
def part100 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,4,4],[(0,1),(3,4),(4,2)]) () part101 part102
def part104 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,6,2],[(0,1),(3,2)]) ()
(.node (7,[0,4,6],[(0,1),(4,4)]) ()
(.node (7,[0,4,6],[(0,1),(3,4),(4,2)]) ()
(.node (7,[0,4,6],[(0,1),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (7,[0,6,0],[(0,2)]) ()
.empty
.empty))
(.node (7,[0,6,2],[(0,1),(3,2),(3,4)]) ()
(.node (7,[0,6,2],[(0,1),(3,2),(3,2)]) ()
(.node (7,[0,6,2],[(0,1),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (7,[0,6,2],[(0,1),(3,2),(4,4)]) ()
.empty
.empty)))
def part105 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,2,2],[(2,2),(1,2),(1,4)]) ()
(.node (7,[1,2,2],[(1,2),(3,2),(3,2)]) ()
(.node (7,[1,2,2],[(1,2),(2,2),(3,2)]) ()
(.node (7,[1],[(3,4)]) ()
.empty
.empty)
.empty)
(.node (7,[1,2,2],[(2,2),(1,2),(1,2)]) ()
.empty
.empty))
(.node (7,[1,2,2],[(2,2),(1,4),(2,2)]) ()
(.node (7,[1,2,2],[(2,2),(1,2),(6,2)]) ()
(.node (7,[1,2,2],[(2,2),(1,2),(5,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,2,2],[(2,2),(1,4),(3,2)]) ()
.empty
.empty)))
def part103 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,6,3],[(0,3)]) () part104 part105
def part99 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,4,6],[(0,1),(3,2),(3,4)]) () part100 part103
def part108 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,2,2],[(6,2),(3,2),(4,4)]) ()
(.node (7,[1,2,2],[(2,4),(3,2),(3,2)]) ()
(.node (7,[1,2,2],[(2,4),(2,2),(3,2)]) ()
(.node (7,[1,2,2],[(2,2),(6,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,2,2],[(6,2),(3,2),(3,4)]) ()
(.node (7,[1,2,2],[(6,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty))
(.node (7,[1,2,2],[(7,2),(3,2),(3,2)]) ()
(.node (7,[1,2,2],[(7,2),(3,2),(2,4)]) ()
(.node (7,[1,2,2],[(7,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,2,2],[(7,2),(3,2),(3,4)]) ()
.empty
.empty)))
def part109 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,2,3],[(2,2),(1,2),(5,2)]) ()
(.node (7,[1,2,3],[(2,2),(1,2),(1,2)]) ()
(.node (7,[1,2,3],[(1,2),(3,2),(3,2)]) ()
(.node (7,[1,2,3],[(1,2),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,2,3],[(2,2),(1,2),(1,4)]) ()
.empty
.empty))
(.node (7,[1,2,3],[(2,2),(1,4),(3,2)]) ()
(.node (7,[1,2,3],[(2,2),(1,4),(2,2)]) ()
(.node (7,[1,2,3],[(2,2),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,2,3],[(2,2),(5,2),(3,2)]) ()
.empty
.empty)))
def part107 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,2,2],[(7,2),(3,2),(4,4)]) () part108 part109
def part111 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,2,3],[(6,2),(3,2),(4,4)]) ()
(.node (7,[1,2,3],[(6,2),(3,2),(3,2)]) ()
(.node (7,[1,2,3],[(2,4),(3,2),(3,2)]) ()
(.node (7,[1,2,3],[(2,4),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,2,3],[(6,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (7,[1,2,3],[(7,2),(3,2),(3,2)]) ()
(.node (7,[1,2,3],[(7,2),(3,2),(2,4)]) ()
(.node (7,[1,2,3],[(7,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,2,3],[(7,2),(3,2),(3,4)]) ()
.empty
.empty)))
def part112 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,3],[(2,2),(1,2),(6,2)]) ()
(.node (7,[1,3],[(2,2),(1,2),(1,4)]) ()
(.node (7,[1,3],[(2,2),(1,2),(1,2)]) ()
(.node (7,[1,3],[(1,2),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,3],[(2,2),(1,2),(5,2)]) ()
.empty
.empty))
(.node (7,[1,3],[(2,2),(5,2),(3,2)]) ()
(.node (7,[1,3],[(2,2),(1,4),(3,2)]) ()
(.node (7,[1,3],[(2,2),(1,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,3],[(2,2),(6,2),(3,2)]) ()
.empty
.empty)))
def part110 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,2,3],[(7,2),(3,2),(4,4)]) () part111 part112
def part106 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,2,3],[(2,2),(6,2),(3,2)]) () part107 part110
def part98 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,2,2],[(2,2),(5,2),(3,2)]) () part99 part106
def part116 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,3],[(7,2),(3,2),(2,4)]) ()
(.node (7,[1,3],[(6,2),(3,2),(3,4)]) ()
(.node (7,[1,3],[(6,2),(3,2),(3,2)]) ()
(.node (7,[1,3],[(2,4),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,3],[(7,2),(3,2)]) ()
(.node (7,[1,3],[(6,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty))
(.node (7,[1,3],[(7,2),(3,2),(4,4)]) ()
(.node (7,[1,3],[(7,2),(3,2),(3,4)]) ()
(.node (7,[1,3],[(7,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (7,[2],[(1,2),(3,4)]) ()
.empty
.empty)))
def part117 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[2],[(2,2),(1,4),(3,2)]) ()
(.node (7,[2],[(2,2),(1,2),(6,2)]) ()
(.node (7,[2],[(2,2),(1,2),(5,2)]) ()
(.node (7,[2],[(2,2),(1,2),(1,4)]) ()
.empty
.empty)
.empty)
(.node (7,[2],[(2,2),(1,4),(2,2)]) ()
.empty
.empty))
(.node (7,[2],[(2,4),(2,2),(3,2)]) ()
(.node (7,[2],[(2,2),(6,2),(3,2)]) ()
(.node (7,[2],[(2,2),(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (7,[2],[(6,2),(3,2)]) ()
.empty
.empty)))
def part115 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[2],[(2,2),(1,2),(1,2)]) () part116 part117
def part119 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[2,2,3],[(0,1),(3,2),(3,2)]) ()
(.node (7,[2,2,2],[(0,1),(3,2),(3,2)]) ()
(.node (7,[2,2,2],[(0,1),(2,2),(3,2)]) ()
(.node (7,[2,2],[(1,2)]) ()
.empty
.empty)
.empty)
(.node (7,[2,2,3],[(0,1),(2,2),(3,2)]) ()
.empty
.empty))
(.node (7,[2,6,0],[(1,2)]) ()
(.node (7,[2,4,4],[(1,2)]) ()
(.node (7,[2,3],[(0,1),(3,4)]) ()
.empty
.empty)
.empty)
(.node (7,[3],[(0,1),(2,4)]) ()
.empty
.empty)))
def part120 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[3,4,4],[(4,2),(3,2),(3,4)]) ()
(.node (7,[3,4,4],[(4,2),(3,2),(2,4)]) ()
(.node (7,[3,4,4],[(4,2),(2,4)]) ()
(.node (7,[3,4,4],[(3,4)]) ()
.empty
.empty)
.empty)
(.node (7,[3,4,4],[(4,2),(3,2),(3,2)]) ()
.empty
.empty))
(.node (7,[3,4,4],[(4,2),(4,4)]) ()
(.node (7,[3,4,4],[(4,2),(3,4),(4,2)]) ()
(.node (7,[3,4,4],[(4,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (7,[3,4,4],[(4,4),(4,2),(2,4)]) ()
.empty
.empty)))
def part118 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[3,4,4],[(1,2),(4,2),(2,4)]) () part119 part120
def part114 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[2,0,4],[(0,1)]) () part115 part118
def part123 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[3,4,6],[(4,2),(3,2),(3,4)]) ()
(.node (7,[3,4,6],[(4,2),(2,4)]) ()
(.node (7,[3,4,6],[(3,4)]) ()
(.node (7,[3,4,6],[(1,2),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (7,[3,4,6],[(4,2),(3,2),(3,2)]) ()
(.node (7,[3,4,6],[(4,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty))
(.node (7,[3,4,6],[(4,2),(4,4)]) ()
(.node (7,[3,4,6],[(4,2),(3,4),(4,2)]) ()
(.node (7,[3,4,6],[(4,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (7,[3,4,6],[(4,4),(4,2),(2,4)]) ()
.empty
.empty)))
def part124 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[3,6,2],[(4,2),(3,2),(4,4)]) ()
(.node (7,[3,6,2],[(4,2),(3,2),(3,2)]) ()
(.node (7,[3,6,2],[(4,2),(3,2),(2,4)]) ()
(.node (7,[3,6,2],[(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (7,[3,6,2],[(4,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (7,[3,6,2],[(4,4),(4,2),(2,4)]) ()
(.node (7,[3,6,2],[(4,2),(4,4)]) ()
(.node (7,[3,6,2],[(4,2),(3,4),(4,2)]) ()
.empty
.empty)
.empty)
(.node (7,[3,6,2],[(5,4)]) ()
.empty
.empty)))
def part122 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[3,4,6],[(5,4)]) () part123 part124
def part126 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[5,2,2],[(4,2),(3,2),(4,4)]) ()
(.node (7,[5,2,2],[(4,2),(3,2),(3,2)]) ()
(.node (7,[5,2,2],[(4,2),(3,2),(2,4)]) ()
(.node (7,[5,0,4],[(3,4)]) ()
.empty
.empty)
.empty)
(.node (7,[5,2,2],[(4,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (7,[5,2,3],[(4,2),(3,2),(2,4)]) ()
(.node (7,[5,2,2],[(4,2),(4,4)]) ()
(.node (7,[5,2,2],[(4,2),(3,4),(4,2)]) ()
.empty
.empty)
.empty)
(.node (7,[5,2,3],[(4,2),(3,2),(3,2)]) ()
.empty
.empty)))
def part127 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[],[(0,2),(1,2),(1,2)]) ()
(.node (7,[5,2,3],[(4,2),(4,4)]) ()
(.node (7,[5,2,3],[(4,2),(3,4),(4,2)]) ()
(.node (7,[5,2,3],[(4,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (7,[5,3],[(4,2)]) ()
.empty
.empty))
(.node (8,[],[(0,2),(1,4),(3,4)]) ()
(.node (8,[],[(0,2),(1,2),(5,2)]) ()
(.node (8,[],[(0,2),(1,2),(1,4)]) ()
.empty
.empty)
.empty)
(.node (8,[],[(0,2),(6,4)]) ()
.empty
.empty)))
def part125 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[5,2,3],[(4,2),(3,2),(3,4)]) () part126 part127
def part121 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[3,6,3],[]) () part122 part125
def part113 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[3,4,4],[(5,4)]) () part114 part121
def part97 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,3],[(2,4),(2,2),(3,2)]) () part98 part113
def part65 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,3],[(4,4)]) () part66 part97
def part1 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[3,4,4],[(0,1),(3,2),(3,4)]) () part2 part65
def part134 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[],[(2,2),(1,4),(2,2)]) ()
(.node (8,[],[(2,2),(1,2),(1,4)]) ()
(.node (8,[],[(2,2),(1,2),(1,2)]) ()
(.node (8,[],[(1,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (8,[],[(2,2),(1,2),(6,2)]) ()
(.node (8,[],[(2,2),(1,2),(5,2)]) ()
.empty
.empty)
.empty))
(.node (8,[],[(7,4)]) ()
(.node (8,[],[(2,4),(3,4)]) ()
(.node (8,[],[(2,2),(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[0,0,2],[]) ()
.empty
.empty)))
def part135 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,2,2],[(3,2),(3,2),(3,4)]) ()
(.node (8,[0,2,2],[(3,2),(3,2)]) ()
(.node (8,[0,2],[(0,2)]) ()
(.node (8,[0,0,6],[]) ()
.empty
.empty)
.empty)
(.node (8,[0,2,2],[(3,2),(3,2),(3,2)]) ()
.empty
.empty))
(.node (8,[0,2,2],[(4,2),(3,2),(2,4)]) ()
(.node (8,[0,2,2],[(4,2),(3,2)]) ()
(.node (8,[0,2,2],[(3,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (8,[0,2,2],[(4,2),(3,2),(3,2)]) ()
.empty
.empty)))
def part133 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,0,4],[]) () part134 part135
def part137 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,2,3],[(3,2),(3,2),(4,4)]) ()
(.node (8,[0,2,3],[(3,2),(3,2),(3,2)]) ()
(.node (8,[0,2,3],[(3,2),(3,2)]) ()
(.node (8,[0,2,2],[(4,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (8,[0,2,3],[(3,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (8,[0,3,4],[]) ()
(.node (8,[0,3,2],[]) ()
(.node (8,[0,3],[(4,4)]) ()
.empty
.empty)
.empty)
(.node (8,[0,3,6],[]) ()
.empty
.empty)))
def part138 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[1],[(1,2),(1,2),(1,4)]) ()
(.node (8,[1],[(0,2),(2,4)]) ()
(.node (8,[0,6,0],[(0,2)]) ()
(.node (8,[0,4,4],[(5,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (8,[1],[(1,2),(1,2),(1,2)]) ()
.empty
.empty))
(.node (8,[1],[(1,2),(1,4),(2,2)]) ()
(.node (8,[1],[(1,2),(1,2),(6,2)]) ()
(.node (8,[1],[(1,2),(1,2),(5,2)]) ()
.empty
.empty)
.empty)
(.node (8,[1],[(1,2),(5,2),(3,2)]) ()
.empty
.empty)))
def part136 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,4,4],[(0,2)]) () part137 part138
def part132 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,2,2],[(4,2),(3,2),(3,4)]) () part133 part136
def part141 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[1,2,2],[(2,2),(3,2),(2,4)]) ()
(.node (8,[1,0,4],[]) ()
(.node (8,[1,0,2],[]) ()
(.node (8,[1],[(6,4)]) ()
.empty
.empty)
.empty)
(.node (8,[1,2,2],[(2,2),(3,2)]) ()
(.node (8,[1,0,6],[]) ()
.empty
.empty)
.empty))
(.node (8,[1,2,2],[(2,2),(3,2),(4,4)]) ()
(.node (8,[1,2,2],[(2,2),(3,2),(3,4)]) ()
(.node (8,[1,2,2],[(2,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[1,2,2],[(3,2),(3,2)]) ()
.empty
.empty)))
def part142 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[1,2,3],[(2,2),(3,2),(2,4)]) ()
(.node (8,[1,2,2],[(3,2),(3,2),(4,4)]) ()
(.node (8,[1,2,2],[(3,2),(3,2),(3,4)]) ()
(.node (8,[1,2,2],[(3,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[1,2,3],[(2,2),(3,2)]) ()
.empty
.empty))
(.node (8,[1,2,3],[(2,2),(3,2),(4,4)]) ()
(.node (8,[1,2,3],[(2,2),(3,2),(3,4)]) ()
(.node (8,[1,2,3],[(2,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[1,3],[(3,4)]) ()
.empty
.empty)))
def part140 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[1,2,2],[(3,2),(3,2),(2,4)]) () part141 part142
def part144 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[2,2,2],[(0,2),(2,2),(3,2)]) ()
(.node (8,[1,4,4],[(4,2),(2,4)]) ()
(.node (8,[1,3,6],[]) ()
(.node (8,[1,3,4],[]) ()
.empty
.empty)
.empty)
(.node (8,[2],[(2,4)]) ()
.empty
.empty))
(.node (8,[2,2,2],[(1,2),(1,2),(1,4)]) ()
(.node (8,[2,2,2],[(1,2),(1,2),(1,2)]) ()
(.node (8,[2,2,2],[(0,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[2,2,2],[(1,2),(1,2),(5,2)]) ()
.empty
.empty)))
def part145 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[2,2,2],[(1,4),(2,2),(3,2)]) ()
(.node (8,[2,2,2],[(1,2),(5,2),(3,2)]) ()
(.node (8,[2,2,2],[(1,2),(1,4),(3,2)]) ()
(.node (8,[2,2,2],[(1,2),(1,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (8,[2,2,2],[(1,2),(6,2),(3,2)]) ()
.empty
.empty))
(.node (8,[2,2,2],[(5,2),(3,2),(3,4)]) ()
(.node (8,[2,2,2],[(5,2),(3,2),(3,2)]) ()
(.node (8,[2,2,2],[(1,4),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[2,2,2],[(5,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part143 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[2,2,2],[(1,2),(1,2),(6,2)]) () part144 part145
def part139 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[1,3,2],[]) () part140 part143
def part131 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[1],[(1,4),(3,4)]) () part132 part139
def part149 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[2,2,3],[(0,2),(3,2),(3,2)]) ()
(.node (8,[2,2,2],[(6,2),(3,2),(3,4)]) ()
(.node (8,[2,2,2],[(6,2),(3,2),(3,2)]) ()
(.node (8,[2,2,2],[(6,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (8,[2,2,3],[(0,2),(2,2),(3,2)]) ()
(.node (8,[2,2,2],[(6,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty))
(.node (8,[2,2,3],[(1,2),(1,2),(5,2)]) ()
(.node (8,[2,2,3],[(1,2),(1,2),(1,4)]) ()
(.node (8,[2,2,3],[(1,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (8,[2,2,3],[(1,2),(1,2),(6,2)]) ()
.empty
.empty)))
def part150 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[2,2,3],[(1,4),(3,2),(3,2)]) ()
(.node (8,[2,2,3],[(1,2),(6,2),(3,2)]) ()
(.node (8,[2,2,3],[(1,2),(5,2),(3,2)]) ()
(.node (8,[2,2,3],[(1,2),(1,4),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[2,2,3],[(1,4),(2,2),(3,2)]) ()
.empty
.empty))
(.node (8,[2,2,3],[(5,2),(3,2),(4,4)]) ()
(.node (8,[2,2,3],[(5,2),(3,2),(3,4)]) ()
(.node (8,[2,2,3],[(5,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[2,2,3],[(6,2),(3,2)]) ()
.empty
.empty)))
def part148 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[2,2,3],[(1,2),(1,4),(2,2)]) () part149 part150
def part152 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[2,3],[(1,2),(1,2),(1,2)]) ()
(.node (8,[2,2,3],[(6,2),(3,2),(4,4)]) ()
(.node (8,[2,2,3],[(6,2),(3,2),(3,4)]) ()
(.node (8,[2,2,3],[(6,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[2,3],[(0,2),(2,2),(3,2)]) ()
.empty
.empty))
(.node (8,[2,3],[(1,2),(1,2),(6,2)]) ()
(.node (8,[2,3],[(1,2),(1,2),(5,2)]) ()
(.node (8,[2,3],[(1,2),(1,2),(1,4)]) ()
.empty
.empty)
.empty)
(.node (8,[2,3],[(1,2),(1,4),(2,2)]) ()
.empty
.empty)))
def part153 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[2,3],[(5,2),(3,2),(3,2)]) ()
(.node (8,[2,3],[(1,4),(2,2),(3,2)]) ()
(.node (8,[2,3],[(1,2),(6,2),(3,2)]) ()
(.node (8,[2,3],[(1,2),(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[2,3],[(1,4),(3,2),(3,2)]) ()
.empty
.empty))
(.node (8,[2,3],[(6,2),(3,2)]) ()
(.node (8,[2,3],[(5,2),(3,2),(4,4)]) ()
(.node (8,[2,3],[(5,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (8,[2,3],[(6,2),(3,2),(2,4)]) ()
.empty
.empty)))
def part151 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[2,3],[(1,2),(1,4),(3,2)]) () part152 part153
def part147 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[2,2,3],[(6,2),(3,2),(2,4)]) () part148 part151
def part156 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[3],[(1,2),(1,2),(5,2)]) ()
(.node (8,[3],[(0,2),(3,4)]) ()
(.node (8,[2,3],[(6,2),(3,2),(4,4)]) ()
(.node (8,[2,3],[(6,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (8,[3],[(1,2),(1,2),(1,4)]) ()
(.node (8,[3],[(1,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty))
(.node (8,[3],[(1,2),(1,4),(3,2)]) ()
(.node (8,[3],[(1,2),(1,4),(2,2)]) ()
(.node (8,[3],[(1,2),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (8,[3],[(1,2),(5,2),(3,2)]) ()
.empty
.empty)))
def part157 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[3,6,0],[(0,2)]) ()
(.node (8,[3,2],[(0,2)]) ()
(.node (8,[3],[(5,2),(3,2)]) ()
(.node (8,[3],[(1,4),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[3,4,4],[(0,2)]) ()
.empty
.empty))
(.node (8,[4,4,4],[(3,2),(2,4)]) ()
(.node (8,[4,4,4],[(2,4)]) ()
(.node (8,[4,4,4],[(0,2),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (8,[4,4,4],[(3,2),(3,2),(2,4)]) ()
.empty
.empty)))
def part155 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[3],[(1,2),(6,2),(3,2)]) () part156 part157
def part159 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[4,4,4],[(3,4),(4,2),(2,4)]) ()
(.node (8,[4,4,4],[(3,2),(3,4),(4,2)]) ()
(.node (8,[4,4,4],[(3,2),(3,2),(4,4)]) ()
(.node (8,[4,4,4],[(3,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (8,[4,4,4],[(3,2),(4,4)]) ()
.empty
.empty))
(.node (8,[4,4,6],[(2,4)]) ()
(.node (8,[4,4,6],[(0,2),(4,2),(2,4)]) ()
(.node (8,[4,4,4],[(4,4)]) ()
.empty
.empty)
.empty)
(.node (8,[4,4,6],[(3,2),(2,4)]) ()
.empty
.empty)))
def part160 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[4,4,6],[(3,2),(4,4)]) ()
(.node (8,[4,4,6],[(3,2),(3,2),(4,4)]) ()
(.node (8,[4,4,6],[(3,2),(3,2),(3,4)]) ()
(.node (8,[4,4,6],[(3,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (8,[4,4,6],[(3,2),(3,4),(4,2)]) ()
.empty
.empty))
(.node (8,[4,6,2],[(3,2),(2,4)]) ()
(.node (8,[4,4,6],[(4,4)]) ()
(.node (8,[4,4,6],[(3,4),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (8,[4,6,2],[(3,2),(3,2),(2,4)]) ()
.empty
.empty)))
def part158 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[4,4,6],[(3,2),(3,2),(2,4)]) () part159 part160
def part154 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[4,4,4],[(3,2),(3,2),(3,2)]) () part155 part158
def part146 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[2,3],[(6,2),(3,2),(3,2)]) () part147 part154
def part130 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[2,2,2],[(6,2),(3,2)]) () part131 part146
def part165 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[4,6,2],[(4,4)]) ()
(.node (8,[4,6,2],[(3,2),(3,4),(4,2)]) ()
(.node (8,[4,6,2],[(3,2),(3,2),(4,4)]) ()
(.node (8,[4,6,2],[(3,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (8,[4,6,2],[(3,4),(4,2),(2,4)]) ()
(.node (8,[4,6,2],[(3,2),(4,4)]) ()
.empty
.empty)
.empty))
(.node (8,[6,2,2],[(3,2),(3,2),(2,4)]) ()
(.node (8,[6,0,4],[(2,4)]) ()
(.node (8,[4,6,3],[]) ()
.empty
.empty)
.empty)
(.node (8,[6,2,2],[(3,2),(3,2),(3,2)]) ()
.empty
.empty)))
def part166 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[6,2,3],[(3,2),(3,2),(3,2)]) ()
(.node (8,[6,2,2],[(3,2),(4,4)]) ()
(.node (8,[6,2,2],[(3,2),(3,4),(4,2)]) ()
(.node (8,[6,2,2],[(3,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (8,[6,2,3],[(3,2),(3,2),(2,4)]) ()
.empty
.empty))
(.node (8,[6,2,3],[(3,2),(3,4),(4,2)]) ()
(.node (8,[6,2,3],[(3,2),(3,2),(4,4)]) ()
(.node (8,[6,2,3],[(3,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (8,[6,2,3],[(3,2),(4,4)]) ()
.empty
.empty)))
def part164 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[6,2,2],[(3,2),(3,2),(3,4)]) () part165 part166
def part168 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[0,2,2],[(0,1),(1,2),(6,2)]) ()
(.node (9,[0,2,2],[(0,1),(1,2),(1,4)]) ()
(.node (9,[0,2,2],[(0,1),(1,2),(1,2)]) ()
(.node (9,[0,0,4],[(0,3)]) ()
.empty
.empty)
.empty)
(.node (9,[0,2,2],[(0,1),(1,2),(5,2)]) ()
.empty
.empty))
(.node (9,[0,2,2],[(0,1),(5,2),(3,2)]) ()
(.node (9,[0,2,2],[(0,1),(1,4),(3,2)]) ()
(.node (9,[0,2,2],[(0,1),(1,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (9,[0,2,2],[(0,1),(6,2),(3,2)]) ()
.empty
.empty)))
def part169 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[0,2,3],[(0,1),(1,2),(6,2)]) ()
(.node (9,[0,2,3],[(0,1),(1,2),(1,4)]) ()
(.node (9,[0,2,3],[(0,1),(1,2),(1,2)]) ()
(.node (9,[0,2,2],[(0,3),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (9,[0,2,3],[(0,1),(1,2),(5,2)]) ()
.empty
.empty))
(.node (9,[0,2,3],[(0,1),(5,2),(3,2)]) ()
(.node (9,[0,2,3],[(0,1),(1,4),(3,2)]) ()
(.node (9,[0,2,3],[(0,1),(1,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (9,[0,2,3],[(0,1),(6,2),(3,2)]) ()
.empty
.empty)))
def part167 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (9,[0,2,2],[(0,3),(2,2),(3,2)]) () part168 part169
def part163 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[6,3],[(3,2)]) () part164 part167
def part172 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[0,3],[(0,1),(1,4),(2,2)]) ()
(.node (9,[0,3],[(0,1),(1,2),(1,4)]) ()
(.node (9,[0,3],[(0,1),(1,2),(1,2)]) ()
(.node (9,[0,2,3],[(0,3),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (9,[0,3],[(0,1),(1,2),(6,2)]) ()
(.node (9,[0,3],[(0,1),(1,2),(5,2)]) ()
.empty
.empty)
.empty))
(.node (9,[0,3],[(0,3),(3,4)]) ()
(.node (9,[0,3],[(0,1),(5,2),(3,2)]) ()
(.node (9,[0,3],[(0,1),(1,4),(3,2)]) ()
.empty
.empty)
.empty)
(.node (9,[1],[(0,1),(1,2),(1,2)]) ()
.empty
.empty)))
def part173 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[1,2],[(0,1)]) ()
(.node (9,[1],[(0,1),(6,4)]) ()
(.node (9,[1],[(0,1),(1,4),(3,4)]) ()
(.node (9,[1],[(0,1),(1,2),(5,2)]) ()
.empty
.empty)
.empty)
(.node (9,[1],[(0,3),(2,4)]) ()
.empty
.empty))
(.node (9,[1,4,4],[(0,2),(4,2),(2,4)]) ()
(.node (9,[1,4,4],[(0,1)]) ()
(.node (9,[1,4,4],[]) ()
.empty
.empty)
.empty)
(.node (9,[1,4,4],[(2,4)]) ()
.empty
.empty)))
def part171 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (9,[1],[(0,1),(1,2),(1,4)]) () part172 part173
def part175 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[1,4,4],[(3,2),(3,2),(3,4)]) ()
(.node (9,[1,4,4],[(3,2),(3,2),(2,4)]) ()
(.node (9,[1,4,4],[(3,2),(3,2)]) ()
(.node (9,[1,4,4],[(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (9,[1,4,4],[(3,2),(3,2),(3,2)]) ()
.empty
.empty))
(.node (9,[1,4,4],[(3,2),(4,4)]) ()
(.node (9,[1,4,4],[(3,2),(3,4),(4,2)]) ()
(.node (9,[1,4,4],[(3,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (9,[1,4,4],[(3,4),(4,2),(2,4)]) ()
.empty
.empty)))
def part176 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[1,4,6],[(3,2),(3,2)]) ()
(.node (9,[1,4,6],[(3,2)]) ()
(.node (9,[1,4,6],[(2,4)]) ()
(.node (9,[1,4,6],[]) ()
.empty
.empty)
.empty)
(.node (9,[1,4,6],[(3,2),(2,4)]) ()
.empty
.empty))
(.node (9,[1,4,6],[(3,2),(3,2),(3,4)]) ()
(.node (9,[1,4,6],[(3,2),(3,2),(3,2)]) ()
(.node (9,[1,4,6],[(3,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (9,[1,4,6],[(3,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part174 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (9,[1,4,4],[(4,4)]) () part175 part176
def part170 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (9,[1,4,4],[(3,2)]) () part171 part174
def part162 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (9,[0,2,3],[(0,3),(2,2),(3,2)]) () part163 part170
def part180 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[1,6,2],[(3,2),(2,4)]) ()
(.node (9,[1,4,6],[(4,4)]) ()
(.node (9,[1,4,6],[(3,4),(4,2),(2,4)]) ()
(.node (9,[1,4,6],[(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (9,[1,6,2],[(3,2)]) ()
(.node (9,[1,6,0],[(0,1)]) ()
.empty
.empty)
.empty))
(.node (9,[1,6,2],[(3,2),(3,2),(3,2)]) ()
(.node (9,[1,6,2],[(3,2),(3,2),(2,4)]) ()
(.node (9,[1,6,2],[(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (9,[1,6,2],[(3,2),(3,2),(3,4)]) ()
.empty
.empty)))
def part181 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[3,2,2],[(2,2),(3,2)]) ()
(.node (9,[1,6,3],[(0,2)]) ()
(.node (9,[1,6,2],[(3,2),(4,4)]) ()
(.node (9,[1,6,2],[(3,2),(3,4),(4,2)]) ()
.empty
.empty)
.empty)
(.node (9,[3,0,4],[]) ()
.empty
.empty))
(.node (9,[3,2,2],[(2,2),(3,2),(3,4)]) ()
(.node (9,[3,2,2],[(2,2),(3,2),(3,2)]) ()
(.node (9,[3,2,2],[(2,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (9,[3,2,2],[(2,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part179 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (9,[1,6,2],[(3,2),(3,2),(4,4)]) () part180 part181
def part183 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[3,2,3],[(2,2),(3,2)]) ()
(.node (9,[3,2,2],[(3,2),(3,2),(3,4)]) ()
(.node (9,[3,2,2],[(3,2),(3,2),(3,2)]) ()
(.node (9,[3,2,2],[(3,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (9,[3,2,2],[(3,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (9,[3,2,3],[(2,2),(3,2),(3,4)]) ()
(.node (9,[3,2,3],[(2,2),(3,2),(3,2)]) ()
(.node (9,[3,2,3],[(2,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (9,[3,2,3],[(2,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part184 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (9,[3,3],[(3,4)]) ()
(.node (9,[3,2,3],[(3,2),(3,2),(3,4)]) ()
(.node (9,[3,2,3],[(3,2),(3,2),(3,2)]) ()
(.node (9,[3,2,3],[(3,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (9,[3,2,3],[(3,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (10,[],[(0,2),(1,2),(1,4)]) ()
(.node (10,[],[(0,2),(1,2),(1,2)]) ()
(.node (9,[4],[(2,4)]) ()
.empty
.empty)
.empty)
(.node (10,[],[(0,2),(1,2),(5,2)]) ()
.empty
.empty)))
def part182 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (9,[3,2,3],[(3,2),(3,2)]) () part183 part184
def part178 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (9,[3,2,2],[(3,2),(3,2)]) () part179 part182
def part187 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[],[(2,2),(1,2),(5,2)]) ()
(.node (10,[],[(1,2),(2,4)]) ()
(.node (10,[],[(0,4),(2,4)]) ()
(.node (10,[],[(0,2),(6,4)]) ()
.empty
.empty)
.empty)
(.node (10,[],[(2,2),(1,2),(1,4)]) ()
(.node (10,[],[(2,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty))
(.node (10,[],[(2,2),(5,2),(3,2)]) ()
(.node (10,[],[(2,2),(1,4),(2,2)]) ()
(.node (10,[],[(2,2),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (10,[],[(2,4),(3,4)]) ()
.empty
.empty)))
def part188 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2],[(2,4)]) ()
(.node (10,[0,4,4],[(5,2),(2,4)]) ()
(.node (10,[0,4,4],[(0,2)]) ()
(.node (10,[0,2],[(0,2)]) ()
.empty
.empty)
.empty)
(.node (10,[0,6,0],[(0,2)]) ()
.empty
.empty))
(.node (10,[2,2,2],[(1,2),(1,2),(1,2)]) ()
(.node (10,[2,2,2],[(0,2),(3,2),(3,2)]) ()
(.node (10,[2,2,2],[(0,2),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,2,2],[(1,2),(1,2),(1,4)]) ()
.empty
.empty)))
def part186 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[],[(7,4)]) () part187 part188
def part190 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,2,2],[(1,2),(6,2),(3,2)]) ()
(.node (10,[2,2,2],[(1,2),(1,4),(3,2)]) ()
(.node (10,[2,2,2],[(1,2),(1,4),(2,2)]) ()
(.node (10,[2,2,2],[(1,2),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,2,2],[(1,2),(5,2),(3,2)]) ()
.empty
.empty))
(.node (10,[2,2,2],[(5,2),(3,2),(3,2)]) ()
(.node (10,[2,2,2],[(1,4),(3,2),(3,2)]) ()
(.node (10,[2,2,2],[(1,4),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,2,2],[(5,2),(3,2),(3,4)]) ()
.empty
.empty)))
def part191 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,2,2],[(6,2),(3,2),(4,4)]) ()
(.node (10,[2,2,2],[(6,2),(3,2),(3,2)]) ()
(.node (10,[2,2,2],[(6,2),(3,2),(2,4)]) ()
(.node (10,[2,2,2],[(6,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,2,2],[(6,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (10,[2,2,3],[(1,2),(1,2),(1,2)]) ()
(.node (10,[2,2,3],[(0,2),(3,2),(3,2)]) ()
(.node (10,[2,2,3],[(0,2),(2,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,2,3],[(1,2),(1,2),(1,4)]) ()
.empty
.empty)))
def part189 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,2,2],[(5,2),(3,2),(4,4)]) () part190 part191
def part185 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,2,2],[(1,2),(1,2),(5,2)]) () part186 part189
def part177 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[],[(0,2),(1,4),(3,4)]) () part178 part185
def part161 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (9,[1,4,6],[(3,2),(3,4),(4,2)]) () part162 part177
def part129 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[4,6,2],[(3,2),(3,2),(3,2)]) () part130 part161
def part197 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,2,3],[(1,4),(2,2),(3,2)]) ()
(.node (10,[2,2,3],[(1,2),(1,4),(3,2)]) ()
(.node (10,[2,2,3],[(1,2),(1,4),(2,2)]) ()
(.node (10,[2,2,3],[(1,2),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,2,3],[(1,2),(6,2),(3,2)]) ()
(.node (10,[2,2,3],[(1,2),(5,2),(3,2)]) ()
.empty
.empty)
.empty))
(.node (10,[2,2,3],[(5,2),(3,2),(3,4)]) ()
(.node (10,[2,2,3],[(5,2),(3,2),(3,2)]) ()
(.node (10,[2,2,3],[(1,4),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,2,3],[(5,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part198 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,3],[(0,2),(2,2),(3,2)]) ()
(.node (10,[2,2,3],[(6,2),(3,2),(3,4)]) ()
(.node (10,[2,2,3],[(6,2),(3,2),(3,2)]) ()
(.node (10,[2,2,3],[(6,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (10,[2,2,3],[(6,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (10,[2,3],[(1,2),(1,2),(5,2)]) ()
(.node (10,[2,3],[(1,2),(1,2),(1,4)]) ()
(.node (10,[2,3],[(1,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,3],[(1,2),(1,2),(6,2)]) ()
.empty
.empty)))
def part196 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,2,3],[(6,2),(3,2)]) () part197 part198
def part200 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,3],[(1,4),(3,2),(3,2)]) ()
(.node (10,[2,3],[(1,2),(6,2),(3,2)]) ()
(.node (10,[2,3],[(1,2),(5,2),(3,2)]) ()
(.node (10,[2,3],[(1,2),(1,4),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,3],[(1,4),(2,2),(3,2)]) ()
.empty
.empty))
(.node (10,[2,3],[(5,2),(3,2),(4,4)]) ()
(.node (10,[2,3],[(5,2),(3,2),(3,4)]) ()
(.node (10,[2,3],[(5,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[2,3],[(6,2),(3,2)]) ()
.empty
.empty)))
def part201 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[3],[(1,2),(1,2),(1,2)]) ()
(.node (10,[2,3],[(6,2),(3,2),(4,4)]) ()
(.node (10,[2,3],[(6,2),(3,2),(3,4)]) ()
(.node (10,[2,3],[(6,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[3],[(0,2),(3,4)]) ()
.empty
.empty))
(.node (10,[3],[(1,2),(1,2),(6,2)]) ()
(.node (10,[3],[(1,2),(1,2),(5,2)]) ()
(.node (10,[3],[(1,2),(1,2),(1,4)]) ()
.empty
.empty)
.empty)
(.node (10,[3],[(1,2),(1,4),(2,2)]) ()
.empty
.empty)))
def part199 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,3],[(6,2),(3,2),(2,4)]) () part200 part201
def part195 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,3],[(1,2),(1,4),(2,2)]) () part196 part199
def part204 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[3,4,4],[(0,2)]) ()
(.node (10,[3],[(1,4),(2,2),(3,2)]) ()
(.node (10,[3],[(1,2),(6,2),(3,2)]) ()
(.node (10,[3],[(1,2),(5,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[3,2],[(0,2)]) ()
(.node (10,[3],[(5,2),(3,2)]) ()
.empty
.empty)
.empty))
(.node (10,[4,4,4],[(2,4)]) ()
(.node (10,[4,4,4],[(0,2),(4,2),(2,4)]) ()
(.node (10,[3,6,0],[(0,2)]) ()
.empty
.empty)
.empty)
(.node (10,[4,4,4],[(3,2),(2,4)]) ()
.empty
.empty)))
def part205 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[4,4,4],[(3,2),(4,4)]) ()
(.node (10,[4,4,4],[(3,2),(3,2),(4,4)]) ()
(.node (10,[4,4,4],[(3,2),(3,2),(3,4)]) ()
(.node (10,[4,4,4],[(3,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[4,4,4],[(3,2),(3,4),(4,2)]) ()
.empty
.empty))
(.node (10,[4,4,6],[(0,2),(4,2),(2,4)]) ()
(.node (10,[4,4,4],[(4,4)]) ()
(.node (10,[4,4,4],[(3,4),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (10,[4,4,6],[(2,4)]) ()
.empty
.empty)))
def part203 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[4,4,4],[(3,2),(3,2),(2,4)]) () part204 part205
def part207 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[4,4,6],[(3,2),(3,4),(4,2)]) ()
(.node (10,[4,4,6],[(3,2),(3,2),(3,4)]) ()
(.node (10,[4,4,6],[(3,2),(3,2),(3,2)]) ()
(.node (10,[4,4,6],[(3,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (10,[4,4,6],[(3,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (10,[4,4,6],[(4,4)]) ()
(.node (10,[4,4,6],[(3,4),(4,2),(2,4)]) ()
(.node (10,[4,4,6],[(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (10,[4,6,2],[(3,2),(2,4)]) ()
.empty
.empty)))
def part208 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[4,6,2],[(3,2),(4,4)]) ()
(.node (10,[4,6,2],[(3,2),(3,2),(4,4)]) ()
(.node (10,[4,6,2],[(3,2),(3,2),(3,4)]) ()
(.node (10,[4,6,2],[(3,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (10,[4,6,2],[(3,2),(3,4),(4,2)]) ()
.empty
.empty))
(.node (10,[6,0,4],[(2,4)]) ()
(.node (10,[4,6,2],[(4,4)]) ()
(.node (10,[4,6,2],[(3,4),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (10,[6,2,2],[(3,2),(3,2),(2,4)]) ()
.empty
.empty)))
def part206 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[4,6,2],[(3,2),(3,2),(2,4)]) () part207 part208
def part202 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[4,4,6],[(3,2),(2,4)]) () part203 part206
def part194 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[3],[(1,2),(1,4),(3,2)]) () part195 part202
def part212 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[6,2,3],[(3,2),(3,2),(3,2)]) ()
(.node (10,[6,2,2],[(3,2),(3,4),(4,2)]) ()
(.node (10,[6,2,2],[(3,2),(3,2),(4,4)]) ()
(.node (10,[6,2,2],[(3,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (10,[6,2,3],[(3,2),(3,2),(2,4)]) ()
(.node (10,[6,2,2],[(3,2),(4,4)]) ()
.empty
.empty)
.empty))
(.node (10,[6,2,3],[(3,2),(3,4),(4,2)]) ()
(.node (10,[6,2,3],[(3,2),(3,2),(4,4)]) ()
(.node (10,[6,2,3],[(3,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (10,[6,2,3],[(3,2),(4,4)]) ()
.empty
.empty)))
def part213 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0],[(1,2),(1,2),(6,2)]) ()
(.node (11,[0],[(1,2),(1,2),(1,4)]) ()
(.node (11,[0],[(1,2),(1,2),(1,2)]) ()
(.node (11,[0],[(0,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0],[(1,2),(1,2),(5,2)]) ()
.empty
.empty))
(.node (11,[0],[(1,4),(3,4)]) ()
(.node (11,[0],[(1,2),(5,2),(3,2)]) ()
(.node (11,[0],[(1,2),(1,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (11,[0],[(6,4)]) ()
.empty
.empty)))
def part211 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[6,3],[(3,2)]) () part212 part213
def part215 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,2,2],[(0,2),(1,2),(6,2)]) ()
(.node (11,[0,2,2],[(0,2),(1,2),(1,4)]) ()
(.node (11,[0,2,2],[(0,2),(1,2),(1,2)]) ()
(.node (11,[0,2],[(1,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0,2,2],[(0,2),(1,2),(5,2)]) ()
.empty
.empty))
(.node (11,[0,2,2],[(0,2),(5,2),(3,2)]) ()
(.node (11,[0,2,2],[(0,2),(1,4),(3,2)]) ()
(.node (11,[0,2,2],[(0,2),(1,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (11,[0,2,2],[(0,2),(6,2),(3,2)]) ()
.empty
.empty)))
def part216 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,2,2],[(5,2),(3,2)]) ()
(.node (11,[0,2,2],[(4,2),(3,2),(3,4)]) ()
(.node (11,[0,2,2],[(4,2),(3,2),(3,2)]) ()
(.node (11,[0,2,2],[(0,4),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[0,2,2],[(4,2),(3,2),(4,4)]) ()
.empty
.empty))
(.node (11,[0,2,2],[(5,2),(3,2),(3,4)]) ()
(.node (11,[0,2,2],[(5,2),(3,2),(3,2)]) ()
(.node (11,[0,2,2],[(5,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0,2,2],[(5,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part214 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,2,2],[(0,4),(2,2),(3,2)]) () part215 part216
def part210 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,4],[(4,2),(2,4)]) () part211 part214
def part219 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,2,3],[(0,2),(5,2),(3,2)]) ()
(.node (11,[0,2,3],[(0,2),(1,2),(6,2)]) ()
(.node (11,[0,2,3],[(0,2),(1,2),(5,2)]) ()
(.node (11,[0,2,3],[(0,2),(1,2),(1,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0,2,3],[(0,2),(1,4),(3,2)]) ()
(.node (11,[0,2,3],[(0,2),(1,4),(2,2)]) ()
.empty
.empty)
.empty))
(.node (11,[0,2,3],[(0,4),(3,2),(3,2)]) ()
(.node (11,[0,2,3],[(0,4),(2,2),(3,2)]) ()
(.node (11,[0,2,3],[(0,2),(6,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[0,2,3],[(4,2),(3,2),(3,2)]) ()
.empty
.empty)))
def part220 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,2,3],[(5,2),(3,2),(3,4)]) ()
(.node (11,[0,2,3],[(5,2),(3,2),(2,4)]) ()
(.node (11,[0,2,3],[(5,2),(3,2)]) ()
(.node (11,[0,2,3],[(4,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0,2,3],[(5,2),(3,2),(3,2)]) ()
.empty
.empty))
(.node (11,[0,3],[(0,2),(1,2),(1,4)]) ()
(.node (11,[0,3],[(0,2),(1,2),(1,2)]) ()
(.node (11,[0,2,3],[(5,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0,3],[(0,2),(1,2),(5,2)]) ()
.empty
.empty)))
def part218 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,2,3],[(4,2),(3,2),(3,4)]) () part219 part220
def part222 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,3],[(0,4),(2,2),(3,2)]) ()
(.node (11,[0,3],[(0,2),(5,2),(3,2)]) ()
(.node (11,[0,3],[(0,2),(1,4),(3,2)]) ()
(.node (11,[0,3],[(0,2),(1,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (11,[0,3],[(0,2),(6,2),(3,2)]) ()
.empty
.empty))
(.node (11,[0,4,4],[(2,2),(2,4)]) ()
(.node (11,[0,4,4],[(1,4)]) ()
(.node (11,[0,3],[(4,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[0,4,4],[(2,2),(3,2),(2,4)]) ()
.empty
.empty)))
def part223 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,4,4],[(2,4),(4,2),(2,4)]) ()
(.node (11,[0,4,4],[(2,2),(3,4),(4,2)]) ()
(.node (11,[0,4,4],[(2,2),(3,2),(4,4)]) ()
(.node (11,[0,4,4],[(2,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0,4,4],[(2,2),(4,4)]) ()
.empty
.empty))
(.node (11,[0,4,6],[(2,2),(3,2),(2,4)]) ()
(.node (11,[0,4,6],[(2,2),(2,4)]) ()
(.node (11,[0,4,4],[(3,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0,4,6],[(2,2),(3,2),(3,2)]) ()
.empty
.empty)))
def part221 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,4,4],[(2,2),(3,2),(3,2)]) () part222 part223
def part217 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,3],[(0,2),(1,2),(6,2)]) () part218 part221
def part209 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,2,3],[(0,2),(1,2),(1,2)]) () part210 part217
def part193 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[6,2,2],[(3,2),(3,2),(3,2)]) () part194 part209
def part228 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,6,0],[(1,4)]) ()
(.node (11,[0,4,6],[(2,2),(4,4)]) ()
(.node (11,[0,4,6],[(2,2),(3,4),(4,2)]) ()
(.node (11,[0,4,6],[(2,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0,4,6],[(3,4)]) ()
(.node (11,[0,4,6],[(2,4),(4,2),(2,4)]) ()
.empty
.empty)
.empty))
(.node (11,[0,6,2],[(2,2),(3,2),(3,4)]) ()
(.node (11,[0,6,2],[(2,2),(3,2),(3,2)]) ()
(.node (11,[0,6,2],[(2,2),(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (11,[0,6,2],[(2,2),(3,2),(4,4)]) ()
.empty
.empty)))
def part229 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1],[(0,2),(1,2),(5,2)]) ()
(.node (11,[1],[(0,2),(1,2),(1,2)]) ()
(.node (11,[0,6,3],[(2,2)]) ()
(.node (11,[0,6,2],[(2,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (11,[1],[(0,2),(1,2),(1,4)]) ()
.empty
.empty))
(.node (11,[1],[(0,2),(5,2),(3,2)]) ()
(.node (11,[1],[(0,2),(1,4),(2,2)]) ()
(.node (11,[1],[(0,2),(1,2),(6,2)]) ()
.empty
.empty)
.empty)
(.node (11,[1],[(0,4),(3,4)]) ()
.empty
.empty)))
def part227 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,6,2],[(2,2),(3,4),(4,2)]) () part228 part229
def part231 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,2,2],[(3,2),(3,2),(4,4)]) ()
(.node (11,[1,2,2],[(3,2),(3,2),(3,2)]) ()
(.node (11,[1,2],[(0,4)]) ()
(.node (11,[1,0,4],[(3,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (11,[1,2,2],[(3,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (11,[1,2,2],[(4,2),(3,2),(3,2)]) ()
(.node (11,[1,2,2],[(4,2),(3,2),(2,4)]) ()
(.node (11,[1,2,2],[(4,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[1,2,2],[(4,2),(3,2),(3,4)]) ()
.empty
.empty)))
def part232 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,2,3],[(4,2),(3,2),(2,4)]) ()
(.node (11,[1,2,3],[(3,2),(3,2),(4,4)]) ()
(.node (11,[1,2,3],[(3,2),(3,2),(3,4)]) ()
(.node (11,[1,2,3],[(3,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[1,2,3],[(4,2),(3,2)]) ()
.empty
.empty))
(.node (11,[1,2,3],[(4,2),(3,2),(4,4)]) ()
(.node (11,[1,2,3],[(4,2),(3,2),(3,4)]) ()
(.node (11,[1,2,3],[(4,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[1,3],[(3,2),(3,2)]) ()
.empty
.empty)))
def part230 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,2,2],[(4,2),(3,2),(4,4)]) () part231 part232
def part226 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1],[(5,4)]) () part227 part230
def part235 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,4,4],[(1,2),(3,4),(4,2)]) ()
(.node (11,[1,4,4],[(1,2),(3,2),(3,2)]) ()
(.node (11,[1,4,4],[(1,2),(3,2),(2,4)]) ()
(.node (11,[1,4,4],[(1,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (11,[1,4,4],[(1,2),(3,2),(4,4)]) ()
(.node (11,[1,4,4],[(1,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty))
(.node (11,[1,4,4],[(2,4)]) ()
(.node (11,[1,4,4],[(1,4),(4,2),(2,4)]) ()
(.node (11,[1,4,4],[(1,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (11,[1,4,6],[(1,2),(2,4)]) ()
.empty
.empty)))
def part236 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,4,6],[(1,2),(4,4)]) ()
(.node (11,[1,4,6],[(1,2),(3,2),(4,4)]) ()
(.node (11,[1,4,6],[(1,2),(3,2),(3,4)]) ()
(.node (11,[1,4,6],[(1,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[1,4,6],[(1,2),(3,4),(4,2)]) ()
.empty
.empty))
(.node (11,[1,6,0],[(0,4)]) ()
(.node (11,[1,4,6],[(2,4)]) ()
(.node (11,[1,4,6],[(1,4),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (11,[1,6,2],[(1,2),(3,2),(2,4)]) ()
.empty
.empty)))
def part234 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,4,6],[(1,2),(3,2),(2,4)]) () part235 part236
def part238 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,6,3],[(1,2)]) ()
(.node (11,[1,6,2],[(1,2),(3,4),(4,2)]) ()
(.node (11,[1,6,2],[(1,2),(3,2),(4,4)]) ()
(.node (11,[1,6,2],[(1,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (11,[1,6,2],[(1,2),(4,4)]) ()
.empty
.empty))
(.node (11,[2,2,2],[(2,2),(3,2),(3,2)]) ()
(.node (11,[2,0,4],[(2,2),(2,4)]) ()
(.node (11,[2],[(4,4)]) ()
.empty
.empty)
.empty)
(.node (11,[2,2,2],[(2,2),(3,2),(3,4)]) ()
.empty
.empty)))
def part239 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[2,2,2],[(3,2),(3,2),(4,4)]) ()
(.node (11,[2,2,2],[(3,2),(3,2),(3,2)]) ()
(.node (11,[2,2,2],[(3,2),(3,2),(2,4)]) ()
(.node (11,[2,2,2],[(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[2,2,2],[(3,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (11,[2,2,3],[(2,2),(3,2),(4,4)]) ()
(.node (11,[2,2,3],[(2,2),(3,2),(3,4)]) ()
(.node (11,[2,2,3],[(2,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[2,2,3],[(3,2),(3,2)]) ()
.empty
.empty)))
def part237 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[2,2,2],[(2,2),(3,2),(4,4)]) () part238 part239
def part233 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,6,2],[(1,2),(3,2),(3,2)]) () part234 part237
def part225 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,4,4],[(0,4)]) () part226 part233
def part243 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[2,4,4],[(0,2),(3,2),(2,4)]) ()
(.node (11,[2,2,3],[(3,2),(3,2),(4,4)]) ()
(.node (11,[2,2,3],[(3,2),(3,2),(3,4)]) ()
(.node (11,[2,2,3],[(3,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[2,4,4],[(0,2),(2,4)]) ()
(.node (11,[2,3],[(2,2),(3,2)]) ()
.empty
.empty)
.empty))
(.node (11,[2,4,4],[(0,2),(3,2),(4,4)]) ()
(.node (11,[2,4,4],[(0,2),(3,2),(3,4)]) ()
(.node (11,[2,4,4],[(0,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[2,4,4],[(0,2),(3,4),(4,2)]) ()
.empty
.empty)))
def part244 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[2,4,6],[(0,2),(3,2),(3,2)]) ()
(.node (11,[2,4,6],[(0,2),(2,4)]) ()
(.node (11,[2,4,4],[(1,4)]) ()
(.node (11,[2,4,4],[(0,4),(4,2),(2,4)]) ()
.empty
.empty)
.empty)
(.node (11,[2,4,6],[(0,2),(3,2),(2,4)]) ()
.empty
.empty))
(.node (11,[2,4,6],[(0,2),(3,4),(4,2)]) ()
(.node (11,[2,4,6],[(0,2),(3,2),(4,4)]) ()
(.node (11,[2,4,6],[(0,2),(3,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (11,[2,4,6],[(0,2),(4,4)]) ()
.empty
.empty)))
def part242 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[2,4,4],[(0,2),(4,4)]) () part243 part244
def part246 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[2,6,2],[(0,2),(3,2),(4,4)]) ()
(.node (11,[2,6,2],[(0,2),(3,2),(3,2)]) ()
(.node (11,[2,6,2],[(0,2),(3,2),(2,4)]) ()
(.node (11,[2,4,6],[(1,4)]) ()
.empty
.empty)
.empty)
(.node (11,[2,6,2],[(0,2),(3,2),(3,4)]) ()
.empty
.empty))
(.node (11,[2,6,3],[(0,2)]) ()
(.node (11,[2,6,2],[(0,2),(4,4)]) ()
(.node (11,[2,6,2],[(0,2),(3,4),(4,2)]) ()
.empty
.empty)
.empty)
(.node (11,[3],[(3,4)]) ()
.empty
.empty)))
def part247 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[3,2,2],[(2,2),(3,2),(2,4)]) ()
(.node (11,[3,2,2],[(1,2),(3,2),(4,4)]) ()
(.node (11,[3,2,2],[(1,2),(3,2),(3,4)]) ()
(.node (11,[3,2,2],[(1,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[3,2,2],[(2,2),(3,2)]) ()
.empty
.empty))
(.node (11,[3,2,2],[(2,2),(3,2),(4,4)]) ()
(.node (11,[3,2,2],[(2,2),(3,2),(3,4)]) ()
(.node (11,[3,2,2],[(2,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[3,2,3],[(1,2),(3,2),(3,2)]) ()
.empty
.empty)))
def part245 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[3,0,4],[(1,2),(2,4)]) () part246 part247
def part241 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[2,4,6],[(0,4),(4,2),(2,4)]) () part242 part245
def part250 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[3,2,3],[(2,2),(3,2),(4,4)]) ()
(.node (11,[3,2,3],[(2,2),(3,2),(2,4)]) ()
(.node (11,[3,2,3],[(2,2),(3,2)]) ()
(.node (11,[3,2,3],[(1,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (11,[3,2,3],[(2,2),(3,2),(3,4)]) ()
(.node (11,[3,2,3],[(2,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty))
(.node (11,[3,4,6],[(0,4)]) ()
(.node (11,[3,4,4],[(0,4)]) ()
(.node (11,[3,3],[(1,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[4],[(2,4)]) ()
.empty
.empty)))
def part251 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[4,2,2],[(1,2),(3,2),(2,4)]) ()
(.node (11,[4,2,2],[(0,2),(3,2),(4,4)]) ()
(.node (11,[4,2,2],[(0,2),(3,2),(3,4)]) ()
(.node (11,[4,2,2],[(0,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[4,2,2],[(1,2),(3,2)]) ()
.empty
.empty))
(.node (11,[4,2,2],[(1,2),(3,2),(4,4)]) ()
(.node (11,[4,2,2],[(1,2),(3,2),(3,4)]) ()
(.node (11,[4,2,2],[(1,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[4,2,3],[(0,2),(3,2),(3,2)]) ()
.empty
.empty)))
def part249 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[4,0,4],[(0,2),(2,4)]) () part250 part251
def part253 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[4,2,3],[(1,2),(3,2),(3,4)]) ()
(.node (11,[4,2,3],[(1,2),(3,2),(2,4)]) ()
(.node (11,[4,2,3],[(1,2),(3,2)]) ()
(.node (11,[4,2,3],[(0,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (11,[4,2,3],[(1,2),(3,2),(3,2)]) ()
.empty
.empty))
(.node (11,[5],[(1,4)]) ()
(.node (11,[4,3],[(0,2),(3,2)]) ()
(.node (11,[4,2,3],[(1,2),(3,2),(4,4)]) ()
.empty
.empty)
.empty)
(.node (11,[5,2,2],[(0,2),(3,2)]) ()
.empty
.empty)))
def part254 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[5,2,3],[(0,2),(3,2),(2,4)]) ()
(.node (11,[5,2,2],[(0,2),(3,2),(4,4)]) ()
(.node (11,[5,2,2],[(0,2),(3,2),(3,4)]) ()
(.node (11,[5,2,2],[(0,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[5,2,3],[(0,2),(3,2)]) ()
.empty
.empty))
(.node (11,[5,2,3],[(0,2),(3,2),(4,4)]) ()
(.node (11,[5,2,3],[(0,2),(3,2),(3,4)]) ()
(.node (11,[5,2,3],[(0,2),(3,2),(3,2)]) ()
.empty
.empty)
.empty)
(.node (11,[6],[(0,4)]) ()
.empty
.empty)))
def part252 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[5,2,2],[(0,2),(3,2),(2,4)]) () part253 part254
def part248 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[4,2,3],[(0,2),(3,2),(3,4)]) () part249 part252
def part240 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[3,2,3],[(1,2),(3,2),(3,4)]) () part241 part248
def part224 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[2,2,3],[(3,2),(3,2),(2,4)]) () part225 part240
def part192 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,4,6],[(2,2),(3,2),(3,4)]) () part193 part224
def part128 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,2,3],[(1,2),(1,2),(5,2)]) () part129 part192
def part0 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[],[(0,4),(2,4)]) () part1 part128

def cert : Certificate := {
  depth := 3
  ctxL := 1
  ctxR := 2
  states := part0
  leftEdges := (.node [2,2,3] [[2,3]]
(.node [1,0,2] [[0,2]]
(.node [0,3,2] [[3,2]]
(.node [0,0,6] [[0,6,0]]
(.node [0,0,2] [[0,2]]
(.node [0] [[]]
(.node [] [[]]
.empty
.empty)
.empty)
(.node [0,0,4] [[0,4,4]]
.empty
.empty))
(.node [0,2,3] [[2,3]]
(.node [0,2,2] [[2,2,3],[2,2,2]]
(.node [0,2] [[2]]
.empty
.empty)
.empty)
(.node [0,3] [[3]]
.empty
.empty)))
(.node [0,6,0] [[6,0,4]]
(.node [0,4,4] [[4,4,6],[4,4,4]]
(.node [0,3,6] [[3,6,0]]
(.node [0,3,4] [[3,4,4]]
.empty
.empty)
.empty)
(.node [0,4,6] [[4,6,2]]
.empty
.empty))
(.node [0,6,3] [[6,3]]
(.node [0,6,2] [[6,2,3],[6,2,2]]
.empty
.empty)
(.node [1] [[]]
.empty
.empty))))
(.node [1,4,4] [[4,4,6],[4,4,4]]
(.node [1,2,3] [[2,3]]
(.node [1,2] [[2]]
(.node [1,0,6] [[0,6,0]]
(.node [1,0,4] [[0,4,4]]
.empty
.empty)
.empty)
(.node [1,2,2] [[2,2,3],[2,2,2]]
.empty
.empty))
(.node [1,3,4] [[3,4,4]]
(.node [1,3,2] [[3,2]]
(.node [1,3] [[3]]
.empty
.empty)
.empty)
(.node [1,3,6] [[3,6,0]]
.empty
.empty)))
(.node [2] [[]]
(.node [1,6,2] [[6,2,3],[6,2,2]]
(.node [1,6,0] [[6,0,4]]
(.node [1,4,6] [[4,6,2]]
.empty
.empty)
.empty)
(.node [1,6,3] [[6,3]]
.empty
.empty))
(.node [2,2] [[2]]
(.node [2,0,4] [[0,4,4]]
.empty
.empty)
(.node [2,2,2] [[2,2,3],[2,2,2]]
.empty
.empty)))))
(.node [4,0,4] [[0,4,4]]
(.node [3,2,2] [[2,2,3],[2,2,2]]
(.node [2,6,2] [[6,2,3],[6,2,2]]
(.node [2,4,6] [[4,6,2]]
(.node [2,4,4] [[4,4,6],[4,4,4]]
(.node [2,3] [[3]]
.empty
.empty)
.empty)
(.node [2,6,0] [[6,0,4]]
.empty
.empty))
(.node [3,0,4] [[0,4,4]]
(.node [3] [[]]
(.node [2,6,3] [[6,3]]
.empty
.empty)
.empty)
(.node [3,2] [[2]]
.empty
.empty)))
(.node [3,6,0] [[6,0,4]]
(.node [3,4,4] [[4,4,6],[4,4,4]]
(.node [3,3] [[3]]
(.node [3,2,3] [[2,3]]
.empty
.empty)
.empty)
(.node [3,4,6] [[4,6,2]]
.empty
.empty))
(.node [3,6,3] [[6,3]]
(.node [3,6,2] [[6,2,3],[6,2,2]]
.empty
.empty)
(.node [4] [[]]
.empty
.empty))))
(.node [5,2,2] [[2,2,3],[2,2,2]]
(.node [4,4,6] [[4,6,2]]
(.node [4,3] [[3]]
(.node [4,2,3] [[2,3]]
(.node [4,2,2] [[2,2,3],[2,2,2]]
.empty
.empty)
.empty)
(.node [4,4,4] [[4,4,6],[4,4,4]]
.empty
.empty))
(.node [5] [[]]
(.node [4,6,3] [[6,3]]
(.node [4,6,2] [[6,2,3],[6,2,2]]
.empty
.empty)
.empty)
(.node [5,0,4] [[0,4,4]]
.empty
.empty)))
(.node [6,2,2] [[2,2,3],[2,2,2]]
(.node [6] [[]]
(.node [5,3] [[3]]
(.node [5,2,3] [[2,3]]
.empty
.empty)
.empty)
(.node [6,0,4] [[0,4,4]]
.empty
.empty))
(.node [6,3] [[3]]
(.node [6,2,3] [[2,3]]
.empty
.empty)
(.node [7] [[]]
.empty
.empty))))))
  rightEdges := (.node [(1,2),(3,2),(4,4)] [[(3,2),(4,4)]]
(.node [(0,2),(3,2),(2,4)] [[(3,2),(2,4)]]
(.node [(0,1),(3,4)] [[(3,4)]]
(.node [(0,1),(2,2),(1,2)] [[(2,2),(1,2),(6,2)],[(2,2),(1,2),(1,4)],[(2,2),(1,2),(1,2)],[(2,2),(1,2),(5,2)]]
(.node [(0,1),(1,2),(5,2)] [[(1,2),(5,2),(3,2)]]
(.node [(0,1),(1,2),(1,2)] [[(1,2),(1,2),(6,2)],[(1,2),(1,2),(1,4)],[(1,2),(1,2),(1,2)],[(1,2),(1,2),(5,2)]]
(.node [(0,1)] [[]]
(.node [] [[]]
.empty
.empty)
.empty)
(.node [(0,1),(1,2),(2,4)] [[(1,2),(2,4)]]
(.node [(0,1),(1,2),(1,4)] [[(1,2),(1,4),(2,2)],[(1,2),(1,4),(3,2)]]
.empty
.empty)
.empty))
(.node [(0,1),(1,4),(3,2)] [[(1,4),(3,2),(3,2)]]
(.node [(0,1),(1,4),(2,2)] [[(1,4),(2,2),(3,2)]]
(.node [(0,1),(1,2),(6,2)] [[(1,2),(6,2),(3,2)]]
.empty
.empty)
.empty)
(.node [(0,1),(1,4),(3,4)] [[(1,4),(3,4)]]
.empty
.empty)))
(.node [(0,1),(3,2)] [[(3,2)]]
(.node [(0,1),(2,2),(5,2)] [[(2,2),(5,2),(3,2)]]
(.node [(0,1),(2,2),(3,2)] [[(2,2),(3,2)],[(2,2),(3,2),(2,4)],[(2,2),(3,2),(3,2)],[(2,2),(3,2),(4,4)],[(2,2),(3,2),(3,4)]]
(.node [(0,1),(2,2),(1,4)] [[(2,2),(1,4),(2,2)]]
.empty
.empty)
.empty)
(.node [(0,1),(2,4),(3,4)] [[(2,4),(3,4)]]
(.node [(0,1),(2,4)] [[(2,4)]]
.empty
.empty)
.empty))
(.node [(0,1),(3,2),(3,4)] [[(3,2),(3,4),(4,2)]]
(.node [(0,1),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
(.node [(0,1),(3,2),(2,4)] [[(3,2),(2,4)]]
.empty
.empty)
.empty)
(.node [(0,1),(3,2),(4,4)] [[(3,2),(4,4)]]
.empty
.empty))))
(.node [(0,2),(1,2),(1,2)] [[(1,2),(1,2),(6,2)],[(1,2),(1,2),(1,4)],[(1,2),(1,2),(1,2)],[(1,2),(1,2),(5,2)]]
(.node [(0,1),(5,2),(3,2)] [[(5,2),(3,2)],[(5,2),(3,2),(3,2)],[(5,2),(3,2),(4,4)],[(5,2),(3,2),(3,4)]]
(.node [(0,1),(4,2),(3,2)] [[(4,2),(3,2)],[(4,2),(3,2),(2,4)],[(4,2),(3,2),(3,2)],[(4,2),(3,2),(4,4)],[(4,2),(3,2),(3,4)]]
(.node [(0,1),(4,2),(2,4)] [[(4,2),(2,4)]]
(.node [(0,1),(3,4),(4,2)] [[(3,4),(4,2),(2,4)]]
.empty
.empty)
.empty)
(.node [(0,1),(5,2),(2,4)] [[(5,2),(2,4)]]
(.node [(0,1),(4,4)] [[(4,4)]]
.empty
.empty)
.empty))
(.node [(0,1),(7,4)] [[(7,4)]]
(.node [(0,1),(6,4)] [[(6,4)]]
(.node [(0,1),(6,2),(3,2)] [[(6,2),(3,2)],[(6,2),(3,2),(2,4)],[(6,2),(3,2),(3,2)],[(6,2),(3,2),(4,4)],[(6,2),(3,2),(3,4)]]
.empty
.empty)
.empty)
(.node [(0,2)] [[]]
.empty
.empty)))
(.node [(0,2),(1,4),(3,2)] [[(1,4),(3,2),(3,2)]]
(.node [(0,2),(1,2),(6,2)] [[(1,2),(6,2),(3,2)]]
(.node [(0,2),(1,2),(5,2)] [[(1,2),(5,2),(3,2)]]
(.node [(0,2),(1,2),(1,4)] [[(1,2),(1,4),(2,2)],[(1,2),(1,4),(3,2)]]
.empty
.empty)
.empty)
(.node [(0,2),(1,4),(2,2)] [[(1,4),(2,2),(3,2)]]
.empty
.empty))
(.node [(0,2),(2,4)] [[(2,4)]]
(.node [(0,2),(2,2),(3,2)] [[(2,2),(3,2)],[(2,2),(3,2),(2,4)],[(2,2),(3,2),(3,2)],[(2,2),(3,2),(4,4)],[(2,2),(3,2),(3,4)]]
(.node [(0,2),(1,4),(3,4)] [[(1,4),(3,4)]]
.empty
.empty)
.empty)
(.node [(0,2),(3,2)] [[(3,2)]]
.empty
.empty)))))
(.node [(0,4)] [[]]
(.node [(0,3)] [[]]
(.node [(0,2),(4,2),(2,4)] [[(4,2),(2,4)]]
(.node [(0,2),(3,2),(4,4)] [[(3,2),(4,4)]]
(.node [(0,2),(3,2),(3,4)] [[(3,2),(3,4),(4,2)]]
(.node [(0,2),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
.empty
.empty)
.empty)
(.node [(0,2),(3,4),(4,2)] [[(3,4),(4,2),(2,4)]]
(.node [(0,2),(3,4)] [[(3,4)]]
.empty
.empty)
.empty))
(.node [(0,2),(6,2),(3,2)] [[(6,2),(3,2)],[(6,2),(3,2),(2,4)],[(6,2),(3,2),(3,2)],[(6,2),(3,2),(4,4)],[(6,2),(3,2),(3,4)]]
(.node [(0,2),(5,2),(3,2)] [[(5,2),(3,2)],[(5,2),(3,2),(3,2)],[(5,2),(3,2),(4,4)],[(5,2),(3,2),(3,4)]]
(.node [(0,2),(4,4)] [[(4,4)]]
.empty
.empty)
.empty)
(.node [(0,2),(6,4)] [[(6,4)]]
.empty
.empty)))
(.node [(0,3),(2,4)] [[(2,4)]]
(.node [(0,3),(1,2),(5,2)] [[(1,2),(5,2),(3,2)]]
(.node [(0,3),(1,2),(1,4)] [[(1,2),(1,4),(2,2)],[(1,2),(1,4),(3,2)]]
(.node [(0,3),(1,2),(1,2)] [[(1,2),(1,2),(6,2)],[(1,2),(1,2),(1,4)],[(1,2),(1,2),(1,2)],[(1,2),(1,2),(5,2)]]
.empty
.empty)
.empty)
(.node [(0,3),(2,2),(3,2)] [[(2,2),(3,2)],[(2,2),(3,2),(2,4)],[(2,2),(3,2),(3,2)],[(2,2),(3,2),(4,4)],[(2,2),(3,2),(3,4)]]
(.node [(0,3),(1,4),(3,4)] [[(1,4),(3,4)]]
.empty
.empty)
.empty))
(.node [(0,3),(4,2),(2,4)] [[(4,2),(2,4)]]
(.node [(0,3),(3,4)] [[(3,4)]]
(.node [(0,3),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
.empty
.empty)
.empty)
(.node [(0,3),(6,4)] [[(6,4)]]
.empty
.empty))))
(.node [(1,2),(1,2),(6,2)] [[(1,2),(6,2),(3,2)]]
(.node [(0,5),(2,4)] [[(2,4)]]
(.node [(0,4),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
(.node [(0,4),(2,4)] [[(2,4)]]
(.node [(0,4),(2,2),(3,2)] [[(2,2),(3,2)],[(2,2),(3,2),(2,4)],[(2,2),(3,2),(3,2)],[(2,2),(3,2),(4,4)],[(2,2),(3,2),(3,4)]]
.empty
.empty)
.empty)
(.node [(0,4),(4,2),(2,4)] [[(4,2),(2,4)]]
(.node [(0,4),(3,4)] [[(3,4)]]
.empty
.empty)
.empty))
(.node [(1,2),(1,2),(1,4)] [[(1,2),(1,4),(2,2)],[(1,2),(1,4),(3,2)]]
(.node [(1,2),(1,2),(1,2)] [[(1,2),(1,2),(6,2)],[(1,2),(1,2),(1,4)],[(1,2),(1,2),(1,2)],[(1,2),(1,2),(5,2)]]
(.node [(1,2)] [[]]
.empty
.empty)
.empty)
(.node [(1,2),(1,2),(5,2)] [[(1,2),(5,2),(3,2)]]
.empty
.empty)))
(.node [(1,2),(2,4)] [[(2,4)]]
(.node [(1,2),(1,4),(3,4)] [[(1,4),(3,4)]]
(.node [(1,2),(1,4),(3,2)] [[(1,4),(3,2),(3,2)]]
(.node [(1,2),(1,4),(2,2)] [[(1,4),(2,2),(3,2)]]
.empty
.empty)
.empty)
(.node [(1,2),(2,2),(3,2)] [[(2,2),(3,2)],[(2,2),(3,2),(2,4)],[(2,2),(3,2),(3,2)],[(2,2),(3,2),(4,4)],[(2,2),(3,2),(3,4)]]
.empty
.empty))
(.node [(1,2),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
(.node [(1,2),(3,2),(2,4)] [[(3,2),(2,4)]]
(.node [(1,2),(3,2)] [[(3,2)]]
.empty
.empty)
.empty)
(.node [(1,2),(3,2),(3,4)] [[(3,2),(3,4),(4,2)]]
.empty
.empty))))))
(.node [(3,2),(3,2)] [[(3,2)]]
(.node [(2,2),(3,2)] [[(3,2)]]
(.node [(1,4),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
(.node [(1,2),(6,2),(3,2)] [[(6,2),(3,2)],[(6,2),(3,2),(2,4)],[(6,2),(3,2),(3,2)],[(6,2),(3,2),(4,4)],[(6,2),(3,2),(3,4)]]
(.node [(1,2),(4,2),(2,4)] [[(4,2),(2,4)]]
(.node [(1,2),(3,4),(4,2)] [[(3,4),(4,2),(2,4)]]
(.node [(1,2),(3,4)] [[(3,4)]]
.empty
.empty)
.empty)
(.node [(1,2),(5,2),(3,2)] [[(5,2),(3,2)],[(5,2),(3,2),(3,2)],[(5,2),(3,2),(4,4)],[(5,2),(3,2),(3,4)]]
(.node [(1,2),(4,4)] [[(4,4)]]
.empty
.empty)
.empty))
(.node [(1,4),(2,2),(3,2)] [[(2,2),(3,2)],[(2,2),(3,2),(2,4)],[(2,2),(3,2),(3,2)],[(2,2),(3,2),(4,4)],[(2,2),(3,2),(3,4)]]
(.node [(1,4)] [[]]
(.node [(1,2),(6,4)] [[(6,4)]]
.empty
.empty)
.empty)
(.node [(1,4),(2,4)] [[(2,4)]]
.empty
.empty)))
(.node [(2,2),(1,2),(5,2)] [[(1,2),(5,2),(3,2)]]
(.node [(2,2)] [[]]
(.node [(1,4),(4,2),(2,4)] [[(4,2),(2,4)]]
(.node [(1,4),(3,4)] [[(3,4)]]
.empty
.empty)
.empty)
(.node [(2,2),(1,2),(1,4)] [[(1,2),(1,4),(2,2)],[(1,2),(1,4),(3,2)]]
(.node [(2,2),(1,2),(1,2)] [[(1,2),(1,2),(6,2)],[(1,2),(1,2),(1,4)],[(1,2),(1,2),(1,2)],[(1,2),(1,2),(5,2)]]
.empty
.empty)
.empty))
(.node [(2,2),(1,4),(3,2)] [[(1,4),(3,2),(3,2)]]
(.node [(2,2),(1,4),(2,2)] [[(1,4),(2,2),(3,2)]]
(.node [(2,2),(1,2),(6,2)] [[(1,2),(6,2),(3,2)]]
.empty
.empty)
.empty)
(.node [(2,2),(2,4)] [[(2,4)]]
.empty
.empty))))
(.node [(2,4),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
(.node [(2,2),(4,4)] [[(4,4)]]
(.node [(2,2),(3,2),(3,4)] [[(3,2),(3,4),(4,2)]]
(.node [(2,2),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
(.node [(2,2),(3,2),(2,4)] [[(3,2),(2,4)]]
.empty
.empty)
.empty)
(.node [(2,2),(3,4),(4,2)] [[(3,4),(4,2),(2,4)]]
(.node [(2,2),(3,2),(4,4)] [[(3,2),(4,4)]]
.empty
.empty)
.empty))
(.node [(2,4)] [[]]
(.node [(2,2),(6,2),(3,2)] [[(6,2),(3,2)],[(6,2),(3,2),(2,4)],[(6,2),(3,2),(3,2)],[(6,2),(3,2),(4,4)],[(6,2),(3,2),(3,4)]]
(.node [(2,2),(5,2),(3,2)] [[(5,2),(3,2)],[(5,2),(3,2),(3,2)],[(5,2),(3,2),(4,4)],[(5,2),(3,2),(3,4)]]
.empty
.empty)
.empty)
(.node [(2,4),(2,2),(3,2)] [[(2,2),(3,2)],[(2,2),(3,2),(2,4)],[(2,2),(3,2),(3,2)],[(2,2),(3,2),(4,4)],[(2,2),(3,2),(3,4)]]
.empty
.empty)))
(.node [(3,2),(1,2),(1,4)] [[(1,2),(1,4),(2,2)],[(1,2),(1,4),(3,2)]]
(.node [(3,2)] [[]]
(.node [(2,4),(4,2),(2,4)] [[(4,2),(2,4)]]
(.node [(2,4),(3,4)] [[(3,4)]]
.empty
.empty)
.empty)
(.node [(3,2),(1,2),(1,2)] [[(1,2),(1,2),(6,2)],[(1,2),(1,2),(1,4)],[(1,2),(1,2),(1,2)],[(1,2),(1,2),(5,2)]]
.empty
.empty))
(.node [(3,2),(1,4),(2,2)] [[(1,4),(2,2),(3,2)]]
(.node [(3,2),(1,2),(6,2)] [[(1,2),(6,2),(3,2)]]
(.node [(3,2),(1,2),(5,2)] [[(1,2),(5,2),(3,2)]]
.empty
.empty)
.empty)
(.node [(3,2),(2,4)] [[(2,4)]]
.empty
.empty)))))
(.node [(5,2),(2,4)] [[(2,4)]]
(.node [(4,2)] [[]]
(.node [(3,2),(4,4)] [[(4,4)]]
(.node [(3,2),(3,2),(3,4)] [[(3,2),(3,4),(4,2)]]
(.node [(3,2),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
(.node [(3,2),(3,2),(2,4)] [[(3,2),(2,4)]]
.empty
.empty)
.empty)
(.node [(3,2),(3,4),(4,2)] [[(3,4),(4,2),(2,4)]]
(.node [(3,2),(3,2),(4,4)] [[(3,2),(4,4)]]
.empty
.empty)
.empty))
(.node [(3,4),(3,4)] [[(3,4)]]
(.node [(3,4)] [[]]
(.node [(3,2),(5,2),(3,2)] [[(5,2),(3,2)],[(5,2),(3,2),(3,2)],[(5,2),(3,2),(4,4)],[(5,2),(3,2),(3,4)]]
.empty
.empty)
.empty)
(.node [(3,4),(4,2),(2,4)] [[(4,2),(2,4)]]
.empty
.empty)))
(.node [(4,2),(3,2),(4,4)] [[(3,2),(4,4)]]
(.node [(4,2),(3,2),(2,4)] [[(3,2),(2,4)]]
(.node [(4,2),(3,2)] [[(3,2)]]
(.node [(4,2),(2,4)] [[(2,4)]]
.empty
.empty)
.empty)
(.node [(4,2),(3,2),(3,4)] [[(3,2),(3,4),(4,2)]]
(.node [(4,2),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
.empty
.empty)
.empty))
(.node [(4,4)] [[]]
(.node [(4,2),(4,4)] [[(4,4)]]
(.node [(4,2),(3,4),(4,2)] [[(3,4),(4,2),(2,4)]]
.empty
.empty)
.empty)
(.node [(4,4),(4,2),(2,4)] [[(4,2),(2,4)]]
.empty
.empty))))
(.node [(6,2),(3,2),(3,4)] [[(3,2),(3,4),(4,2)]]
(.node [(5,4)] [[]]
(.node [(5,2),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
(.node [(5,2),(3,2),(2,4)] [[(3,2),(2,4)]]
(.node [(5,2),(3,2)] [[(3,2)]]
.empty
.empty)
.empty)
(.node [(5,2),(3,2),(4,4)] [[(3,2),(4,4)]]
(.node [(5,2),(3,2),(3,4)] [[(3,2),(3,4),(4,2)]]
.empty
.empty)
.empty))
(.node [(6,2),(3,2),(2,4)] [[(3,2),(2,4)]]
(.node [(6,2),(3,2)] [[(3,2)]]
(.node [(6,2),(2,4)] [[(2,4)]]
.empty
.empty)
.empty)
(.node [(6,2),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
.empty
.empty)))
(.node [(7,2),(3,2),(3,2)] [[(3,2),(3,2)],[(3,2),(3,2),(2,4)],[(3,2),(3,2),(3,2)],[(3,2),(3,2),(4,4)],[(3,2),(3,2),(3,4)]]
(.node [(7,2),(3,2)] [[(3,2)]]
(.node [(6,4)] [[]]
(.node [(6,2),(3,2),(4,4)] [[(3,2),(4,4)]]
.empty
.empty)
.empty)
(.node [(7,2),(3,2),(2,4)] [[(3,2),(2,4)]]
.empty
.empty))
(.node [(7,4)] [[]]
(.node [(7,2),(3,2),(4,4)] [[(3,2),(4,4)]]
(.node [(7,2),(3,2),(3,4)] [[(3,2),(3,4),(4,2)]]
.empty
.empty)
.empty)
(.node [(8,4)] [[]]
.empty
.empty)))))))
  plans := (.node (7,[5],[(4,2)]) ⟨8,1,2,[6],[(3,2)],1⟩
(.node (5,[2],[(0,3)]) ⟨11,1,2,[1],[(0,4)],1⟩
(.node (2,[5],[(1,4)]) ⟨4,1,2,[6],[(0,4)],1⟩
(.node (1,[1],[(1,4),(3,2)]) ⟨6,1,2,[2],[(0,4),(3,2)],1⟩
(.node (0,[4],[(2,2),(3,2)]) ⟨2,1,2,[5],[(1,2),(3,2)],1⟩
(.node (0,[2],[(2,2),(3,4)]) ⟨2,1,2,[3],[(1,2),(3,4)],1⟩
(.node (0,[2],[(2,2)]) ⟨2,1,2,[3],[(1,2)],1⟩
(.node (0,[2],[]) ⟨2,1,2,[3],[],1⟩
(.node (0,[],[]) ⟨2,1,2,[1],[],1⟩
.empty
.empty)
(.node (0,[2],[(1,4)]) ⟨2,1,2,[3],[(0,4)],1⟩
.empty
.empty))
(.node (0,[2],[(2,2),(3,2)]) ⟨2,1,2,[3],[(1,2),(3,2)],1⟩
(.node (0,[2],[(2,2),(2,4)]) ⟨2,1,2,[3],[(1,2),(2,4)],1⟩
.empty
.empty)
.empty))
(.node (0,[2],[(3,4)]) ⟨2,1,2,[3],[(2,4)],1⟩
(.node (0,[2],[(2,4),(4,2)]) ⟨2,1,2,[3],[(1,4),(4,2)],1⟩
(.node (0,[2],[(2,2),(4,4)]) ⟨2,1,2,[3],[(1,2),(4,4)],1⟩
.empty
.empty)
.empty)
(.node (0,[4],[(1,2),(3,2)]) ⟨2,1,2,[5],[(0,2),(3,2)],1⟩
(.node (0,[4],[]) ⟨2,1,2,[5],[],1⟩
.empty
.empty)
.empty)))
(.node (1,[1],[(0,2),(3,4)]) ⟨7,1,2,[2],[(0,1),(3,4)],1⟩
(.node (1,[1],[(0,2)]) ⟨7,1,2,[2],[(0,1)],1⟩
(.node (0,[5],[(1,4)]) ⟨2,1,2,[6],[(0,4)],1⟩
(.node (0,[4],[(2,4)]) ⟨2,1,2,[5],[(1,4)],1⟩
.empty
.empty)
.empty)
(.node (1,[1],[(0,2),(3,2)]) ⟨7,1,2,[2],[(0,1),(3,2)],1⟩
(.node (1,[1],[(0,2),(2,2)]) ⟨7,1,2,[2],[(0,1),(2,2)],1⟩
.empty
.empty)
.empty))
(.node (1,[1],[(1,2),(5,2)]) ⟨6,1,2,[2],[(0,2),(5,2)],1⟩
(.node (1,[1],[(1,2),(1,4)]) ⟨6,1,2,[2],[(0,2),(1,4)],1⟩
(.node (1,[1],[(1,2),(1,2)]) ⟨6,1,2,[2],[(0,2),(1,2)],1⟩
.empty
.empty)
.empty)
(.node (1,[1],[(1,4),(2,2)]) ⟨6,1,2,[2],[(0,4),(2,2)],1⟩
(.node (1,[1],[(1,2),(6,2)]) ⟨6,1,2,[2],[(0,2),(6,2)],1⟩
.empty
.empty)
.empty))))
(.node (2,[3],[]) ⟨4,1,2,[4],[],1⟩
(.node (1,[2],[(1,2),(1,2)]) ⟨6,1,2,[3],[(0,2),(1,2)],1⟩
(.node (1,[2],[(0,1)]) ⟨7,1,2,[3],[],1⟩
(.node (1,[1],[(6,2),(3,2)]) ⟨6,1,2,[2],[(5,2),(3,2)],1⟩
(.node (1,[1],[(5,2),(3,2)]) ⟨6,1,2,[2],[(4,2),(3,2)],1⟩
.empty
.empty)
(.node (1,[2],[]) ⟨6,1,2,[3],[],1⟩
.empty
.empty))
(.node (1,[2],[(0,2),(2,4)]) ⟨7,1,2,[3],[(0,1),(2,4)],1⟩
(.node (1,[2],[(0,1),(4,2)]) ⟨7,1,2,[3],[(4,2)],1⟩
.empty
.empty)
.empty))
(.node (1,[2],[(1,4),(3,4)]) ⟨6,1,2,[3],[(0,4),(3,4)],1⟩
(.node (1,[2],[(1,2),(5,2)]) ⟨6,1,2,[3],[(0,2),(5,2)],1⟩
(.node (1,[2],[(1,2),(1,4)]) ⟨6,1,2,[3],[(0,2),(1,4)],1⟩
.empty
.empty)
.empty)
(.node (2,[1],[]) ⟨4,1,2,[2],[],1⟩
(.node (1,[2],[(6,4)]) ⟨6,1,2,[3],[(5,4)],1⟩
.empty
.empty)
.empty)))
(.node (2,[3],[(1,2),(4,4)]) ⟨4,1,2,[4],[(0,2),(4,4)],1⟩
(.node (2,[3],[(1,2),(2,4)]) ⟨4,1,2,[4],[(0,2),(2,4)],1⟩
(.node (2,[3],[(1,2)]) ⟨4,1,2,[4],[(0,2)],1⟩
(.node (2,[3],[(0,4)]) ⟨5,1,2,[4],[(0,3)],1⟩
.empty
.empty)
.empty)
(.node (2,[3],[(1,2),(3,4)]) ⟨4,1,2,[4],[(0,2),(3,4)],1⟩
(.node (2,[3],[(1,2),(3,2)]) ⟨4,1,2,[4],[(0,2),(3,2)],1⟩
.empty
.empty)
.empty))
(.node (2,[5],[]) ⟨4,1,2,[6],[],1⟩
(.node (2,[3],[(2,4)]) ⟨4,1,2,[4],[(1,4)],1⟩
(.node (2,[3],[(1,4),(4,2)]) ⟨4,1,2,[4],[(0,4),(4,2)],1⟩
.empty
.empty)
.empty)
(.node (2,[5],[(1,2),(3,2)]) ⟨4,1,2,[6],[(0,2),(3,2)],1⟩
(.node (2,[5],[(0,2),(3,2)]) ⟨5,1,2,[6],[(0,1),(3,2)],1⟩
.empty
.empty)
.empty)))))
(.node (4,[4],[(0,4),(4,2)]) ⟨7,1,2,[0,4],[(0,3),(4,2)],1⟩
(.node (4,[2],[(0,1),(4,2)]) ⟨7,1,2,[0,2],[(4,2)],1⟩
(.node (4,[],[(0,3),(1,4)]) ⟨7,1,2,[],[(0,2),(1,4)],1⟩
(.node (4,[],[(0,1),(2,4)]) ⟨7,1,2,[],[(2,4)],1⟩
(.node (4,[],[(0,1),(1,2)]) ⟨7,1,2,[],[(1,2)],1⟩
(.node (2,[6],[(0,4)]) ⟨5,1,2,[7],[(0,3)],1⟩
.empty
.empty)
(.node (4,[],[(0,1),(2,2)]) ⟨7,1,2,[],[(2,2)],1⟩
.empty
.empty))
(.node (4,[],[(0,3),(1,2)]) ⟨7,1,2,[],[(0,2),(1,2)],1⟩
(.node (4,[],[(0,1),(7,4)]) ⟨7,1,2,[],[(7,4)],1⟩
.empty
.empty)
.empty))
(.node (4,[0],[(0,1)]) ⟨7,1,2,[0,0],[],1⟩
(.node (4,[],[(0,5),(2,4)]) ⟨7,1,2,[],[(0,4),(2,4)],1⟩
(.node (4,[],[(0,3),(6,4)]) ⟨7,1,2,[],[(0,2),(6,4)],1⟩
.empty
.empty)
.empty)
(.node (4,[2],[(0,1),(3,2)]) ⟨7,1,2,[0,2],[(3,2)],1⟩
(.node (4,[2],[]) ⟨6,1,2,[0,2],[],1⟩
.empty
.empty)
.empty)))
(.node (4,[4],[(0,2)]) ⟨7,1,2,[0,4],[(0,1)],1⟩
(.node (4,[3],[(0,1),(4,4)]) ⟨7,1,2,[0,3],[(4,4)],1⟩
(.node (4,[3],[(0,1)]) ⟨7,1,2,[0,3],[],1⟩
(.node (4,[2],[(0,3)]) ⟨7,1,2,[0,2],[(0,2)],1⟩
.empty
.empty)
.empty)
(.node (4,[4],[(0,1),(5,2)]) ⟨7,1,2,[0,4],[(5,2)],1⟩
(.node (4,[4],[]) ⟨6,1,2,[0,4],[],1⟩
.empty
.empty)
.empty))
(.node (4,[4],[(0,2),(3,4)]) ⟨7,1,2,[0,4],[(0,1),(3,4)],1⟩
(.node (4,[4],[(0,2),(3,2)]) ⟨7,1,2,[0,4],[(0,1),(3,2)],1⟩
(.node (4,[4],[(0,2),(2,4)]) ⟨7,1,2,[0,4],[(0,1),(2,4)],1⟩
.empty
.empty)
.empty)
(.node (4,[4],[(0,3)]) ⟨7,1,2,[0,4],[(0,2)],1⟩
(.node (4,[4],[(0,2),(4,4)]) ⟨7,1,2,[0,4],[(0,1),(4,4)],1⟩
.empty
.empty)
.empty))))
(.node (5,[0],[(0,1),(6,4)]) ⟨10,1,2,[],[(0,2),(6,4)],1⟩
(.node (5,[0],[(0,1),(1,2)]) ⟨10,1,2,[],[(0,2),(1,2)],1⟩
(.node (4,[6],[(0,3)]) ⟨7,1,2,[0,6],[(0,2)],1⟩
(.node (4,[6],[]) ⟨6,1,2,[0,6],[],1⟩
(.node (4,[4],[(1,4)]) ⟨6,1,2,[0,4],[(0,4)],1⟩
.empty
.empty)
(.node (4,[6],[(0,2),(3,2)]) ⟨7,1,2,[0,6],[(0,1),(3,2)],1⟩
.empty
.empty))
(.node (5,[0],[(0,1)]) ⟨10,1,2,[],[(0,2)],1⟩
(.node (4,[6],[(0,4)]) ⟨7,1,2,[0,6],[(0,3)],1⟩
.empty
.empty)
.empty))
(.node (5,[0],[(0,1),(3,2)]) ⟨10,1,2,[],[(0,2),(3,2)],1⟩
(.node (5,[0],[(0,1),(2,2)]) ⟨10,1,2,[],[(0,2),(2,2)],1⟩
(.node (5,[0],[(0,1),(1,4)]) ⟨10,1,2,[],[(0,2),(1,4)],1⟩
.empty
.empty)
.empty)
(.node (5,[0],[(0,1),(4,2)]) ⟨10,1,2,[],[(0,2),(4,2)],1⟩
(.node (5,[0],[(0,1),(3,4)]) ⟨10,1,2,[],[(0,2),(3,4)],1⟩
.empty
.empty)
.empty)))
(.node (5,[1],[(0,1),(6,2)]) ⟨11,1,2,[0],[(0,2),(6,2)],1⟩
(.node (5,[1],[(0,1),(1,4)]) ⟨11,1,2,[0],[(0,2),(1,4)],1⟩
(.node (5,[1],[(0,1),(1,2)]) ⟨11,1,2,[0],[(0,2),(1,2)],1⟩
(.node (5,[0],[(0,3),(2,4)]) ⟨10,1,2,[],[(0,4),(2,4)],1⟩
.empty
.empty)
.empty)
(.node (5,[1],[(0,1),(5,2)]) ⟨11,1,2,[0],[(0,2),(5,2)],1⟩
(.node (5,[1],[(0,1),(2,4)]) ⟨11,1,2,[0],[(0,2),(2,4)],1⟩
.empty
.empty)
.empty))
(.node (5,[2],[(0,1),(1,2)]) ⟨11,1,2,[1],[(0,2),(1,2)],1⟩
(.node (5,[1],[(0,3),(3,2)]) ⟨11,1,2,[0],[(0,4),(3,2)],1⟩
(.node (5,[1],[(0,3),(2,2)]) ⟨11,1,2,[0],[(0,4),(2,2)],1⟩
.empty
.empty)
.empty)
(.node (5,[2],[(0,1),(5,2)]) ⟨11,1,2,[1],[(0,2),(5,2)],1⟩
(.node (5,[2],[(0,1),(1,4)]) ⟨11,1,2,[1],[(0,2),(1,4)],1⟩
.empty
.empty)
.empty))))))
(.node (7,[],[(2,2),(5,2)]) ⟨8,1,2,[1],[(1,2),(5,2)],1⟩
(.node (6,[2],[(0,2),(1,2)]) ⟨9,1,2,[0,2],[(0,1),(1,2)],1⟩
(.node (6,[],[(1,2),(1,2)]) ⟨8,1,2,[],[(0,2),(1,2)],1⟩
(.node (5,[3],[(0,3),(4,2)]) ⟨11,1,2,[2],[(0,4),(4,2)],1⟩
(.node (5,[3],[(0,1),(3,2)]) ⟨11,1,2,[2],[(0,2),(3,2)],1⟩
(.node (5,[3],[(0,1)]) ⟨11,1,2,[2],[(0,2)],1⟩
(.node (5,[2],[(0,3),(3,4)]) ⟨11,1,2,[1],[(0,4),(3,4)],1⟩
.empty
.empty)
(.node (5,[3],[(0,1),(2,4)]) ⟨11,1,2,[2],[(0,2),(2,4)],1⟩
.empty
.empty))
(.node (5,[3],[(0,1),(4,4)]) ⟨11,1,2,[2],[(0,2),(4,4)],1⟩
(.node (5,[3],[(0,1),(3,4)]) ⟨11,1,2,[2],[(0,2),(3,4)],1⟩
.empty
.empty)
.empty))
(.node (5,[5],[(0,1),(3,2)]) ⟨11,1,2,[4],[(0,2),(3,2)],1⟩
(.node (5,[5],[(0,1),(2,4)]) ⟨11,1,2,[4],[(0,2),(2,4)],1⟩
(.node (5,[4],[(0,3)]) ⟨11,1,2,[3],[(0,4)],1⟩
.empty
.empty)
.empty)
(.node (5,[7],[(0,3)]) ⟨11,1,2,[6],[(0,4)],1⟩
(.node (5,[6],[(0,1),(3,2)]) ⟨11,1,2,[5],[(0,2),(3,2)],1⟩
.empty
.empty)
.empty)))
(.node (6,[],[(3,2),(1,4)]) ⟨8,1,2,[],[(2,2),(1,4)],1⟩
(.node (6,[],[(1,4),(2,4)]) ⟨8,1,2,[],[(0,4),(2,4)],1⟩
(.node (6,[],[(1,2),(6,4)]) ⟨8,1,2,[],[(0,2),(6,4)],1⟩
(.node (6,[],[(1,2),(1,4)]) ⟨8,1,2,[],[(0,2),(1,4)],1⟩
.empty
.empty)
.empty)
(.node (6,[],[(3,2),(1,2)]) ⟨8,1,2,[],[(2,2),(1,2)],1⟩
(.node (6,[],[(2,2),(2,4)]) ⟨8,1,2,[],[(1,2),(2,4)],1⟩
.empty
.empty)
.empty))
(.node (6,[],[(8,4)]) ⟨8,1,2,[],[(7,4)],1⟩
(.node (6,[],[(3,4),(3,4)]) ⟨8,1,2,[],[(2,4),(3,4)],1⟩
(.node (6,[],[(3,2),(5,2)]) ⟨8,1,2,[],[(2,2),(5,2)],1⟩
.empty
.empty)
.empty)
(.node (6,[0],[(0,4)]) ⟨9,1,2,[0,0],[(0,3)],1⟩
(.node (6,[0],[]) ⟨8,1,2,[0,0],[],1⟩
.empty
.empty)
.empty))))
(.node (6,[3],[(0,4),(3,4)]) ⟨9,1,2,[0,3],[(0,3),(3,4)],1⟩
(.node (6,[2],[(4,2),(3,2)]) ⟨8,1,2,[0,2],[(3,2),(3,2)],1⟩
(.node (6,[2],[(0,4),(2,2)]) ⟨9,1,2,[0,2],[(0,3),(2,2)],1⟩
(.node (6,[2],[(0,2),(5,2)]) ⟨9,1,2,[0,2],[(0,1),(5,2)],1⟩
(.node (6,[2],[(0,2),(1,4)]) ⟨9,1,2,[0,2],[(0,1),(1,4)],1⟩
.empty
.empty)
(.node (6,[2],[(0,2),(6,2)]) ⟨9,1,2,[0,2],[(0,1),(6,2)],1⟩
.empty
.empty))
(.node (6,[2],[(1,2)]) ⟨8,1,2,[0,2],[(0,2)],1⟩
(.node (6,[2],[(0,4),(3,2)]) ⟨9,1,2,[0,2],[(0,3),(3,2)],1⟩
.empty
.empty)
.empty))
(.node (6,[3],[(0,2),(1,2)]) ⟨9,1,2,[0,3],[(0,1),(1,2)],1⟩
(.node (6,[3],[]) ⟨8,1,2,[0,3],[],1⟩
(.node (6,[2],[(5,2),(3,2)]) ⟨8,1,2,[0,2],[(4,2),(3,2)],1⟩
.empty
.empty)
.empty)
(.node (6,[3],[(0,2),(5,2)]) ⟨9,1,2,[0,3],[(0,1),(5,2)],1⟩
(.node (6,[3],[(0,2),(1,4)]) ⟨9,1,2,[0,3],[(0,1),(1,4)],1⟩
.empty
.empty)
.empty)))
(.node (7,[],[(0,2),(1,4)]) ⟨9,1,2,[1],[(0,1),(1,4)],1⟩
(.node (6,[4],[(6,2),(2,4)]) ⟨8,1,2,[0,4],[(5,2),(2,4)],1⟩
(.node (6,[4],[(1,2)]) ⟨8,1,2,[0,4],[(0,2)],1⟩
(.node (6,[3],[(5,4)]) ⟨8,1,2,[0,3],[(4,4)],1⟩
.empty
.empty)
.empty)
(.node (7,[],[(0,2),(1,2)]) ⟨9,1,2,[1],[(0,1),(1,2)],1⟩
(.node (6,[6],[(1,2)]) ⟨8,1,2,[0,6],[(0,2)],1⟩
.empty
.empty)
.empty))
(.node (7,[],[(1,2),(2,4)]) ⟨8,1,2,[1],[(0,2),(2,4)],1⟩
(.node (7,[],[(0,4),(2,4)]) ⟨9,1,2,[1],[(0,3),(2,4)],1⟩
(.node (7,[],[(0,2),(6,4)]) ⟨9,1,2,[1],[(0,1),(6,4)],1⟩
.empty
.empty)
.empty)
(.node (7,[],[(2,2),(1,4)]) ⟨8,1,2,[1],[(1,2),(1,4)],1⟩
(.node (7,[],[(2,2),(1,2)]) ⟨8,1,2,[1],[(1,2),(1,2)],1⟩
.empty
.empty)
.empty)))))
(.node (7,[1],[(6,2),(3,2)]) ⟨8,1,2,[2],[(5,2),(3,2)],1⟩
(.node (7,[0],[(4,2),(3,2)]) ⟨8,1,2,[1],[(3,2),(3,2)],1⟩
(.node (7,[0],[(0,1),(3,4)]) ⟨9,1,2,[1],[(3,4)],1⟩
(.node (7,[0],[(0,1)]) ⟨9,1,2,[1],[],1⟩
(.node (7,[],[(7,4)]) ⟨8,1,2,[1],[(6,4)],1⟩
(.node (7,[],[(2,4),(3,4)]) ⟨8,1,2,[1],[(1,4),(3,4)],1⟩
.empty
.empty)
(.node (7,[0],[]) ⟨8,1,2,[1],[],1⟩
.empty
.empty))
(.node (7,[0],[(0,1),(3,2)]) ⟨9,1,2,[1],[(3,2)],1⟩
(.node (7,[0],[(0,1),(2,4)]) ⟨9,1,2,[1],[(2,4)],1⟩
.empty
.empty)
.empty))
(.node (7,[0],[(0,3)]) ⟨9,1,2,[1],[(0,2)],1⟩
(.node (7,[0],[(0,2)]) ⟨9,1,2,[1],[(0,1)],1⟩
(.node (7,[0],[(0,1),(4,4)]) ⟨9,1,2,[1],[(4,4)],1⟩
.empty
.empty)
.empty)
(.node (7,[0],[(3,2),(3,2)]) ⟨8,1,2,[1],[(2,2),(3,2)],1⟩
(.node (7,[0],[(0,3),(4,2)]) ⟨9,1,2,[1],[(0,2),(4,2)],1⟩
.empty
.empty)
.empty)))
(.node (7,[1],[(2,2),(1,4)]) ⟨8,1,2,[2],[(1,2),(1,4)],1⟩
(.node (7,[1],[(1,2),(2,2)]) ⟨8,1,2,[2],[(0,2),(2,2)],1⟩
(.node (7,[0],[(5,2),(2,4)]) ⟨8,1,2,[1],[(4,2),(2,4)],1⟩
(.node (7,[0],[(4,4)]) ⟨8,1,2,[1],[(3,4)],1⟩
.empty
.empty)
.empty)
(.node (7,[1],[(2,2),(1,2)]) ⟨8,1,2,[2],[(1,2),(1,2)],1⟩
(.node (7,[1],[(1,2),(3,2)]) ⟨8,1,2,[2],[(0,2),(3,2)],1⟩
.empty
.empty)
.empty))
(.node (7,[1],[(2,4),(2,2)]) ⟨8,1,2,[2],[(1,4),(2,2)],1⟩
(.node (7,[1],[(2,2),(6,2)]) ⟨8,1,2,[2],[(1,2),(6,2)],1⟩
(.node (7,[1],[(2,2),(5,2)]) ⟨8,1,2,[2],[(1,2),(5,2)],1⟩
.empty
.empty)
.empty)
(.node (7,[1],[(3,4)]) ⟨8,1,2,[2],[(2,4)],1⟩
(.node (7,[1],[(2,4),(3,2)]) ⟨8,1,2,[2],[(1,4),(3,2)],1⟩
.empty
.empty)
.empty))))
(.node (7,[2],[(6,2),(3,2)]) ⟨8,1,2,[3],[(5,2),(3,2)],1⟩
(.node (7,[2],[(1,2),(3,4)]) ⟨8,1,2,[3],[(0,2),(3,4)],1⟩
(.node (7,[2],[(0,1),(3,2)]) ⟨9,1,2,[3],[(3,2)],1⟩
(.node (7,[2],[(0,1)]) ⟨9,1,2,[3],[],1⟩
(.node (7,[1],[(7,2),(3,2)]) ⟨8,1,2,[2],[(6,2),(3,2)],1⟩
.empty
.empty)
(.node (7,[2],[(0,1),(2,2)]) ⟨9,1,2,[3],[(2,2)],1⟩
.empty
.empty))
(.node (7,[2],[(1,2)]) ⟨8,1,2,[3],[(0,2)],1⟩
(.node (7,[2],[(0,1),(3,4)]) ⟨9,1,2,[3],[(3,4)],1⟩
.empty
.empty)
.empty))
(.node (7,[2],[(2,2),(5,2)]) ⟨8,1,2,[3],[(1,2),(5,2)],1⟩
(.node (7,[2],[(2,2),(1,4)]) ⟨8,1,2,[3],[(1,2),(1,4)],1⟩
(.node (7,[2],[(2,2),(1,2)]) ⟨8,1,2,[3],[(1,2),(1,2)],1⟩
.empty
.empty)
.empty)
(.node (7,[2],[(2,4),(2,2)]) ⟨8,1,2,[3],[(1,4),(2,2)],1⟩
(.node (7,[2],[(2,2),(6,2)]) ⟨8,1,2,[3],[(1,2),(6,2)],1⟩
.empty
.empty)
.empty)))
(.node (7,[3],[(4,2),(3,2)]) ⟨8,1,2,[4],[(3,2),(3,2)],1⟩
(.node (7,[3],[(1,2),(4,2)]) ⟨8,1,2,[4],[(0,2),(4,2)],1⟩
(.node (7,[3],[(0,1),(2,4)]) ⟨9,1,2,[4],[(2,4)],1⟩
(.node (7,[3],[]) ⟨8,1,2,[4],[],1⟩
.empty
.empty)
.empty)
(.node (7,[3],[(4,2),(2,4)]) ⟨8,1,2,[4],[(3,2),(2,4)],1⟩
(.node (7,[3],[(3,4)]) ⟨8,1,2,[4],[(2,4)],1⟩
.empty
.empty)
.empty))
(.node (7,[3],[(4,4),(4,2)]) ⟨8,1,2,[4],[(3,4),(4,2)],1⟩
(.node (7,[3],[(4,2),(4,4)]) ⟨8,1,2,[4],[(3,2),(4,4)],1⟩
(.node (7,[3],[(4,2),(3,4)]) ⟨8,1,2,[4],[(3,2),(3,4)],1⟩
.empty
.empty)
.empty)
(.node (7,[5],[(3,4)]) ⟨8,1,2,[6],[(2,4)],1⟩
(.node (7,[3],[(5,4)]) ⟨8,1,2,[4],[(4,4)],1⟩
.empty
.empty)
.empty)))))))
(.node (10,[],[(2,2),(5,2)]) ⟨6,1,2,[],[(3,2),(5,2)],1⟩
(.node (8,[4],[]) ⟨5,1,2,[3],[(0,1)],1⟩
(.node (8,[1],[(1,4),(3,4)]) ⟨5,1,2,[0],[(0,1),(1,4),(3,4)],1⟩
(.node (8,[],[(7,4)]) ⟨4,1,2,[],[(0,1),(7,4)],1⟩
(.node (8,[],[(0,4),(2,4)]) ⟨4,1,2,[],[(0,5),(2,4)],1⟩
(.node (8,[],[(0,2),(1,2)]) ⟨4,1,2,[],[(0,3),(1,2)],1⟩
(.node (7,[5],[(4,2),(3,4)]) ⟨8,1,2,[6],[(3,2),(3,4)],1⟩
(.node (7,[5],[(4,2),(3,2)]) ⟨8,1,2,[6],[(3,2),(3,2)],1⟩
.empty
.empty)
(.node (7,[5],[(4,2),(4,4)]) ⟨8,1,2,[6],[(3,2),(4,4)],1⟩
.empty
.empty))
(.node (8,[],[(0,2),(6,4)]) ⟨4,1,2,[],[(0,3),(6,4)],1⟩
(.node (8,[],[(0,2),(1,4)]) ⟨4,1,2,[],[(0,3),(1,4)],1⟩
.empty
.empty)
.empty))
(.node (8,[],[(2,2),(1,4)]) ⟨4,1,2,[],[(0,1),(2,2),(1,4)],1⟩
(.node (8,[],[(2,2),(1,2)]) ⟨4,1,2,[],[(0,1),(2,2),(1,2)],1⟩
(.node (8,[],[(1,2),(2,4)]) ⟨4,1,2,[],[(0,1),(1,2),(2,4)],1⟩
.empty
.empty)
.empty)
(.node (8,[],[(2,4),(3,4)]) ⟨4,1,2,[],[(0,1),(2,4),(3,4)],1⟩
(.node (8,[],[(2,2),(5,2)]) ⟨4,1,2,[],[(0,1),(2,2),(5,2)],1⟩
.empty
.empty)
.empty)))
(.node (8,[0],[(5,2),(2,4)]) ⟨4,1,2,[],[(0,1),(5,2),(2,4)],1⟩
(.node (8,[0],[(3,2),(3,2)]) ⟨4,1,2,[],[(0,1),(3,2),(3,2)],1⟩
(.node (8,[0],[(0,2)]) ⟨4,1,2,[],[(0,3)],1⟩
(.node (8,[0],[]) ⟨4,1,2,[],[(0,1)],1⟩
.empty
.empty)
.empty)
(.node (8,[0],[(4,4)]) ⟨4,1,2,[],[(0,1),(4,4)],1⟩
(.node (8,[0],[(4,2),(3,2)]) ⟨4,1,2,[],[(0,1),(4,2),(3,2)],1⟩
.empty
.empty)
.empty))
(.node (8,[1],[(1,2),(1,2)]) ⟨5,1,2,[0],[(0,1),(1,2),(1,2)],1⟩
(.node (8,[1],[(0,2),(2,4)]) ⟨5,1,2,[0],[(0,3),(2,4)],1⟩
(.node (8,[1],[]) ⟨5,1,2,[0],[(0,1)],1⟩
.empty
.empty)
.empty)
(.node (8,[1],[(1,2),(5,2)]) ⟨5,1,2,[0],[(0,1),(1,2),(5,2)],1⟩
(.node (8,[1],[(1,2),(1,4)]) ⟨5,1,2,[0],[(0,1),(1,2),(1,4)],1⟩
.empty
.empty)
.empty))))
(.node (8,[2],[(1,4),(3,2)]) ⟨5,1,2,[1],[(0,1),(1,4),(3,2)],1⟩
(.node (8,[2],[(0,2),(3,2)]) ⟨5,1,2,[1],[(0,3),(3,2)],1⟩
(.node (8,[1],[(4,2),(2,4)]) ⟨5,1,2,[0],[(0,1),(4,2),(2,4)],1⟩
(.node (8,[1],[(3,2),(3,2)]) ⟨5,1,2,[0],[(0,1),(3,2),(3,2)],1⟩
(.node (8,[1],[(2,2),(3,2)]) ⟨5,1,2,[0],[(0,1),(2,2),(3,2)],1⟩
.empty
.empty)
(.node (8,[1],[(3,4)]) ⟨5,1,2,[0],[(0,1),(3,4)],1⟩
.empty
.empty))
(.node (8,[2],[(0,2),(2,2)]) ⟨5,1,2,[1],[(0,3),(2,2)],1⟩
(.node (8,[1],[(6,4)]) ⟨5,1,2,[0],[(0,1),(6,4)],1⟩
.empty
.empty)
.empty))
(.node (8,[2],[(1,2),(5,2)]) ⟨5,1,2,[1],[(0,1),(1,2),(5,2)],1⟩
(.node (8,[2],[(1,2),(1,4)]) ⟨5,1,2,[1],[(0,1),(1,2),(1,4)],1⟩
(.node (8,[2],[(1,2),(1,2)]) ⟨5,1,2,[1],[(0,1),(1,2),(1,2)],1⟩
.empty
.empty)
.empty)
(.node (8,[2],[(1,4),(2,2)]) ⟨5,1,2,[1],[(0,1),(1,4),(2,2)],1⟩
(.node (8,[2],[(1,2),(6,2)]) ⟨5,1,2,[1],[(0,1),(1,2),(6,2)],1⟩
.empty
.empty)
.empty)))
(.node (8,[3],[(1,2),(1,2)]) ⟨5,1,2,[2],[(0,1),(1,2),(1,2)],1⟩
(.node (8,[2],[(6,2),(3,2)]) ⟨5,1,2,[1],[(0,1),(6,2),(3,2)],1⟩
(.node (8,[2],[(5,2),(3,2)]) ⟨5,1,2,[1],[(0,1),(5,2),(3,2)],1⟩
(.node (8,[2],[(2,4)]) ⟨5,1,2,[1],[(0,1),(2,4)],1⟩
.empty
.empty)
.empty)
(.node (8,[3],[(0,2),(3,4)]) ⟨5,1,2,[2],[(0,3),(3,4)],1⟩
(.node (8,[3],[(0,2)]) ⟨5,1,2,[2],[(0,3)],1⟩
.empty
.empty)
.empty))
(.node (8,[3],[(1,2),(6,2)]) ⟨5,1,2,[2],[(0,1),(1,2),(6,2)],1⟩
(.node (8,[3],[(1,2),(5,2)]) ⟨5,1,2,[2],[(0,1),(1,2),(5,2)],1⟩
(.node (8,[3],[(1,2),(1,4)]) ⟨5,1,2,[2],[(0,1),(1,2),(1,4)],1⟩
.empty
.empty)
.empty)
(.node (8,[3],[(5,2),(3,2)]) ⟨5,1,2,[2],[(0,1),(5,2),(3,2)],1⟩
(.node (8,[3],[(1,4),(2,2)]) ⟨5,1,2,[2],[(0,1),(1,4),(2,2)],1⟩
.empty
.empty)
.empty)))))
(.node (9,[1],[(0,1),(1,4)]) ⟨1,1,2,[2],[(1,4)],1⟩
(.node (8,[6],[(3,2),(4,4)]) ⟨5,1,2,[5],[(0,1),(3,2),(4,4)],1⟩
(.node (8,[4],[(3,4),(4,2)]) ⟨5,1,2,[3],[(0,1),(3,4),(4,2)],1⟩
(.node (8,[4],[(3,2),(3,2)]) ⟨5,1,2,[3],[(0,1),(3,2),(3,2)],1⟩
(.node (8,[4],[(2,4)]) ⟨5,1,2,[3],[(0,1),(2,4)],1⟩
(.node (8,[4],[(0,2),(4,2)]) ⟨5,1,2,[3],[(0,3),(4,2)],1⟩
.empty
.empty)
(.node (8,[4],[(3,2),(2,4)]) ⟨5,1,2,[3],[(0,1),(3,2),(2,4)],1⟩
.empty
.empty))
(.node (8,[4],[(3,2),(4,4)]) ⟨5,1,2,[3],[(0,1),(3,2),(4,4)],1⟩
(.node (8,[4],[(3,2),(3,4)]) ⟨5,1,2,[3],[(0,1),(3,2),(3,4)],1⟩
.empty
.empty)
.empty))
(.node (8,[6],[(3,2)]) ⟨5,1,2,[5],[(0,1),(3,2)],1⟩
(.node (8,[6],[(2,4)]) ⟨5,1,2,[5],[(0,1),(2,4)],1⟩
(.node (8,[4],[(4,4)]) ⟨5,1,2,[3],[(0,1),(4,4)],1⟩
.empty
.empty)
.empty)
(.node (8,[6],[(3,2),(3,4)]) ⟨5,1,2,[5],[(0,1),(3,2),(3,4)],1⟩
(.node (8,[6],[(3,2),(3,2)]) ⟨5,1,2,[5],[(0,1),(3,2),(3,2)],1⟩
.empty
.empty)
.empty)))
(.node (9,[0],[(0,3),(2,2)]) ⟨1,1,2,[1],[(0,2),(2,2)],1⟩
(.node (9,[0],[(0,1),(5,2)]) ⟨1,1,2,[1],[(5,2)],1⟩
(.node (9,[0],[(0,1),(1,4)]) ⟨1,1,2,[1],[(1,4)],1⟩
(.node (9,[0],[(0,1),(1,2)]) ⟨1,1,2,[1],[(1,2)],1⟩
.empty
.empty)
.empty)
(.node (9,[0],[(0,3)]) ⟨1,1,2,[1],[(0,2)],1⟩
(.node (9,[0],[(0,1),(6,2)]) ⟨1,1,2,[1],[(6,2)],1⟩
.empty
.empty)
.empty))
(.node (9,[1],[]) ⟨0,1,2,[2],[],1⟩
(.node (9,[0],[(0,3),(3,4)]) ⟨1,1,2,[1],[(0,2),(3,4)],1⟩
(.node (9,[0],[(0,3),(3,2)]) ⟨1,1,2,[1],[(0,2),(3,2)],1⟩
.empty
.empty)
.empty)
(.node (9,[1],[(0,1),(1,2)]) ⟨1,1,2,[2],[(1,2)],1⟩
(.node (9,[1],[(0,1)]) ⟨1,1,2,[2],[],1⟩
.empty
.empty)
.empty))))
(.node (9,[3],[]) ⟨0,1,2,[4],[],1⟩
(.node (9,[1],[(3,2),(2,4)]) ⟨0,1,2,[2],[(2,2),(2,4)],1⟩
(.node (9,[1],[(0,3),(2,4)]) ⟨1,1,2,[2],[(0,2),(2,4)],1⟩
(.node (9,[1],[(0,2)]) ⟨1,1,2,[2],[(0,1)],1⟩
(.node (9,[1],[(0,1),(6,4)]) ⟨1,1,2,[2],[(6,4)],1⟩
.empty
.empty)
(.node (9,[1],[(0,2),(4,2)]) ⟨1,1,2,[2],[(0,1),(4,2)],1⟩
.empty
.empty))
(.node (9,[1],[(3,2)]) ⟨0,1,2,[2],[(2,2)],1⟩
(.node (9,[1],[(2,4)]) ⟨0,1,2,[2],[(1,4)],1⟩
.empty
.empty)
.empty))
(.node (9,[1],[(3,2),(4,4)]) ⟨0,1,2,[2],[(2,2),(4,4)],1⟩
(.node (9,[1],[(3,2),(3,4)]) ⟨0,1,2,[2],[(2,2),(3,4)],1⟩
(.node (9,[1],[(3,2),(3,2)]) ⟨0,1,2,[2],[(2,2),(3,2)],1⟩
.empty
.empty)
.empty)
(.node (9,[1],[(4,4)]) ⟨0,1,2,[2],[(3,4)],1⟩
(.node (9,[1],[(3,4),(4,2)]) ⟨0,1,2,[2],[(2,4),(4,2)],1⟩
.empty
.empty)
.empty)))
(.node (10,[],[(0,2),(1,4)]) ⟨6,1,2,[],[(1,2),(1,4)],1⟩
(.node (9,[3],[(3,4)]) ⟨0,1,2,[4],[(2,4)],1⟩
(.node (9,[3],[(3,2),(3,2)]) ⟨0,1,2,[4],[(2,2),(3,2)],1⟩
(.node (9,[3],[(2,2),(3,2)]) ⟨0,1,2,[4],[(1,2),(3,2)],1⟩
.empty
.empty)
.empty)
(.node (10,[],[(0,2),(1,2)]) ⟨6,1,2,[],[(1,2),(1,2)],1⟩
(.node (9,[4],[(2,4)]) ⟨0,1,2,[5],[(1,4)],1⟩
.empty
.empty)
.empty))
(.node (10,[],[(1,2),(2,4)]) ⟨6,1,2,[],[(2,2),(2,4)],1⟩
(.node (10,[],[(0,4),(2,4)]) ⟨6,1,2,[],[(1,4),(2,4)],1⟩
(.node (10,[],[(0,2),(6,4)]) ⟨6,1,2,[],[(1,2),(6,4)],1⟩
.empty
.empty)
.empty)
(.node (10,[],[(2,2),(1,4)]) ⟨6,1,2,[],[(3,2),(1,4)],1⟩
(.node (10,[],[(2,2),(1,2)]) ⟨6,1,2,[],[(3,2),(1,2)],1⟩
.empty
.empty)
.empty))))))
(.node (11,[0],[(2,2),(2,4)]) ⟨10,1,2,[],[(3,2),(2,4)],1⟩
(.node (10,[4],[(2,4)]) ⟨7,1,2,[3],[(3,4)],1⟩
(.node (10,[2],[(2,4)]) ⟨7,1,2,[1],[(3,4)],1⟩
(.node (10,[2],[(1,2),(1,2)]) ⟨7,1,2,[1],[(2,2),(1,2)],1⟩
(.node (10,[0],[(5,2),(2,4)]) ⟨6,1,2,[],[(6,2),(2,4)],1⟩
(.node (10,[],[(7,4)]) ⟨6,1,2,[],[(8,4)],1⟩
(.node (10,[],[(2,4),(3,4)]) ⟨6,1,2,[],[(3,4),(3,4)],1⟩
.empty
.empty)
(.node (10,[0],[(0,2)]) ⟨6,1,2,[],[(1,2)],1⟩
.empty
.empty))
(.node (10,[2],[(0,2),(3,2)]) ⟨7,1,2,[1],[(1,2),(3,2)],1⟩
(.node (10,[2],[(0,2),(2,2)]) ⟨7,1,2,[1],[(1,2),(2,2)],1⟩
.empty
.empty)
.empty))
(.node (10,[2],[(1,2),(6,2)]) ⟨7,1,2,[1],[(2,2),(6,2)],1⟩
(.node (10,[2],[(1,2),(5,2)]) ⟨7,1,2,[1],[(2,2),(5,2)],1⟩
(.node (10,[2],[(1,2),(1,4)]) ⟨7,1,2,[1],[(2,2),(1,4)],1⟩
.empty
.empty)
.empty)
(.node (10,[2],[(1,4),(3,2)]) ⟨7,1,2,[1],[(2,4),(3,2)],1⟩
(.node (10,[2],[(1,4),(2,2)]) ⟨7,1,2,[1],[(2,4),(2,2)],1⟩
.empty
.empty)
.empty)))
(.node (10,[3],[(1,2),(1,4)]) ⟨7,1,2,[2],[(2,2),(1,4)],1⟩
(.node (10,[3],[(0,2)]) ⟨7,1,2,[2],[(1,2)],1⟩
(.node (10,[2],[(6,2),(3,2)]) ⟨7,1,2,[1],[(7,2),(3,2)],1⟩
(.node (10,[2],[(5,2),(3,2)]) ⟨7,1,2,[1],[(6,2),(3,2)],1⟩
.empty
.empty)
.empty)
(.node (10,[3],[(1,2),(1,2)]) ⟨7,1,2,[2],[(2,2),(1,2)],1⟩
(.node (10,[3],[(0,2),(3,4)]) ⟨7,1,2,[2],[(1,2),(3,4)],1⟩
.empty
.empty)
.empty))
(.node (10,[3],[(1,4),(2,2)]) ⟨7,1,2,[2],[(2,4),(2,2)],1⟩
(.node (10,[3],[(1,2),(6,2)]) ⟨7,1,2,[2],[(2,2),(6,2)],1⟩
(.node (10,[3],[(1,2),(5,2)]) ⟨7,1,2,[2],[(2,2),(5,2)],1⟩
.empty
.empty)
.empty)
(.node (10,[4],[(0,2),(4,2)]) ⟨7,1,2,[3],[(1,2),(4,2)],1⟩
(.node (10,[3],[(5,2),(3,2)]) ⟨7,1,2,[2],[(6,2),(3,2)],1⟩
.empty
.empty)
.empty))))
(.node (11,[0],[(0,2),(1,4)]) ⟨10,1,2,[],[(1,2),(1,4)],1⟩
(.node (10,[6],[(2,4)]) ⟨7,1,2,[5],[(3,4)],1⟩
(.node (10,[4],[(3,2),(4,4)]) ⟨7,1,2,[3],[(4,2),(4,4)],1⟩
(.node (10,[4],[(3,2),(3,2)]) ⟨7,1,2,[3],[(4,2),(3,2)],1⟩
(.node (10,[4],[(3,2),(2,4)]) ⟨7,1,2,[3],[(4,2),(2,4)],1⟩
.empty
.empty)
(.node (10,[4],[(3,2),(3,4)]) ⟨7,1,2,[3],[(4,2),(3,4)],1⟩
.empty
.empty))
(.node (10,[4],[(4,4)]) ⟨7,1,2,[3],[(5,4)],1⟩
(.node (10,[4],[(3,4),(4,2)]) ⟨7,1,2,[3],[(4,4),(4,2)],1⟩
.empty
.empty)
.empty))
(.node (10,[6],[(3,2),(3,4)]) ⟨7,1,2,[5],[(4,2),(3,4)],1⟩
(.node (10,[6],[(3,2),(3,2)]) ⟨7,1,2,[5],[(4,2),(3,2)],1⟩
(.node (10,[6],[(3,2)]) ⟨7,1,2,[5],[(4,2)],1⟩
.empty
.empty)
.empty)
(.node (11,[0],[(0,2),(1,2)]) ⟨10,1,2,[],[(1,2),(1,2)],1⟩
(.node (10,[6],[(3,2),(4,4)]) ⟨7,1,2,[5],[(4,2),(4,4)],1⟩
.empty
.empty)
.empty)))
(.node (11,[0],[(1,2),(1,2)]) ⟨10,1,2,[],[(2,2),(1,2)],1⟩
(.node (11,[0],[(0,2),(6,2)]) ⟨10,1,2,[],[(1,2),(6,2)],1⟩
(.node (11,[0],[(0,2),(5,2)]) ⟨10,1,2,[],[(1,2),(5,2)],1⟩
(.node (11,[0],[(0,2),(2,4)]) ⟨10,1,2,[],[(1,2),(2,4)],1⟩
.empty
.empty)
.empty)
(.node (11,[0],[(0,4),(3,2)]) ⟨10,1,2,[],[(1,4),(3,2)],1⟩
(.node (11,[0],[(0,4),(2,2)]) ⟨10,1,2,[],[(1,4),(2,2)],1⟩
.empty
.empty)
.empty))
(.node (11,[0],[(1,4)]) ⟨10,1,2,[],[(2,4)],1⟩
(.node (11,[0],[(1,2),(5,2)]) ⟨10,1,2,[],[(2,2),(5,2)],1⟩
(.node (11,[0],[(1,2),(1,4)]) ⟨10,1,2,[],[(2,2),(1,4)],1⟩
.empty
.empty)
.empty)
(.node (11,[0],[(2,2)]) ⟨10,1,2,[],[(3,2)],1⟩
(.node (11,[0],[(1,4),(3,4)]) ⟨10,1,2,[],[(2,4),(3,4)],1⟩
.empty
.empty)
.empty)))))
(.node (11,[1],[(5,4)]) ⟨11,1,2,[0],[(6,4)],1⟩
(.node (11,[1],[(0,4)]) ⟨11,1,2,[0],[(1,4)],1⟩
(.node (11,[0],[(4,2),(3,2)]) ⟨10,1,2,[],[(5,2),(3,2)],1⟩
(.node (11,[0],[(2,4),(4,2)]) ⟨10,1,2,[],[(3,4),(4,2)],1⟩
(.node (11,[0],[(2,2),(3,4)]) ⟨10,1,2,[],[(3,2),(3,4)],1⟩
(.node (11,[0],[(2,2),(3,2)]) ⟨10,1,2,[],[(3,2),(3,2)],1⟩
.empty
.empty)
(.node (11,[0],[(2,2),(4,4)]) ⟨10,1,2,[],[(3,2),(4,4)],1⟩
.empty
.empty))
(.node (11,[0],[(4,2),(2,4)]) ⟨10,1,2,[],[(5,2),(2,4)],1⟩
(.node (11,[0],[(3,4)]) ⟨10,1,2,[],[(4,4)],1⟩
.empty
.empty)
.empty))
(.node (11,[1],[(0,2),(1,2)]) ⟨11,1,2,[0],[(1,2),(1,2)],1⟩
(.node (11,[0],[(6,4)]) ⟨10,1,2,[],[(7,4)],1⟩
(.node (11,[0],[(5,2),(3,2)]) ⟨10,1,2,[],[(6,2),(3,2)],1⟩
.empty
.empty)
.empty)
(.node (11,[1],[(0,2),(5,2)]) ⟨11,1,2,[0],[(1,2),(5,2)],1⟩
(.node (11,[1],[(0,2),(1,4)]) ⟨11,1,2,[0],[(1,2),(1,4)],1⟩
.empty
.empty)
.empty)))
(.node (11,[1],[(1,2),(4,4)]) ⟨11,1,2,[0],[(2,2),(4,4)],1⟩
(.node (11,[1],[(1,2),(2,4)]) ⟨11,1,2,[0],[(2,2),(2,4)],1⟩
(.node (11,[1],[(1,2)]) ⟨11,1,2,[0],[(2,2)],1⟩
(.node (11,[1],[(0,4),(3,4)]) ⟨11,1,2,[0],[(1,4),(3,4)],1⟩
.empty
.empty)
.empty)
(.node (11,[1],[(1,2),(3,4)]) ⟨11,1,2,[0],[(2,2),(3,4)],1⟩
(.node (11,[1],[(1,2),(3,2)]) ⟨11,1,2,[0],[(2,2),(3,2)],1⟩
.empty
.empty)
.empty))
(.node (11,[1],[(3,2),(2,4)]) ⟨11,1,2,[0],[(4,2),(2,4)],1⟩
(.node (11,[1],[(2,4)]) ⟨11,1,2,[0],[(3,4)],1⟩
(.node (11,[1],[(1,4),(4,2)]) ⟨11,1,2,[0],[(2,4),(4,2)],1⟩
.empty
.empty)
.empty)
(.node (11,[1],[(4,2),(3,2)]) ⟨11,1,2,[0],[(5,2),(3,2)],1⟩
(.node (11,[1],[(3,2),(3,2)]) ⟨11,1,2,[0],[(4,2),(3,2)],1⟩
.empty
.empty)
.empty))))
(.node (11,[3],[(0,4)]) ⟨11,1,2,[2],[(1,4)],1⟩
(.node (11,[2],[(0,4),(4,2)]) ⟨11,1,2,[1],[(1,4),(4,2)],1⟩
(.node (11,[2],[(0,2),(3,2)]) ⟨11,1,2,[1],[(1,2),(3,2)],1⟩
(.node (11,[2],[(0,2),(2,4)]) ⟨11,1,2,[1],[(1,2),(2,4)],1⟩
(.node (11,[2],[(0,2)]) ⟨11,1,2,[1],[(1,2)],1⟩
.empty
.empty)
.empty)
(.node (11,[2],[(0,2),(4,4)]) ⟨11,1,2,[1],[(1,2),(4,4)],1⟩
(.node (11,[2],[(0,2),(3,4)]) ⟨11,1,2,[1],[(1,2),(3,4)],1⟩
.empty
.empty)
.empty))
(.node (11,[2],[(2,2),(3,2)]) ⟨11,1,2,[1],[(3,2),(3,2)],1⟩
(.node (11,[2],[(2,2),(2,4)]) ⟨11,1,2,[1],[(3,2),(2,4)],1⟩
(.node (11,[2],[(1,4)]) ⟨11,1,2,[1],[(2,4)],1⟩
.empty
.empty)
.empty)
(.node (11,[2],[(4,4)]) ⟨11,1,2,[1],[(5,4)],1⟩
(.node (11,[2],[(3,2),(3,2)]) ⟨11,1,2,[1],[(4,2),(3,2)],1⟩
.empty
.empty)
.empty)))
(.node (11,[4],[(0,2),(3,2)]) ⟨11,1,2,[3],[(1,2),(3,2)],1⟩
(.node (11,[3],[(2,2),(3,2)]) ⟨11,1,2,[2],[(3,2),(3,2)],1⟩
(.node (11,[3],[(1,2),(3,2)]) ⟨11,1,2,[2],[(2,2),(3,2)],1⟩
(.node (11,[3],[(1,2),(2,4)]) ⟨11,1,2,[2],[(2,2),(2,4)],1⟩
.empty
.empty)
.empty)
(.node (11,[4],[(0,2),(2,4)]) ⟨11,1,2,[3],[(1,2),(2,4)],1⟩
(.node (11,[3],[(3,4)]) ⟨11,1,2,[2],[(4,4)],1⟩
.empty
.empty)
.empty))
(.node (11,[5],[(0,2),(3,2)]) ⟨11,1,2,[4],[(1,2),(3,2)],1⟩
(.node (11,[4],[(2,4)]) ⟨11,1,2,[3],[(3,4)],1⟩
(.node (11,[4],[(1,2),(3,2)]) ⟨11,1,2,[3],[(2,2),(3,2)],1⟩
.empty
.empty)
.empty)
(.node (11,[6],[(0,4)]) ⟨11,1,2,[5],[(1,4)],1⟩
(.node (11,[5],[(1,4)]) ⟨11,1,2,[4],[(2,4)],1⟩
.empty
.empty)
.empty))))))))
}
theorem part7_checked : part7.all (fun s _ => checkState cert s) = true := by decide
theorem part8_checked : part8.all (fun s _ => checkState cert s) = true := by decide
theorem part6_key : checkState cert (0,[2,4,4],[(2,2),(3,4),(4,2)]) = true := by decide
theorem part6_checked : part6.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4,4],[(2,2),(3,4),(4,2)]) () part7 part8 part6_key part7_checked part8_checked
theorem part10_checked : part10.all (fun s _ => checkState cert s) = true := by decide
theorem part11_checked : part11.all (fun s _ => checkState cert s) = true := by decide
theorem part9_key : checkState cert (0,[2,6,2],[(2,2),(3,2),(2,4)]) = true := by decide
theorem part9_checked : part9.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,6,2],[(2,2),(3,2),(2,4)]) () part10 part11 part9_key part10_checked part11_checked
theorem part5_key : checkState cert (0,[2,4,6],[(2,2),(3,2),(3,2)]) = true := by decide
theorem part5_checked : part5.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4,6],[(2,2),(3,2),(3,2)]) () part6 part9 part5_key part6_checked part9_checked
theorem part14_checked : part14.all (fun s _ => checkState cert s) = true := by decide
theorem part15_checked : part15.all (fun s _ => checkState cert s) = true := by decide
theorem part13_key : checkState cert (0,[4,2,3],[(1,2),(3,2),(4,4)]) = true := by decide
theorem part13_checked : part13.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,3],[(1,2),(3,2),(4,4)]) () part14 part15 part13_key part14_checked part15_checked
theorem part17_checked : part17.all (fun s _ => checkState cert s) = true := by decide
theorem part18_checked : part18.all (fun s _ => checkState cert s) = true := by decide
theorem part16_key : checkState cert (1,[1,2,2],[(1,4),(3,2),(3,2)]) = true := by decide
theorem part16_checked : part16.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,2,2],[(1,4),(3,2),(3,2)]) () part17 part18 part16_key part17_checked part18_checked
theorem part12_key : checkState cert (1,[1,2,2],[(0,2),(3,2),(3,2)]) = true := by decide
theorem part12_checked : part12.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,2,2],[(0,2),(3,2),(3,2)]) () part13 part16 part12_key part13_checked part16_checked
theorem part4_key : checkState cert (0,[4,2,2],[(1,2),(3,2),(3,4)]) = true := by decide
theorem part4_checked : part4.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,2],[(1,2),(3,2),(3,4)]) () part5 part12 part4_key part5_checked part12_checked
theorem part22_checked : part22.all (fun s _ => checkState cert s) = true := by decide
theorem part23_checked : part23.all (fun s _ => checkState cert s) = true := by decide
theorem part21_key : checkState cert (1,[1,2,3],[(1,4),(3,2),(3,2)]) = true := by decide
theorem part21_checked : part21.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,2,3],[(1,4),(3,2),(3,2)]) () part22 part23 part21_key part22_checked part23_checked
theorem part25_checked : part25.all (fun s _ => checkState cert s) = true := by decide
theorem part26_checked : part26.all (fun s _ => checkState cert s) = true := by decide
theorem part24_key : checkState cert (1,[1,3],[(1,4),(3,2),(3,2)]) = true := by decide
theorem part24_checked : part24.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,3],[(1,4),(3,2),(3,2)]) () part25 part26 part24_key part25_checked part26_checked
theorem part20_key : checkState cert (1,[1,3],[(0,2),(3,4)]) = true := by decide
theorem part20_checked : part20.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,3],[(0,2),(3,4)]) () part21 part24 part20_key part21_checked part24_checked
theorem part29_checked : part29.all (fun s _ => checkState cert s) = true := by decide
theorem part30_checked : part30.all (fun s _ => checkState cert s) = true := by decide
theorem part28_key : checkState cert (2,[3,4,4],[]) = true := by decide
theorem part28_checked : part28.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3,4,4],[]) () part29 part30 part28_key part29_checked part30_checked
theorem part32_checked : part32.all (fun s _ => checkState cert s) = true := by decide
theorem part33_checked : part33.all (fun s _ => checkState cert s) = true := by decide
theorem part31_key : checkState cert (2,[3,4,6],[(1,2),(3,2),(3,4)]) = true := by decide
theorem part31_checked : part31.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3,4,6],[(1,2),(3,2),(3,4)]) () part32 part33 part31_key part32_checked part33_checked
theorem part27_key : checkState cert (2,[3,4,4],[(1,2),(4,4)]) = true := by decide
theorem part27_checked : part27.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3,4,4],[(1,2),(4,4)]) () part28 part31 part27_key part28_checked part31_checked
theorem part19_key : checkState cert (1,[2],[(1,2),(1,4),(2,2)]) = true := by decide
theorem part19_checked : part19.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2],[(1,2),(1,4),(2,2)]) () part20 part27 part19_key part20_checked part27_checked
theorem part3_key : checkState cert (1,[1,2,3],[(0,2),(2,2),(3,2)]) = true := by decide
theorem part3_checked : part3.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,2,3],[(0,2),(2,2),(3,2)]) () part4 part19 part3_key part4_checked part19_checked
theorem part38_checked : part38.all (fun s _ => checkState cert s) = true := by decide
theorem part39_checked : part39.all (fun s _ => checkState cert s) = true := by decide
theorem part37_key : checkState cert (2,[5,2,2],[(1,2),(3,2)]) = true := by decide
theorem part37_checked : part37.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[5,2,2],[(1,2),(3,2)]) () part38 part39 part37_key part38_checked part39_checked
theorem part41_checked : part41.all (fun s _ => checkState cert s) = true := by decide
theorem part42_checked : part42.all (fun s _ => checkState cert s) = true := by decide
theorem part40_key : checkState cert (4,[],[(0,1),(2,2),(5,2)]) = true := by decide
theorem part40_checked : part40.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[],[(0,1),(2,2),(5,2)]) () part41 part42 part40_key part41_checked part42_checked
theorem part36_key : checkState cert (2,[5,2,3],[(1,2),(3,2)]) = true := by decide
theorem part36_checked : part36.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[5,2,3],[(1,2),(3,2)]) () part37 part40 part36_key part37_checked part40_checked
theorem part45_checked : part45.all (fun s _ => checkState cert s) = true := by decide
theorem part46_checked : part46.all (fun s _ => checkState cert s) = true := by decide
theorem part44_key : checkState cert (4,[3,4,4],[(0,1)]) = true := by decide
theorem part44_checked : part44.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[3,4,4],[(0,1)]) () part45 part46 part44_key part45_checked part46_checked
theorem part48_checked : part48.all (fun s _ => checkState cert s) = true := by decide
theorem part49_checked : part49.all (fun s _ => checkState cert s) = true := by decide
theorem part47_key : checkState cert (4,[4,4,6],[(0,2),(3,2)]) = true := by decide
theorem part47_checked : part47.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[4,4,6],[(0,2),(3,2)]) () part48 part49 part47_key part48_checked part49_checked
theorem part43_key : checkState cert (4,[4,4,4],[(0,2),(3,2),(4,4)]) = true := by decide
theorem part43_checked : part43.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[4,4,4],[(0,2),(3,2),(4,4)]) () part44 part47 part43_key part44_checked part47_checked
theorem part35_key : checkState cert (4,[0,4,4],[(0,1)]) = true := by decide
theorem part35_checked : part35.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,4,4],[(0,1)]) () part36 part43 part35_key part36_checked part43_checked
theorem part53_checked : part53.all (fun s _ => checkState cert s) = true := by decide
theorem part54_checked : part54.all (fun s _ => checkState cert s) = true := by decide
theorem part52_key : checkState cert (4,[6,2,2],[(0,2),(3,2)]) = true := by decide
theorem part52_checked : part52.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[6,2,2],[(0,2),(3,2)]) () part53 part54 part52_key part53_checked part54_checked
theorem part56_checked : part56.all (fun s _ => checkState cert s) = true := by decide
theorem part57_checked : part57.all (fun s _ => checkState cert s) = true := by decide
theorem part55_key : checkState cert (5,[0,2,2],[(0,1),(2,2),(3,2)]) = true := by decide
theorem part55_checked : part55.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,2,2],[(0,1),(2,2),(3,2)]) () part56 part57 part55_key part56_checked part57_checked
theorem part51_key : checkState cert (4,[6,3],[(0,4)]) = true := by decide
theorem part51_checked : part51.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[6,3],[(0,4)]) () part52 part55 part51_key part52_checked part55_checked
theorem part60_checked : part60.all (fun s _ => checkState cert s) = true := by decide
theorem part61_checked : part61.all (fun s _ => checkState cert s) = true := by decide
theorem part59_key : checkState cert (5,[1,2,3],[(0,1),(1,2),(5,2)]) = true := by decide
theorem part59_checked : part59.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,2,3],[(0,1),(1,2),(5,2)]) () part60 part61 part59_key part60_checked part61_checked
theorem part63_checked : part63.all (fun s _ => checkState cert s) = true := by decide
theorem part64_checked : part64.all (fun s _ => checkState cert s) = true := by decide
theorem part62_key : checkState cert (5,[2],[(0,1),(1,2),(6,2)]) = true := by decide
theorem part62_checked : part62.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[2],[(0,1),(1,2),(6,2)]) () part63 part64 part62_key part63_checked part64_checked
theorem part58_key : checkState cert (5,[1,3],[(0,1),(1,2),(5,2)]) = true := by decide
theorem part58_checked : part58.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,3],[(0,1),(1,2),(5,2)]) () part59 part62 part58_key part59_checked part62_checked
theorem part50_key : checkState cert (5,[1,2,2],[(0,1),(1,2),(1,4)]) = true := by decide
theorem part50_checked : part50.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,2,2],[(0,1),(1,2),(1,4)]) () part51 part58 part50_key part51_checked part58_checked
theorem part34_key : checkState cert (4,[4,6,2],[(0,2)]) = true := by decide
theorem part34_checked : part34.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[4,6,2],[(0,2)]) () part35 part50 part34_key part35_checked part50_checked
theorem part2_key : checkState cert (2,[3,6,2],[(1,2),(3,2),(3,2)]) = true := by decide
theorem part2_checked : part2.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3,6,2],[(1,2),(3,2),(3,2)]) () part3 part34 part2_key part3_checked part34_checked
theorem part70_checked : part70.all (fun s _ => checkState cert s) = true := by decide
theorem part71_checked : part71.all (fun s _ => checkState cert s) = true := by decide
theorem part69_key : checkState cert (5,[3,4,6],[(0,1),(4,4)]) = true := by decide
theorem part69_checked : part69.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[3,4,6],[(0,1),(4,4)]) () part70 part71 part69_key part70_checked part71_checked
theorem part73_checked : part73.all (fun s _ => checkState cert s) = true := by decide
theorem part74_checked : part74.all (fun s _ => checkState cert s) = true := by decide
theorem part72_key : checkState cert (5,[6,2,2],[(0,1),(3,2),(2,4)]) = true := by decide
theorem part72_checked : part72.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[6,2,2],[(0,1),(3,2),(2,4)]) () part73 part74 part72_key part73_checked part74_checked
theorem part68_key : checkState cert (5,[4,4,6],[(0,3)]) = true := by decide
theorem part68_checked : part68.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[4,4,6],[(0,3)]) () part69 part72 part68_key part69_checked part72_checked
theorem part77_checked : part77.all (fun s _ => checkState cert s) = true := by decide
theorem part78_checked : part78.all (fun s _ => checkState cert s) = true := by decide
theorem part76_key : checkState cert (6,[],[(3,2),(1,4),(2,2)]) = true := by decide
theorem part76_checked : part76.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[],[(3,2),(1,4),(2,2)]) () part77 part78 part76_key part77_checked part78_checked
theorem part80_checked : part80.all (fun s _ => checkState cert s) = true := by decide
theorem part81_checked : part81.all (fun s _ => checkState cert s) = true := by decide
theorem part79_key : checkState cert (6,[2,2,2],[(4,2),(3,2),(3,2)]) = true := by decide
theorem part79_checked : part79.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[2,2,2],[(4,2),(3,2),(3,2)]) () part80 part81 part79_key part80_checked part81_checked
theorem part75_key : checkState cert (6,[2,2,2],[(0,2),(1,2),(1,4)]) = true := by decide
theorem part75_checked : part75.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[2,2,2],[(0,2),(1,2),(1,4)]) () part76 part79 part75_key part76_checked part79_checked
theorem part67_key : checkState cert (6,[],[(1,2),(1,2),(1,2)]) = true := by decide
theorem part67_checked : part67.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[],[(1,2),(1,2),(1,2)]) () part68 part75 part67_key part68_checked part75_checked
theorem part85_checked : part85.all (fun s _ => checkState cert s) = true := by decide
theorem part86_checked : part86.all (fun s _ => checkState cert s) = true := by decide
theorem part84_key : checkState cert (6,[2,2,3],[(4,2),(3,2),(4,4)]) = true := by decide
theorem part84_checked : part84.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[2,2,3],[(4,2),(3,2),(4,4)]) () part85 part86 part84_key part85_checked part86_checked
theorem part88_checked : part88.all (fun s _ => checkState cert s) = true := by decide
theorem part89_checked : part89.all (fun s _ => checkState cert s) = true := by decide
theorem part87_key : checkState cert (6,[3],[(0,2),(1,2),(1,2)]) = true := by decide
theorem part87_checked : part87.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[3],[(0,2),(1,2),(1,2)]) () part88 part89 part87_key part88_checked part89_checked
theorem part83_key : checkState cert (6,[2,3],[(0,2),(1,4),(2,2)]) = true := by decide
theorem part83_checked : part83.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[2,3],[(0,2),(1,4),(2,2)]) () part84 part87 part83_key part84_checked part87_checked
theorem part92_checked : part92.all (fun s _ => checkState cert s) = true := by decide
theorem part93_checked : part93.all (fun s _ => checkState cert s) = true := by decide
theorem part91_key : checkState cert (7,[],[(0,2),(6,4)]) = true := by decide
theorem part91_checked : part91.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[],[(0,2),(6,4)]) () part92 part93 part91_key part92_checked part93_checked
theorem part95_checked : part95.all (fun s _ => checkState cert s) = true := by decide
theorem part96_checked : part96.all (fun s _ => checkState cert s) = true := by decide
theorem part94_key : checkState cert (7,[0,2,2],[(4,2),(3,2)]) = true := by decide
theorem part94_checked : part94.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,2,2],[(4,2),(3,2)]) () part95 part96 part94_key part95_checked part96_checked
theorem part90_key : checkState cert (7,[],[(7,4)]) = true := by decide
theorem part90_checked : part90.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[],[(7,4)]) () part91 part94 part90_key part91_checked part94_checked
theorem part82_key : checkState cert (6,[3,4,4],[]) = true := by decide
theorem part82_checked : part82.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[3,4,4],[]) () part83 part90 part82_key part83_checked part90_checked
theorem part66_key : checkState cert (6,[2,2,3],[(0,2),(1,2),(5,2)]) = true := by decide
theorem part66_checked : part66.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[2,2,3],[(0,2),(1,2),(5,2)]) () part67 part82 part66_key part67_checked part82_checked
theorem part101_checked : part101.all (fun s _ => checkState cert s) = true := by decide
theorem part102_checked : part102.all (fun s _ => checkState cert s) = true := by decide
theorem part100_key : checkState cert (7,[0,4,4],[(0,1),(3,4),(4,2)]) = true := by decide
theorem part100_checked : part100.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,4,4],[(0,1),(3,4),(4,2)]) () part101 part102 part100_key part101_checked part102_checked
theorem part104_checked : part104.all (fun s _ => checkState cert s) = true := by decide
theorem part105_checked : part105.all (fun s _ => checkState cert s) = true := by decide
theorem part103_key : checkState cert (7,[0,6,3],[(0,3)]) = true := by decide
theorem part103_checked : part103.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,6,3],[(0,3)]) () part104 part105 part103_key part104_checked part105_checked
theorem part99_key : checkState cert (7,[0,4,6],[(0,1),(3,2),(3,4)]) = true := by decide
theorem part99_checked : part99.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,4,6],[(0,1),(3,2),(3,4)]) () part100 part103 part99_key part100_checked part103_checked
theorem part108_checked : part108.all (fun s _ => checkState cert s) = true := by decide
theorem part109_checked : part109.all (fun s _ => checkState cert s) = true := by decide
theorem part107_key : checkState cert (7,[1,2,2],[(7,2),(3,2),(4,4)]) = true := by decide
theorem part107_checked : part107.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,2,2],[(7,2),(3,2),(4,4)]) () part108 part109 part107_key part108_checked part109_checked
theorem part111_checked : part111.all (fun s _ => checkState cert s) = true := by decide
theorem part112_checked : part112.all (fun s _ => checkState cert s) = true := by decide
theorem part110_key : checkState cert (7,[1,2,3],[(7,2),(3,2),(4,4)]) = true := by decide
theorem part110_checked : part110.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,2,3],[(7,2),(3,2),(4,4)]) () part111 part112 part110_key part111_checked part112_checked
theorem part106_key : checkState cert (7,[1,2,3],[(2,2),(6,2),(3,2)]) = true := by decide
theorem part106_checked : part106.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,2,3],[(2,2),(6,2),(3,2)]) () part107 part110 part106_key part107_checked part110_checked
theorem part98_key : checkState cert (7,[1,2,2],[(2,2),(5,2),(3,2)]) = true := by decide
theorem part98_checked : part98.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,2,2],[(2,2),(5,2),(3,2)]) () part99 part106 part98_key part99_checked part106_checked
theorem part116_checked : part116.all (fun s _ => checkState cert s) = true := by decide
theorem part117_checked : part117.all (fun s _ => checkState cert s) = true := by decide
theorem part115_key : checkState cert (7,[2],[(2,2),(1,2),(1,2)]) = true := by decide
theorem part115_checked : part115.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[2],[(2,2),(1,2),(1,2)]) () part116 part117 part115_key part116_checked part117_checked
theorem part119_checked : part119.all (fun s _ => checkState cert s) = true := by decide
theorem part120_checked : part120.all (fun s _ => checkState cert s) = true := by decide
theorem part118_key : checkState cert (7,[3,4,4],[(1,2),(4,2),(2,4)]) = true := by decide
theorem part118_checked : part118.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[3,4,4],[(1,2),(4,2),(2,4)]) () part119 part120 part118_key part119_checked part120_checked
theorem part114_key : checkState cert (7,[2,0,4],[(0,1)]) = true := by decide
theorem part114_checked : part114.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[2,0,4],[(0,1)]) () part115 part118 part114_key part115_checked part118_checked
theorem part123_checked : part123.all (fun s _ => checkState cert s) = true := by decide
theorem part124_checked : part124.all (fun s _ => checkState cert s) = true := by decide
theorem part122_key : checkState cert (7,[3,4,6],[(5,4)]) = true := by decide
theorem part122_checked : part122.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[3,4,6],[(5,4)]) () part123 part124 part122_key part123_checked part124_checked
theorem part126_checked : part126.all (fun s _ => checkState cert s) = true := by decide
theorem part127_checked : part127.all (fun s _ => checkState cert s) = true := by decide
theorem part125_key : checkState cert (7,[5,2,3],[(4,2),(3,2),(3,4)]) = true := by decide
theorem part125_checked : part125.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[5,2,3],[(4,2),(3,2),(3,4)]) () part126 part127 part125_key part126_checked part127_checked
theorem part121_key : checkState cert (7,[3,6,3],[]) = true := by decide
theorem part121_checked : part121.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[3,6,3],[]) () part122 part125 part121_key part122_checked part125_checked
theorem part113_key : checkState cert (7,[3,4,4],[(5,4)]) = true := by decide
theorem part113_checked : part113.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[3,4,4],[(5,4)]) () part114 part121 part113_key part114_checked part121_checked
theorem part97_key : checkState cert (7,[1,3],[(2,4),(2,2),(3,2)]) = true := by decide
theorem part97_checked : part97.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,3],[(2,4),(2,2),(3,2)]) () part98 part113 part97_key part98_checked part113_checked
theorem part65_key : checkState cert (7,[0,3],[(4,4)]) = true := by decide
theorem part65_checked : part65.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,3],[(4,4)]) () part66 part97 part65_key part66_checked part97_checked
theorem part1_key : checkState cert (5,[3,4,4],[(0,1),(3,2),(3,4)]) = true := by decide
theorem part1_checked : part1.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[3,4,4],[(0,1),(3,2),(3,4)]) () part2 part65 part1_key part2_checked part65_checked
theorem part134_checked : part134.all (fun s _ => checkState cert s) = true := by decide
theorem part135_checked : part135.all (fun s _ => checkState cert s) = true := by decide
theorem part133_key : checkState cert (8,[0,0,4],[]) = true := by decide
theorem part133_checked : part133.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,0,4],[]) () part134 part135 part133_key part134_checked part135_checked
theorem part137_checked : part137.all (fun s _ => checkState cert s) = true := by decide
theorem part138_checked : part138.all (fun s _ => checkState cert s) = true := by decide
theorem part136_key : checkState cert (8,[0,4,4],[(0,2)]) = true := by decide
theorem part136_checked : part136.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,4,4],[(0,2)]) () part137 part138 part136_key part137_checked part138_checked
theorem part132_key : checkState cert (8,[0,2,2],[(4,2),(3,2),(3,4)]) = true := by decide
theorem part132_checked : part132.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,2,2],[(4,2),(3,2),(3,4)]) () part133 part136 part132_key part133_checked part136_checked
theorem part141_checked : part141.all (fun s _ => checkState cert s) = true := by decide
theorem part142_checked : part142.all (fun s _ => checkState cert s) = true := by decide
theorem part140_key : checkState cert (8,[1,2,2],[(3,2),(3,2),(2,4)]) = true := by decide
theorem part140_checked : part140.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[1,2,2],[(3,2),(3,2),(2,4)]) () part141 part142 part140_key part141_checked part142_checked
theorem part144_checked : part144.all (fun s _ => checkState cert s) = true := by decide
theorem part145_checked : part145.all (fun s _ => checkState cert s) = true := by decide
theorem part143_key : checkState cert (8,[2,2,2],[(1,2),(1,2),(6,2)]) = true := by decide
theorem part143_checked : part143.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[2,2,2],[(1,2),(1,2),(6,2)]) () part144 part145 part143_key part144_checked part145_checked
theorem part139_key : checkState cert (8,[1,3,2],[]) = true := by decide
theorem part139_checked : part139.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[1,3,2],[]) () part140 part143 part139_key part140_checked part143_checked
theorem part131_key : checkState cert (8,[1],[(1,4),(3,4)]) = true := by decide
theorem part131_checked : part131.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[1],[(1,4),(3,4)]) () part132 part139 part131_key part132_checked part139_checked
theorem part149_checked : part149.all (fun s _ => checkState cert s) = true := by decide
theorem part150_checked : part150.all (fun s _ => checkState cert s) = true := by decide
theorem part148_key : checkState cert (8,[2,2,3],[(1,2),(1,4),(2,2)]) = true := by decide
theorem part148_checked : part148.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[2,2,3],[(1,2),(1,4),(2,2)]) () part149 part150 part148_key part149_checked part150_checked
theorem part152_checked : part152.all (fun s _ => checkState cert s) = true := by decide
theorem part153_checked : part153.all (fun s _ => checkState cert s) = true := by decide
theorem part151_key : checkState cert (8,[2,3],[(1,2),(1,4),(3,2)]) = true := by decide
theorem part151_checked : part151.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[2,3],[(1,2),(1,4),(3,2)]) () part152 part153 part151_key part152_checked part153_checked
theorem part147_key : checkState cert (8,[2,2,3],[(6,2),(3,2),(2,4)]) = true := by decide
theorem part147_checked : part147.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[2,2,3],[(6,2),(3,2),(2,4)]) () part148 part151 part147_key part148_checked part151_checked
theorem part156_checked : part156.all (fun s _ => checkState cert s) = true := by decide
theorem part157_checked : part157.all (fun s _ => checkState cert s) = true := by decide
theorem part155_key : checkState cert (8,[3],[(1,2),(6,2),(3,2)]) = true := by decide
theorem part155_checked : part155.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[3],[(1,2),(6,2),(3,2)]) () part156 part157 part155_key part156_checked part157_checked
theorem part159_checked : part159.all (fun s _ => checkState cert s) = true := by decide
theorem part160_checked : part160.all (fun s _ => checkState cert s) = true := by decide
theorem part158_key : checkState cert (8,[4,4,6],[(3,2),(3,2),(2,4)]) = true := by decide
theorem part158_checked : part158.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[4,4,6],[(3,2),(3,2),(2,4)]) () part159 part160 part158_key part159_checked part160_checked
theorem part154_key : checkState cert (8,[4,4,4],[(3,2),(3,2),(3,2)]) = true := by decide
theorem part154_checked : part154.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[4,4,4],[(3,2),(3,2),(3,2)]) () part155 part158 part154_key part155_checked part158_checked
theorem part146_key : checkState cert (8,[2,3],[(6,2),(3,2),(3,2)]) = true := by decide
theorem part146_checked : part146.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[2,3],[(6,2),(3,2),(3,2)]) () part147 part154 part146_key part147_checked part154_checked
theorem part130_key : checkState cert (8,[2,2,2],[(6,2),(3,2)]) = true := by decide
theorem part130_checked : part130.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[2,2,2],[(6,2),(3,2)]) () part131 part146 part130_key part131_checked part146_checked
theorem part165_checked : part165.all (fun s _ => checkState cert s) = true := by decide
theorem part166_checked : part166.all (fun s _ => checkState cert s) = true := by decide
theorem part164_key : checkState cert (8,[6,2,2],[(3,2),(3,2),(3,4)]) = true := by decide
theorem part164_checked : part164.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[6,2,2],[(3,2),(3,2),(3,4)]) () part165 part166 part164_key part165_checked part166_checked
theorem part168_checked : part168.all (fun s _ => checkState cert s) = true := by decide
theorem part169_checked : part169.all (fun s _ => checkState cert s) = true := by decide
theorem part167_key : checkState cert (9,[0,2,2],[(0,3),(2,2),(3,2)]) = true := by decide
theorem part167_checked : part167.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (9,[0,2,2],[(0,3),(2,2),(3,2)]) () part168 part169 part167_key part168_checked part169_checked
theorem part163_key : checkState cert (8,[6,3],[(3,2)]) = true := by decide
theorem part163_checked : part163.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[6,3],[(3,2)]) () part164 part167 part163_key part164_checked part167_checked
theorem part172_checked : part172.all (fun s _ => checkState cert s) = true := by decide
theorem part173_checked : part173.all (fun s _ => checkState cert s) = true := by decide
theorem part171_key : checkState cert (9,[1],[(0,1),(1,2),(1,4)]) = true := by decide
theorem part171_checked : part171.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (9,[1],[(0,1),(1,2),(1,4)]) () part172 part173 part171_key part172_checked part173_checked
theorem part175_checked : part175.all (fun s _ => checkState cert s) = true := by decide
theorem part176_checked : part176.all (fun s _ => checkState cert s) = true := by decide
theorem part174_key : checkState cert (9,[1,4,4],[(4,4)]) = true := by decide
theorem part174_checked : part174.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (9,[1,4,4],[(4,4)]) () part175 part176 part174_key part175_checked part176_checked
theorem part170_key : checkState cert (9,[1,4,4],[(3,2)]) = true := by decide
theorem part170_checked : part170.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (9,[1,4,4],[(3,2)]) () part171 part174 part170_key part171_checked part174_checked
theorem part162_key : checkState cert (9,[0,2,3],[(0,3),(2,2),(3,2)]) = true := by decide
theorem part162_checked : part162.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (9,[0,2,3],[(0,3),(2,2),(3,2)]) () part163 part170 part162_key part163_checked part170_checked
theorem part180_checked : part180.all (fun s _ => checkState cert s) = true := by decide
theorem part181_checked : part181.all (fun s _ => checkState cert s) = true := by decide
theorem part179_key : checkState cert (9,[1,6,2],[(3,2),(3,2),(4,4)]) = true := by decide
theorem part179_checked : part179.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (9,[1,6,2],[(3,2),(3,2),(4,4)]) () part180 part181 part179_key part180_checked part181_checked
theorem part183_checked : part183.all (fun s _ => checkState cert s) = true := by decide
theorem part184_checked : part184.all (fun s _ => checkState cert s) = true := by decide
theorem part182_key : checkState cert (9,[3,2,3],[(3,2),(3,2)]) = true := by decide
theorem part182_checked : part182.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (9,[3,2,3],[(3,2),(3,2)]) () part183 part184 part182_key part183_checked part184_checked
theorem part178_key : checkState cert (9,[3,2,2],[(3,2),(3,2)]) = true := by decide
theorem part178_checked : part178.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (9,[3,2,2],[(3,2),(3,2)]) () part179 part182 part178_key part179_checked part182_checked
theorem part187_checked : part187.all (fun s _ => checkState cert s) = true := by decide
theorem part188_checked : part188.all (fun s _ => checkState cert s) = true := by decide
theorem part186_key : checkState cert (10,[],[(7,4)]) = true := by decide
theorem part186_checked : part186.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[],[(7,4)]) () part187 part188 part186_key part187_checked part188_checked
theorem part190_checked : part190.all (fun s _ => checkState cert s) = true := by decide
theorem part191_checked : part191.all (fun s _ => checkState cert s) = true := by decide
theorem part189_key : checkState cert (10,[2,2,2],[(5,2),(3,2),(4,4)]) = true := by decide
theorem part189_checked : part189.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,2,2],[(5,2),(3,2),(4,4)]) () part190 part191 part189_key part190_checked part191_checked
theorem part185_key : checkState cert (10,[2,2,2],[(1,2),(1,2),(5,2)]) = true := by decide
theorem part185_checked : part185.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,2,2],[(1,2),(1,2),(5,2)]) () part186 part189 part185_key part186_checked part189_checked
theorem part177_key : checkState cert (10,[],[(0,2),(1,4),(3,4)]) = true := by decide
theorem part177_checked : part177.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[],[(0,2),(1,4),(3,4)]) () part178 part185 part177_key part178_checked part185_checked
theorem part161_key : checkState cert (9,[1,4,6],[(3,2),(3,4),(4,2)]) = true := by decide
theorem part161_checked : part161.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (9,[1,4,6],[(3,2),(3,4),(4,2)]) () part162 part177 part161_key part162_checked part177_checked
theorem part129_key : checkState cert (8,[4,6,2],[(3,2),(3,2),(3,2)]) = true := by decide
theorem part129_checked : part129.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[4,6,2],[(3,2),(3,2),(3,2)]) () part130 part161 part129_key part130_checked part161_checked
theorem part197_checked : part197.all (fun s _ => checkState cert s) = true := by decide
theorem part198_checked : part198.all (fun s _ => checkState cert s) = true := by decide
theorem part196_key : checkState cert (10,[2,2,3],[(6,2),(3,2)]) = true := by decide
theorem part196_checked : part196.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,2,3],[(6,2),(3,2)]) () part197 part198 part196_key part197_checked part198_checked
theorem part200_checked : part200.all (fun s _ => checkState cert s) = true := by decide
theorem part201_checked : part201.all (fun s _ => checkState cert s) = true := by decide
theorem part199_key : checkState cert (10,[2,3],[(6,2),(3,2),(2,4)]) = true := by decide
theorem part199_checked : part199.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,3],[(6,2),(3,2),(2,4)]) () part200 part201 part199_key part200_checked part201_checked
theorem part195_key : checkState cert (10,[2,3],[(1,2),(1,4),(2,2)]) = true := by decide
theorem part195_checked : part195.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,3],[(1,2),(1,4),(2,2)]) () part196 part199 part195_key part196_checked part199_checked
theorem part204_checked : part204.all (fun s _ => checkState cert s) = true := by decide
theorem part205_checked : part205.all (fun s _ => checkState cert s) = true := by decide
theorem part203_key : checkState cert (10,[4,4,4],[(3,2),(3,2),(2,4)]) = true := by decide
theorem part203_checked : part203.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[4,4,4],[(3,2),(3,2),(2,4)]) () part204 part205 part203_key part204_checked part205_checked
theorem part207_checked : part207.all (fun s _ => checkState cert s) = true := by decide
theorem part208_checked : part208.all (fun s _ => checkState cert s) = true := by decide
theorem part206_key : checkState cert (10,[4,6,2],[(3,2),(3,2),(2,4)]) = true := by decide
theorem part206_checked : part206.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[4,6,2],[(3,2),(3,2),(2,4)]) () part207 part208 part206_key part207_checked part208_checked
theorem part202_key : checkState cert (10,[4,4,6],[(3,2),(2,4)]) = true := by decide
theorem part202_checked : part202.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[4,4,6],[(3,2),(2,4)]) () part203 part206 part202_key part203_checked part206_checked
theorem part194_key : checkState cert (10,[3],[(1,2),(1,4),(3,2)]) = true := by decide
theorem part194_checked : part194.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[3],[(1,2),(1,4),(3,2)]) () part195 part202 part194_key part195_checked part202_checked
theorem part212_checked : part212.all (fun s _ => checkState cert s) = true := by decide
theorem part213_checked : part213.all (fun s _ => checkState cert s) = true := by decide
theorem part211_key : checkState cert (10,[6,3],[(3,2)]) = true := by decide
theorem part211_checked : part211.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[6,3],[(3,2)]) () part212 part213 part211_key part212_checked part213_checked
theorem part215_checked : part215.all (fun s _ => checkState cert s) = true := by decide
theorem part216_checked : part216.all (fun s _ => checkState cert s) = true := by decide
theorem part214_key : checkState cert (11,[0,2,2],[(0,4),(2,2),(3,2)]) = true := by decide
theorem part214_checked : part214.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,2,2],[(0,4),(2,2),(3,2)]) () part215 part216 part214_key part215_checked part216_checked
theorem part210_key : checkState cert (11,[0,0,4],[(4,2),(2,4)]) = true := by decide
theorem part210_checked : part210.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,4],[(4,2),(2,4)]) () part211 part214 part210_key part211_checked part214_checked
theorem part219_checked : part219.all (fun s _ => checkState cert s) = true := by decide
theorem part220_checked : part220.all (fun s _ => checkState cert s) = true := by decide
theorem part218_key : checkState cert (11,[0,2,3],[(4,2),(3,2),(3,4)]) = true := by decide
theorem part218_checked : part218.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,2,3],[(4,2),(3,2),(3,4)]) () part219 part220 part218_key part219_checked part220_checked
theorem part222_checked : part222.all (fun s _ => checkState cert s) = true := by decide
theorem part223_checked : part223.all (fun s _ => checkState cert s) = true := by decide
theorem part221_key : checkState cert (11,[0,4,4],[(2,2),(3,2),(3,2)]) = true := by decide
theorem part221_checked : part221.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,4,4],[(2,2),(3,2),(3,2)]) () part222 part223 part221_key part222_checked part223_checked
theorem part217_key : checkState cert (11,[0,3],[(0,2),(1,2),(6,2)]) = true := by decide
theorem part217_checked : part217.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,3],[(0,2),(1,2),(6,2)]) () part218 part221 part217_key part218_checked part221_checked
theorem part209_key : checkState cert (11,[0,2,3],[(0,2),(1,2),(1,2)]) = true := by decide
theorem part209_checked : part209.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,2,3],[(0,2),(1,2),(1,2)]) () part210 part217 part209_key part210_checked part217_checked
theorem part193_key : checkState cert (10,[6,2,2],[(3,2),(3,2),(3,2)]) = true := by decide
theorem part193_checked : part193.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[6,2,2],[(3,2),(3,2),(3,2)]) () part194 part209 part193_key part194_checked part209_checked
theorem part228_checked : part228.all (fun s _ => checkState cert s) = true := by decide
theorem part229_checked : part229.all (fun s _ => checkState cert s) = true := by decide
theorem part227_key : checkState cert (11,[0,6,2],[(2,2),(3,4),(4,2)]) = true := by decide
theorem part227_checked : part227.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,6,2],[(2,2),(3,4),(4,2)]) () part228 part229 part227_key part228_checked part229_checked
theorem part231_checked : part231.all (fun s _ => checkState cert s) = true := by decide
theorem part232_checked : part232.all (fun s _ => checkState cert s) = true := by decide
theorem part230_key : checkState cert (11,[1,2,2],[(4,2),(3,2),(4,4)]) = true := by decide
theorem part230_checked : part230.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,2,2],[(4,2),(3,2),(4,4)]) () part231 part232 part230_key part231_checked part232_checked
theorem part226_key : checkState cert (11,[1],[(5,4)]) = true := by decide
theorem part226_checked : part226.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1],[(5,4)]) () part227 part230 part226_key part227_checked part230_checked
theorem part235_checked : part235.all (fun s _ => checkState cert s) = true := by decide
theorem part236_checked : part236.all (fun s _ => checkState cert s) = true := by decide
theorem part234_key : checkState cert (11,[1,4,6],[(1,2),(3,2),(2,4)]) = true := by decide
theorem part234_checked : part234.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,4,6],[(1,2),(3,2),(2,4)]) () part235 part236 part234_key part235_checked part236_checked
theorem part238_checked : part238.all (fun s _ => checkState cert s) = true := by decide
theorem part239_checked : part239.all (fun s _ => checkState cert s) = true := by decide
theorem part237_key : checkState cert (11,[2,2,2],[(2,2),(3,2),(4,4)]) = true := by decide
theorem part237_checked : part237.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[2,2,2],[(2,2),(3,2),(4,4)]) () part238 part239 part237_key part238_checked part239_checked
theorem part233_key : checkState cert (11,[1,6,2],[(1,2),(3,2),(3,2)]) = true := by decide
theorem part233_checked : part233.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,6,2],[(1,2),(3,2),(3,2)]) () part234 part237 part233_key part234_checked part237_checked
theorem part225_key : checkState cert (11,[1,4,4],[(0,4)]) = true := by decide
theorem part225_checked : part225.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,4,4],[(0,4)]) () part226 part233 part225_key part226_checked part233_checked
theorem part243_checked : part243.all (fun s _ => checkState cert s) = true := by decide
theorem part244_checked : part244.all (fun s _ => checkState cert s) = true := by decide
theorem part242_key : checkState cert (11,[2,4,4],[(0,2),(4,4)]) = true := by decide
theorem part242_checked : part242.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[2,4,4],[(0,2),(4,4)]) () part243 part244 part242_key part243_checked part244_checked
theorem part246_checked : part246.all (fun s _ => checkState cert s) = true := by decide
theorem part247_checked : part247.all (fun s _ => checkState cert s) = true := by decide
theorem part245_key : checkState cert (11,[3,0,4],[(1,2),(2,4)]) = true := by decide
theorem part245_checked : part245.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[3,0,4],[(1,2),(2,4)]) () part246 part247 part245_key part246_checked part247_checked
theorem part241_key : checkState cert (11,[2,4,6],[(0,4),(4,2),(2,4)]) = true := by decide
theorem part241_checked : part241.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[2,4,6],[(0,4),(4,2),(2,4)]) () part242 part245 part241_key part242_checked part245_checked
theorem part250_checked : part250.all (fun s _ => checkState cert s) = true := by decide
theorem part251_checked : part251.all (fun s _ => checkState cert s) = true := by decide
theorem part249_key : checkState cert (11,[4,0,4],[(0,2),(2,4)]) = true := by decide
theorem part249_checked : part249.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[4,0,4],[(0,2),(2,4)]) () part250 part251 part249_key part250_checked part251_checked
theorem part253_checked : part253.all (fun s _ => checkState cert s) = true := by decide
theorem part254_checked : part254.all (fun s _ => checkState cert s) = true := by decide
theorem part252_key : checkState cert (11,[5,2,2],[(0,2),(3,2),(2,4)]) = true := by decide
theorem part252_checked : part252.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[5,2,2],[(0,2),(3,2),(2,4)]) () part253 part254 part252_key part253_checked part254_checked
theorem part248_key : checkState cert (11,[4,2,3],[(0,2),(3,2),(3,4)]) = true := by decide
theorem part248_checked : part248.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[4,2,3],[(0,2),(3,2),(3,4)]) () part249 part252 part248_key part249_checked part252_checked
theorem part240_key : checkState cert (11,[3,2,3],[(1,2),(3,2),(3,4)]) = true := by decide
theorem part240_checked : part240.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[3,2,3],[(1,2),(3,2),(3,4)]) () part241 part248 part240_key part241_checked part248_checked
theorem part224_key : checkState cert (11,[2,2,3],[(3,2),(3,2),(2,4)]) = true := by decide
theorem part224_checked : part224.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[2,2,3],[(3,2),(3,2),(2,4)]) () part225 part240 part224_key part225_checked part240_checked
theorem part192_key : checkState cert (11,[0,4,6],[(2,2),(3,2),(3,4)]) = true := by decide
theorem part192_checked : part192.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,4,6],[(2,2),(3,2),(3,4)]) () part193 part224 part192_key part193_checked part224_checked
theorem part128_key : checkState cert (10,[2,2,3],[(1,2),(1,2),(5,2)]) = true := by decide
theorem part128_checked : part128.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,2,3],[(1,2),(1,2),(5,2)]) () part129 part192 part128_key part129_checked part192_checked
theorem part0_key : checkState cert (8,[],[(0,4),(2,4)]) = true := by decide
theorem part0_checked : part0.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[],[(0,4),(2,4)]) () part1 part128 part0_key part1_checked part128_checked

theorem graph_checked : check cert = true :=
  check_from_parts cert (by decide) part0_checked
theorem local_checked : checkLocalAll chunkEncoding table cert = true := by decide
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,15,11,24,13,22,17,19,10,3,12,20]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert chunkEncoding table cert graph_checked local_checked m hm)
#print axioms cover
end BB6.Agent2Raw132LCFastBank.L8060
