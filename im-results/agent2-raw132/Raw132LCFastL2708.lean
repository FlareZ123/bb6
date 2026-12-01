import Raw132LCFastBridge
import Raw132RunStackFastChunks
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LCFastBank.L2708
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2RunStackFast BB6.Agent2RunStackEncoding
/-- 1RB1LA1RC0LB0RD0RF0RE1LB1LC---1LF1RA; generated from a finite unbounded-stack closure. -/
def table : PartialMachine := FAR.fromCodes [7,2,11,4,13,21,17,6,10,24,22,3]
def part5 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1],[(0,3),(1,2),(3,4)]) ()
(.node (0,[1],[(0,3),(1,2),(1,2)]) ()
(.node (0,[],[]) ()
.empty
.empty)
(.node (0,[1],[(0,3),(1,2),(1,4)]) ()
.empty
.empty))
(.node (0,[1],[(0,3),(3,4),(1,2)]) ()
(.node (0,[1],[(0,3),(1,4),(2,2)]) ()
.empty
.empty)
.empty))
def part6 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,1],[(0,2),(1,2),(1,2)]) ()
(.node (0,[1],[(0,5)]) ()
(.node (0,[1],[(0,3),(3,4),(3,4)]) ()
.empty
.empty)
.empty)
(.node (0,[1,1],[(0,2),(1,2),(3,4)]) ()
(.node (0,[1,1],[(0,2),(1,2),(1,4)]) ()
.empty
.empty)
.empty))
def part4 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1],[(0,3),(3,4),(2,2)]) () part5 part6
def part8 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,1],[(0,4)]) ()
(.node (0,[1,1],[(0,2),(3,4),(2,2)]) ()
(.node (0,[1,1],[(0,2),(3,4),(1,2)]) ()
.empty
.empty)
(.node (0,[1,1],[(0,2),(3,4),(3,4)]) ()
.empty
.empty))
(.node (0,[1,1,2],[(0,2),(1,2),(1,4)]) ()
(.node (0,[1,1,2],[(0,2),(1,2),(1,2)]) ()
.empty
.empty)
.empty))
def part9 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,1,2],[(0,2),(3,4),(2,2)]) ()
(.node (0,[1,1,2],[(0,2),(3,4),(1,2)]) ()
(.node (0,[1,1,2],[(0,2),(1,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1,1,2],[(0,4),(2,2),(1,2)]) ()
(.node (0,[1,1,2],[(0,2),(3,4),(3,4)]) ()
.empty
.empty)
.empty))
def part7 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,1,2],[(0,2),(1,2),(3,4)]) () part8 part9
def part3 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,1],[(0,2),(1,4),(2,2)]) () part4 part7
def part12 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,1,2],[(2,4),(2,2),(3,4)]) ()
(.node (0,[1,1,2],[(2,4),(1,2)]) ()
(.node (0,[1,1,2],[(0,4),(2,2),(3,4)]) ()
.empty
.empty)
(.node (0,[1,1,2],[(2,4),(2,2),(2,2)]) ()
.empty
.empty))
(.node (0,[1,1,2],[(2,4),(3,4),(2,2)]) ()
(.node (0,[1,1,2],[(2,4),(3,4),(1,2)]) ()
.empty
.empty)
.empty))
def part13 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,1,4],[(1,2),(2,2),(1,2)]) ()
(.node (0,[1,1,4],[(1,2),(1,2)]) ()
(.node (0,[1,1,4],[]) ()
.empty
.empty)
.empty)
(.node (0,[1,1,4],[(1,2),(2,2),(3,4)]) ()
(.node (0,[1,1,4],[(1,2),(2,2),(2,2)]) ()
.empty
.empty)
.empty))
def part11 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,1,2],[(2,4),(3,4),(3,4)]) () part12 part13
def part15 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2],[(0,3)]) ()
(.node (0,[1,1,4],[(1,2),(3,4),(3,4)]) ()
(.node (0,[1,1,4],[(1,2),(3,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1,2,2],[(0,3),(2,2),(2,2)]) ()
(.node (0,[1,2,2],[(0,3),(2,2),(1,2)]) ()
.empty
.empty)
.empty))
def part16 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,3,1],[(1,2),(1,2)]) ()
(.node (0,[1,3,1],[(0,2)]) ()
(.node (0,[1,3],[(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1,3,1],[(1,2),(2,2),(2,2)]) ()
(.node (0,[1,3,1],[(1,2),(2,2),(1,2)]) ()
.empty
.empty)
.empty))
def part14 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2,2],[(0,3),(2,2),(3,4)]) () part15 part16
def part10 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,1,4],[(1,2),(3,4),(1,2)]) () part11 part14
def part2 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,1,2],[(0,4),(2,2),(2,2)]) () part3 part10
def part20 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,3,1],[(2,4),(1,2)]) ()
(.node (0,[1,3,1],[(1,2),(3,4),(2,2)]) ()
(.node (0,[1,3,1],[(1,2),(3,4),(1,2)]) ()
.empty
.empty)
(.node (0,[1,3,1],[(1,2),(3,4),(3,4)]) ()
.empty
.empty))
(.node (0,[1,3,1],[(2,4),(2,2),(3,4)]) ()
(.node (0,[1,3,1],[(2,4),(2,2),(2,2)]) ()
.empty
.empty)
.empty))
def part21 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,3,2],[(0,2),(2,2),(1,2)]) ()
(.node (0,[1,3,1],[(2,4),(3,4),(3,4)]) ()
(.node (0,[1,3,1],[(2,4),(3,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1,3,2],[(0,2),(2,2),(3,4)]) ()
(.node (0,[1,3,2],[(0,2),(2,2),(2,2)]) ()
.empty
.empty)
.empty))
def part19 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,3,1],[(2,4),(3,4),(1,2)]) () part20 part21
def part23 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,3,3],[(1,2),(2,2),(2,2)]) ()
(.node (0,[1,3,3],[(1,2),(2,2),(1,2)]) ()
(.node (0,[1,3,3],[(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1,3,3],[(1,2),(3,4),(1,2)]) ()
(.node (0,[1,3,3],[(1,2),(2,2),(3,4)]) ()
.empty
.empty)
.empty))
def part24 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,3,3],[(2,4),(2,2),(2,2)]) ()
(.node (0,[1,3,3],[(2,4),(1,2)]) ()
(.node (0,[1,3,3],[(1,2),(3,4),(3,4)]) ()
.empty
.empty)
.empty)
(.node (0,[1,3,3],[(2,4),(3,4),(1,2)]) ()
(.node (0,[1,3,3],[(2,4),(2,2),(3,4)]) ()
.empty
.empty)
.empty))
def part22 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,3,3],[(1,2),(3,4),(2,2)]) () part23 part24
def part18 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,3,3],[(0,2)]) () part19 part22
def part27 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2],[(0,3),(2,2),(2,2)]) ()
(.node (0,[2],[(0,3)]) ()
(.node (0,[1,3,3],[(2,4),(3,4),(3,4)]) ()
.empty
.empty)
(.node (0,[2,2],[(0,3),(2,2),(1,2)]) ()
.empty
.empty))
(.node (0,[2,2,2],[(0,3),(2,2),(1,2)]) ()
(.node (0,[2,2],[(0,3),(2,2),(3,4)]) ()
.empty
.empty)
.empty))
def part28 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4],[(0,3),(2,2),(2,2)]) ()
(.node (0,[2,4],[(0,3),(1,2)]) ()
(.node (0,[2,2,2],[(0,3),(2,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4],[(0,3),(3,4),(1,2)]) ()
(.node (0,[2,4],[(0,3),(2,2),(3,4)]) ()
.empty
.empty)
.empty))
def part26 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2],[(0,3),(2,2),(2,2)]) () part27 part28
def part30 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4,1],[(0,3),(2,2),(2,2)]) ()
(.node (0,[2,4,1],[(0,3),(1,2)]) ()
(.node (0,[2,4],[(0,3),(3,4),(3,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,1],[(0,3),(3,4),(1,2)]) ()
(.node (0,[2,4,1],[(0,3),(2,2),(3,4)]) ()
.empty
.empty)
.empty))
def part31 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4,2],[(0,3),(2,2),(2,2)]) ()
(.node (0,[2,4,2],[(0,3),(1,2)]) ()
(.node (0,[2,4,1],[(0,3),(3,4),(3,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,2],[(0,3),(3,4),(1,2)]) ()
(.node (0,[2,4,2],[(0,3),(2,2),(3,4)]) ()
.empty
.empty)
.empty))
def part29 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4,1],[(0,3),(3,4),(2,2)]) () part30 part31
def part25 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4],[(0,3),(3,4),(2,2)]) () part26 part29
def part17 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,3,3],[(2,4),(3,4),(2,2)]) () part18 part25
def part1 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,3,1],[(1,2),(2,2),(3,4)]) () part2 part17
def part36 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4,3],[(0,3),(2,2),(3,4)]) ()
(.node (0,[2,4,3],[(0,3),(1,2)]) ()
(.node (0,[2,4,2],[(0,3),(3,4),(3,4)]) ()
.empty
.empty)
(.node (0,[2,4,3],[(0,3),(2,2),(2,2)]) ()
.empty
.empty))
(.node (0,[2,4,3],[(0,3),(3,4),(2,2)]) ()
(.node (0,[2,4,3],[(0,3),(3,4),(1,2)]) ()
.empty
.empty)
.empty))
def part37 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[3],[(0,3),(1,2),(3,4)]) ()
(.node (0,[3],[(0,3),(1,2),(1,4)]) ()
(.node (0,[3],[(0,3),(1,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (0,[3],[(0,3),(3,4),(1,2)]) ()
(.node (0,[3],[(0,3),(1,4),(2,2)]) ()
.empty
.empty)
.empty))
def part35 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4,3],[(0,3),(3,4),(3,4)]) () part36 part37
def part39 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[3],[(0,5),(2,2),(3,4)]) ()
(.node (0,[3],[(0,5),(2,2),(1,2)]) ()
(.node (0,[3],[(0,3),(3,4),(3,4)]) ()
.empty
.empty)
(.node (0,[3],[(0,5),(2,2),(2,2)]) ()
.empty
.empty))
(.node (0,[3,2],[(0,3),(1,2),(1,2)]) ()
(.node (0,[3,1,4],[(0,3)]) ()
.empty
.empty)
.empty))
def part40 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[3,2],[(0,3),(3,4),(1,2)]) ()
(.node (0,[3,2],[(0,3),(1,4),(2,2)]) ()
(.node (0,[3,2],[(0,3),(1,2),(3,4)]) ()
.empty
.empty)
.empty)
(.node (0,[3,2],[(0,3),(3,4),(3,4)]) ()
(.node (0,[3,2],[(0,3),(3,4),(2,2)]) ()
.empty
.empty)
.empty))
def part38 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[3,2],[(0,3),(1,2),(1,4)]) () part39 part40
def part34 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[3],[(0,3),(3,4),(2,2)]) () part35 part38
def part43 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[3,2,2],[(0,3),(1,2),(1,4)]) ()
(.node (0,[3,2],[(0,5),(2,2),(3,4)]) ()
(.node (0,[3,2],[(0,5),(2,2),(2,2)]) ()
.empty
.empty)
(.node (0,[3,2,2],[(0,3),(1,2),(1,2)]) ()
.empty
.empty))
(.node (0,[3,2,2],[(0,3),(1,4),(2,2)]) ()
(.node (0,[3,2,2],[(0,3),(1,2),(3,4)]) ()
.empty
.empty)
.empty))
def part44 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[3,2,2],[(0,5),(2,2),(1,2)]) ()
(.node (0,[3,2,2],[(0,3),(3,4),(3,4)]) ()
(.node (0,[3,2,2],[(0,3),(3,4),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[3,2,2],[(0,5),(2,2),(3,4)]) ()
(.node (0,[3,2,2],[(0,5),(2,2),(2,2)]) ()
.empty
.empty)
.empty))
def part42 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[3,2,2],[(0,3),(3,4),(1,2)]) () part43 part44
def part46 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,1,2],[(0,3),(3,4),(1,2)]) ()
(.node (0,[4,1,2],[(0,3),(2,2),(3,4)]) ()
(.node (0,[4,1,2],[(0,3),(2,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,1,2],[(0,3),(3,4),(3,4)]) ()
(.node (0,[4,1,2],[(0,3),(3,4),(2,2)]) ()
.empty
.empty)
.empty))
def part47 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,1,4],[(0,3),(3,4),(1,2)]) ()
(.node (0,[4,1,4],[(0,3),(2,2),(3,4)]) ()
(.node (0,[4,1,4],[(0,3),(2,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,1,4],[(0,3),(3,4),(3,4)]) ()
(.node (0,[4,1,4],[(0,3),(3,4),(2,2)]) ()
.empty
.empty)
.empty))
def part45 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,1,4],[(0,3),(2,2),(1,2)]) () part46 part47
def part41 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,1,2],[(0,3),(1,2)]) () part42 part45
def part33 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[3,2],[(0,5),(2,2),(1,2)]) () part34 part41
def part51 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,3,1],[(0,3),(3,4),(1,2)]) ()
(.node (0,[4,3,1],[(0,3),(2,2),(2,2)]) ()
(.node (0,[4,3,1],[(0,3),(2,2),(1,2)]) ()
.empty
.empty)
(.node (0,[4,3,1],[(0,3),(2,2),(3,4)]) ()
.empty
.empty))
(.node (0,[4,3,1],[(0,3),(3,4),(3,4)]) ()
(.node (0,[4,3,1],[(0,3),(3,4),(2,2)]) ()
.empty
.empty)
.empty))
def part52 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,3,3],[(0,3),(2,2),(3,4)]) ()
(.node (0,[4,3,3],[(0,3),(2,2),(2,2)]) ()
(.node (0,[4,3,3],[(0,3),(2,2),(1,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,3,3],[(0,3),(3,4),(2,2)]) ()
(.node (0,[4,3,3],[(0,3),(3,4),(1,2)]) ()
.empty
.empty)
.empty))
def part50 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,3,3],[(0,3),(1,2)]) () part51 part52
def part54 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5],[(0,5),(2,2),(3,4)]) ()
(.node (0,[5],[(0,5),(2,2),(2,2)]) ()
(.node (0,[5],[(0,5),(1,2)]) ()
.empty
.empty)
.empty)
(.node (0,[5],[(0,5),(3,4),(2,2)]) ()
(.node (0,[5],[(0,5),(3,4),(1,2)]) ()
.empty
.empty)
.empty))
def part55 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5,1,4],[(0,5),(2,2),(3,4)]) ()
(.node (0,[5,1,4],[(0,5),(2,2),(2,2)]) ()
(.node (0,[5,1,4],[(0,5),(1,2)]) ()
.empty
.empty)
.empty)
(.node (0,[5,1,4],[(0,5),(3,4),(2,2)]) ()
(.node (0,[5,1,4],[(0,5),(3,4),(1,2)]) ()
.empty
.empty)
.empty))
def part53 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[5],[(0,5),(3,4),(3,4)]) () part54 part55
def part49 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,3,3],[(0,3),(3,4),(3,4)]) () part50 part53
def part58 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5,2],[(0,5),(3,4),(1,2)]) ()
(.node (0,[5,2],[(0,5),(2,2),(2,2)]) ()
(.node (0,[5,2],[(0,5),(1,2)]) ()
.empty
.empty)
(.node (0,[5,2],[(0,5),(2,2),(3,4)]) ()
.empty
.empty))
(.node (0,[5,2],[(0,5),(3,4),(3,4)]) ()
(.node (0,[5,2],[(0,5),(3,4),(2,2)]) ()
.empty
.empty)
.empty))
def part59 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5,2,2],[(0,5),(3,4),(1,2)]) ()
(.node (0,[5,2,2],[(0,5),(2,2),(3,4)]) ()
(.node (0,[5,2,2],[(0,5),(2,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[5,2,2],[(0,5),(3,4),(3,4)]) ()
(.node (0,[5,2,2],[(0,5),(3,4),(2,2)]) ()
.empty
.empty)
.empty))
def part57 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[5,2,2],[(0,5),(1,2)]) () part58 part59
def part61 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5,3,1],[(0,5),(3,4),(1,2)]) ()
(.node (0,[5,3,1],[(0,5),(2,2),(3,4)]) ()
(.node (0,[5,3,1],[(0,5),(2,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[5,3,1],[(0,5),(3,4),(3,4)]) ()
(.node (0,[5,3,1],[(0,5),(3,4),(2,2)]) ()
.empty
.empty)
.empty))
def part62 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5,3,3],[(0,5),(3,4),(1,2)]) ()
(.node (0,[5,3,3],[(0,5),(2,2),(3,4)]) ()
(.node (0,[5,3,3],[(0,5),(2,2),(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[5,3,3],[(0,5),(3,4),(3,4)]) ()
(.node (0,[5,3,3],[(0,5),(3,4),(2,2)]) ()
.empty
.empty)
.empty))
def part60 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[5,3,3],[(0,5),(1,2)]) () part61 part62
def part56 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[5,3,1],[(0,5),(1,2)]) () part57 part60
def part48 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[5,1,4],[(0,5),(3,4),(3,4)]) () part49 part56
def part32 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,3,1],[(0,3),(1,2)]) () part33 part48
def part0 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4,2],[(0,3),(3,4),(2,2)]) () part1 part32

def cert : Certificate := {
  depth := 3
  ctxL := 2
  ctxR := 2
  states := part0
  leftEdges := (.node [2,4,2] [[4,2],[4,2,2]]
(.node [1,3,3] [[3,3,1],[3,3,3]]
(.node [1,2] [[2]]
(.node [1,1] [[1]]
(.node [1] [[]]
(.node [] [[]]
.empty
.empty)
.empty)
(.node [1,1,4] [[1,4],[1,4,2],[1,4,1],[1,4,3]]
(.node [1,1,2] [[1,2],[1,2,2]]
.empty
.empty)
.empty))
(.node [1,3,1] [[3,1,4]]
(.node [1,3] [[3]]
(.node [1,2,2] [[2,2],[2,2,2]]
.empty
.empty)
.empty)
(.node [1,3,2] [[3,2],[3,2,2]]
.empty
.empty)))
(.node [2] [[]]
(.node [1,4,2] [[4,2],[4,2,2]]
(.node [1,4,1] [[4,1,4]]
(.node [1,4] [[4]]
.empty
.empty)
.empty)
(.node [1,4,3] [[4,3,1],[4,3,3]]
.empty
.empty))
(.node [2,4] [[4]]
(.node [2,2,2] [[2,2],[2,2,2]]
(.node [2,2] [[2]]
.empty
.empty)
.empty)
(.node [2,4,1] [[4,1,4]]
.empty
.empty))))
(.node [4,2] [[2]]
(.node [3,3,1] [[3,1,4]]
(.node [3,1,4] [[1,4],[1,4,2],[1,4,1],[1,4,3]]
(.node [3] [[]]
(.node [2,4,3] [[4,3,1],[4,3,3]]
.empty
.empty)
.empty)
(.node [3,2,2] [[2,2],[2,2,2]]
(.node [3,2] [[2]]
.empty
.empty)
.empty))
(.node [4,1,2] [[1,2],[1,2,2]]
(.node [4] [[]]
(.node [3,3,3] [[3,3,1],[3,3,3]]
.empty
.empty)
.empty)
(.node [4,1,4] [[1,4],[1,4,2],[1,4,1],[1,4,3]]
.empty
.empty)))
(.node [5,1,4] [[1,4],[1,4,2],[1,4,1],[1,4,3]]
(.node [4,3,3] [[3,3,1],[3,3,3]]
(.node [4,3,1] [[3,1,4]]
(.node [4,2,2] [[2,2],[2,2,2]]
.empty
.empty)
.empty)
(.node [5] [[]]
.empty
.empty))
(.node [5,3,1] [[3,1,4]]
(.node [5,2,2] [[2,2],[2,2,2]]
(.node [5,2] [[2]]
.empty
.empty)
.empty)
(.node [5,3,3] [[3,3,1],[3,3,3]]
.empty
.empty)))))
  rightEdges := (.node [(0,5),(3,4),(3,4)] [[(3,4),(3,4),(1,2)],[(3,4),(3,4),(3,4)],[(3,4),(3,4),(2,2)]]
(.node [(0,3),(1,4),(2,2)] [[(1,4),(2,2),(1,2)],[(1,4),(2,2),(3,4)],[(1,4),(2,2),(2,2)]]
(.node [(0,2),(2,2),(3,4)] [[(2,2),(3,4),(1,2)],[(2,2),(3,4),(3,4)],[(2,2),(3,4),(2,2)]]
(.node [(0,2),(1,2),(3,4)] [[(1,2),(3,4),(1,2)],[(1,2),(3,4),(3,4)],[(1,2),(3,4),(2,2)]]
(.node [(0,2),(1,2),(1,2)] [[(1,2),(1,2),(1,4)],[(1,2),(1,2),(1,2)],[(1,2),(1,2),(3,4)]]
(.node [(0,2)] [[]]
(.node [] [[]]
.empty
.empty)
.empty)
(.node [(0,2),(1,2),(1,4)] [[(1,2),(1,4),(2,2)]]
.empty
.empty))
(.node [(0,2),(2,2),(1,2)] [[(2,2),(1,2)]]
(.node [(0,2),(1,4),(2,2)] [[(1,4),(2,2),(1,2)],[(1,4),(2,2),(3,4)],[(1,4),(2,2),(2,2)]]
.empty
.empty)
(.node [(0,2),(2,2),(2,2)] [[(2,2),(2,2),(1,2)],[(2,2),(2,2),(3,4)],[(2,2),(2,2),(2,2)]]
.empty
.empty)))
(.node [(0,3),(1,2)] [[(1,2)]]
(.node [(0,2),(3,4),(3,4)] [[(3,4),(3,4),(1,2)],[(3,4),(3,4),(3,4)],[(3,4),(3,4),(2,2)]]
(.node [(0,2),(3,4),(2,2)] [[(3,4),(2,2),(2,2)],[(3,4),(2,2),(3,4)]]
(.node [(0,2),(3,4),(1,2)] [[(3,4),(1,2)]]
.empty
.empty)
.empty)
(.node [(0,3)] [[]]
.empty
.empty))
(.node [(0,3),(1,2),(1,4)] [[(1,2),(1,4),(2,2)]]
(.node [(0,3),(1,2),(1,2)] [[(1,2),(1,2),(1,4)],[(1,2),(1,2),(1,2)],[(1,2),(1,2),(3,4)]]
.empty
.empty)
(.node [(0,3),(1,2),(3,4)] [[(1,2),(3,4),(1,2)],[(1,2),(3,4),(3,4)],[(1,2),(3,4),(2,2)]]
.empty
.empty))))
(.node [(0,4),(2,2),(2,2)] [[(2,2),(2,2),(1,2)],[(2,2),(2,2),(3,4)],[(2,2),(2,2),(2,2)]]
(.node [(0,3),(3,4),(2,2)] [[(3,4),(2,2),(2,2)],[(3,4),(2,2),(3,4)]]
(.node [(0,3),(2,2),(3,4)] [[(2,2),(3,4),(1,2)],[(2,2),(3,4),(3,4)],[(2,2),(3,4),(2,2)]]
(.node [(0,3),(2,2),(2,2)] [[(2,2),(2,2),(1,2)],[(2,2),(2,2),(3,4)],[(2,2),(2,2),(2,2)]]
(.node [(0,3),(2,2),(1,2)] [[(2,2),(1,2)]]
.empty
.empty)
.empty)
(.node [(0,3),(3,4),(1,2)] [[(3,4),(1,2)]]
.empty
.empty))
(.node [(0,4)] [[]]
(.node [(0,3),(3,4),(3,4)] [[(3,4),(3,4),(1,2)],[(3,4),(3,4),(3,4)],[(3,4),(3,4),(2,2)]]
.empty
.empty)
(.node [(0,4),(2,2),(1,2)] [[(2,2),(1,2)]]
.empty
.empty)))
(.node [(0,5),(2,2),(2,2)] [[(2,2),(2,2),(1,2)],[(2,2),(2,2),(3,4)],[(2,2),(2,2),(2,2)]]
(.node [(0,5),(1,2)] [[(1,2)]]
(.node [(0,5)] [[]]
(.node [(0,4),(2,2),(3,4)] [[(2,2),(3,4),(1,2)],[(2,2),(3,4),(3,4)],[(2,2),(3,4),(2,2)]]
.empty
.empty)
.empty)
(.node [(0,5),(2,2),(1,2)] [[(2,2),(1,2)]]
.empty
.empty))
(.node [(0,5),(3,4),(1,2)] [[(3,4),(1,2)]]
(.node [(0,5),(2,2),(3,4)] [[(2,2),(3,4),(1,2)],[(2,2),(3,4),(3,4)],[(2,2),(3,4),(2,2)]]
.empty
.empty)
(.node [(0,5),(3,4),(2,2)] [[(3,4),(2,2),(2,2)],[(3,4),(2,2),(3,4)]]
.empty
.empty)))))
(.node [(2,2),(2,2),(2,2)] [[(2,2),(2,2),(1,2)],[(2,2),(2,2),(3,4)],[(2,2),(2,2),(2,2)]]
(.node [(1,2),(2,2),(3,4)] [[(2,2),(3,4),(1,2)],[(2,2),(3,4),(3,4)],[(2,2),(3,4),(2,2)]]
(.node [(1,2),(1,2),(3,4)] [[(1,2),(3,4),(1,2)],[(1,2),(3,4),(3,4)],[(1,2),(3,4),(2,2)]]
(.node [(1,2),(1,2),(1,2)] [[(1,2),(1,2),(1,4)],[(1,2),(1,2),(1,2)],[(1,2),(1,2),(3,4)]]
(.node [(1,2),(1,2)] [[(1,2)]]
(.node [(1,2)] [[]]
.empty
.empty)
.empty)
(.node [(1,2),(1,2),(1,4)] [[(1,2),(1,4),(2,2)]]
.empty
.empty))
(.node [(1,2),(2,2),(1,2)] [[(2,2),(1,2)]]
(.node [(1,2),(1,4),(2,2)] [[(1,4),(2,2),(1,2)],[(1,4),(2,2),(3,4)],[(1,4),(2,2),(2,2)]]
.empty
.empty)
(.node [(1,2),(2,2),(2,2)] [[(2,2),(2,2),(1,2)],[(2,2),(2,2),(3,4)],[(2,2),(2,2),(2,2)]]
.empty
.empty)))
(.node [(1,4),(2,2),(2,2)] [[(2,2),(2,2),(1,2)],[(2,2),(2,2),(3,4)],[(2,2),(2,2),(2,2)]]
(.node [(1,2),(3,4),(3,4)] [[(3,4),(3,4),(1,2)],[(3,4),(3,4),(3,4)],[(3,4),(3,4),(2,2)]]
(.node [(1,2),(3,4),(2,2)] [[(3,4),(2,2),(2,2)],[(3,4),(2,2),(3,4)]]
(.node [(1,2),(3,4),(1,2)] [[(3,4),(1,2)]]
.empty
.empty)
.empty)
(.node [(1,4),(2,2),(1,2)] [[(2,2),(1,2)]]
.empty
.empty))
(.node [(2,2),(1,2)] [[(1,2)]]
(.node [(1,4),(2,2),(3,4)] [[(2,2),(3,4),(1,2)],[(2,2),(3,4),(3,4)],[(2,2),(3,4),(2,2)]]
.empty
.empty)
(.node [(2,2),(2,2),(1,2)] [[(2,2),(1,2)]]
.empty
.empty))))
(.node [(2,4),(3,4),(2,2)] [[(3,4),(2,2),(2,2)],[(3,4),(2,2),(3,4)]]
(.node [(2,4),(1,2)] [[(1,2)]]
(.node [(2,2),(3,4),(2,2)] [[(3,4),(2,2),(2,2)],[(3,4),(2,2),(3,4)]]
(.node [(2,2),(3,4),(1,2)] [[(3,4),(1,2)]]
(.node [(2,2),(2,2),(3,4)] [[(2,2),(3,4),(1,2)],[(2,2),(3,4),(3,4)],[(2,2),(3,4),(2,2)]]
.empty
.empty)
.empty)
(.node [(2,2),(3,4),(3,4)] [[(3,4),(3,4),(1,2)],[(3,4),(3,4),(3,4)],[(3,4),(3,4),(2,2)]]
.empty
.empty))
(.node [(2,4),(2,2),(3,4)] [[(2,2),(3,4),(1,2)],[(2,2),(3,4),(3,4)],[(2,2),(3,4),(2,2)]]
(.node [(2,4),(2,2),(2,2)] [[(2,2),(2,2),(1,2)],[(2,2),(2,2),(3,4)],[(2,2),(2,2),(2,2)]]
.empty
.empty)
(.node [(2,4),(3,4),(1,2)] [[(3,4),(1,2)]]
.empty
.empty)))
(.node [(3,4),(2,2),(3,4)] [[(2,2),(3,4),(1,2)],[(2,2),(3,4),(3,4)],[(2,2),(3,4),(2,2)]]
(.node [(3,4),(1,2)] [[(1,2)]]
(.node [(2,4),(3,4),(3,4)] [[(3,4),(3,4),(1,2)],[(3,4),(3,4),(3,4)],[(3,4),(3,4),(2,2)]]
.empty
.empty)
(.node [(3,4),(2,2),(2,2)] [[(2,2),(2,2),(1,2)],[(2,2),(2,2),(3,4)],[(2,2),(2,2),(2,2)]]
.empty
.empty))
(.node [(3,4),(3,4),(2,2)] [[(3,4),(2,2),(2,2)],[(3,4),(2,2),(3,4)]]
(.node [(3,4),(3,4),(1,2)] [[(3,4),(1,2)]]
.empty
.empty)
(.node [(3,4),(3,4),(3,4)] [[(3,4),(3,4),(1,2)],[(3,4),(3,4),(3,4)],[(3,4),(3,4),(2,2)]]
.empty
.empty))))))
  plans := (.node (0,[2,4],[(0,3),(1,2)]) ⟨0,2,2,[5],[(0,5),(1,2)],18⟩
(.node (0,[1,1],[(2,4),(1,2)]) ⟨0,2,2,[4,1],[(0,3),(1,2)],9⟩
(.node (0,[1,1],[(0,2),(1,4)]) ⟨0,2,2,[1,1,2],[(0,4)],13⟩
(.node (0,[1],[(0,3),(3,4)]) ⟨0,2,2,[1,1],[(0,2),(3,4)],15⟩
(.node (0,[1],[(0,3),(1,2)]) ⟨0,2,2,[1,1],[(0,2),(1,2)],15⟩
(.node (0,[],[]) ⟨0,2,2,[2],[(0,3)],14⟩
.empty
.empty)
(.node (0,[1],[(0,3),(1,4)]) ⟨0,2,2,[1,1],[(0,2),(1,4)],15⟩
.empty
.empty))
(.node (0,[1,1],[]) ⟨0,2,2,[3,1],[(0,3)],14⟩
(.node (0,[1],[(0,5)]) ⟨0,2,2,[1,1],[(0,4)],15⟩
.empty
.empty)
(.node (0,[1,1],[(0,2),(1,2)]) ⟨0,2,2,[1,1,2],[(0,2)],13⟩
.empty
.empty)))
(.node (0,[1,1],[(1,2),(1,2)]) ⟨0,2,2,[1,3,1],[(0,2)],4⟩
(.node (0,[1,1],[(0,4)]) ⟨0,2,2,[1,2],[(0,3)],15⟩
(.node (0,[1,1],[(0,2),(3,4)]) ⟨0,2,2,[1,1,2],[(2,4)],13⟩
.empty
.empty)
(.node (0,[1,1],[(0,4),(2,2)]) ⟨0,2,2,[1,2],[(0,3),(2,2)],15⟩
.empty
.empty))
(.node (0,[1,1],[(1,2),(3,4)]) ⟨0,2,2,[1,3,1],[(2,4)],4⟩
(.node (0,[1,1],[(1,2),(2,2)]) ⟨0,2,2,[1,3,1],[(1,2)],4⟩
.empty
.empty)
.empty)))
(.node (0,[1,3],[(1,2),(2,2)]) ⟨0,2,2,[1,3,3],[(1,2)],4⟩
(.node (0,[1,2],[(0,3),(2,2)]) ⟨0,2,2,[1,3],[(0,2),(2,2)],15⟩
(.node (0,[1,1],[(2,4),(3,4)]) ⟨0,2,2,[4,1],[(0,3),(3,4)],9⟩
(.node (0,[1,1],[(2,4),(2,2)]) ⟨0,2,2,[4,1],[(0,3),(2,2)],9⟩
.empty
.empty)
(.node (0,[1,2],[(0,3)]) ⟨0,2,2,[1,3],[(0,2)],15⟩
.empty
.empty))
(.node (0,[1,3],[(0,2),(2,2)]) ⟨0,2,2,[1,1,4],[(1,2)],13⟩
(.node (0,[1,3],[(0,2)]) ⟨0,2,2,[1,1,4],[],13⟩
.empty
.empty)
(.node (0,[1,3],[(1,2),(1,2)]) ⟨0,2,2,[1,3,3],[(0,2)],4⟩
.empty
.empty)))
(.node (0,[1,3],[(2,4),(3,4)]) ⟨0,2,2,[4,3],[(0,3),(3,4)],9⟩
(.node (0,[1,3],[(2,4),(1,2)]) ⟨0,2,2,[4,3],[(0,3),(1,2)],9⟩
(.node (0,[1,3],[(1,2),(3,4)]) ⟨0,2,2,[1,3,3],[(2,4)],4⟩
.empty
.empty)
(.node (0,[1,3],[(2,4),(2,2)]) ⟨0,2,2,[4,3],[(0,3),(2,2)],9⟩
.empty
.empty))
(.node (0,[2,2],[(0,3),(2,2)]) ⟨0,2,2,[3],[(0,5),(2,2)],18⟩
(.node (0,[2],[(0,3)]) ⟨0,2,2,[1],[(0,5)],18⟩
.empty
.empty)
.empty))))
(.node (0,[4,3],[(0,3),(1,2)]) ⟨0,2,2,[4],[(0,3),(2,2),(1,2)],20⟩
(.node (0,[3,2],[(0,3),(1,2)]) ⟨0,2,2,[3],[(0,3),(1,2),(1,2)],19⟩
(.node (0,[3],[(0,3),(1,4)]) ⟨0,2,2,[1],[(0,3),(1,2),(1,4)],19⟩
(.node (0,[2,4],[(0,3),(3,4)]) ⟨0,2,2,[5],[(0,5),(3,4)],18⟩
(.node (0,[2,4],[(0,3),(2,2)]) ⟨0,2,2,[5],[(0,5),(2,2)],18⟩
.empty
.empty)
(.node (0,[3],[(0,3),(1,2)]) ⟨0,2,2,[1],[(0,3),(1,2),(1,2)],19⟩
.empty
.empty))
(.node (0,[3],[(0,5),(2,2)]) ⟨0,2,2,[1],[(0,3),(1,4),(2,2)],19⟩
(.node (0,[3],[(0,3),(3,4)]) ⟨0,2,2,[1],[(0,3),(1,2),(3,4)],19⟩
.empty
.empty)
(.node (0,[3,1],[(0,3)]) ⟨0,2,2,[2],[(0,3),(1,2)],19⟩
.empty
.empty)))
(.node (0,[4,1],[(0,3),(1,2)]) ⟨0,2,2,[2],[(0,3),(2,2),(1,2)],20⟩
(.node (0,[3,2],[(0,3),(3,4)]) ⟨0,2,2,[3],[(0,3),(1,2),(3,4)],19⟩
(.node (0,[3,2],[(0,3),(1,4)]) ⟨0,2,2,[3],[(0,3),(1,2),(1,4)],19⟩
.empty
.empty)
(.node (0,[3,2],[(0,5),(2,2)]) ⟨0,2,2,[3],[(0,3),(1,4),(2,2)],19⟩
.empty
.empty))
(.node (0,[4,1],[(0,3),(3,4)]) ⟨0,2,2,[2],[(0,3),(2,2),(3,4)],20⟩
(.node (0,[4,1],[(0,3),(2,2)]) ⟨0,2,2,[2],[(0,3),(2,2),(2,2)],20⟩
.empty
.empty)
.empty)))
(.node (0,[5,1],[(0,5),(3,4)]) ⟨0,2,2,[2],[(0,3),(3,4),(3,4)],21⟩
(.node (0,[5],[(0,5),(2,2)]) ⟨0,2,2,[1],[(0,3),(3,4),(2,2)],21⟩
(.node (0,[4,3],[(0,3),(3,4)]) ⟨0,2,2,[4],[(0,3),(2,2),(3,4)],20⟩
(.node (0,[4,3],[(0,3),(2,2)]) ⟨0,2,2,[4],[(0,3),(2,2),(2,2)],20⟩
.empty
.empty)
(.node (0,[5],[(0,5),(1,2)]) ⟨0,2,2,[1],[(0,3),(3,4),(1,2)],21⟩
.empty
.empty))
(.node (0,[5,1],[(0,5),(1,2)]) ⟨0,2,2,[2],[(0,3),(3,4),(1,2)],21⟩
(.node (0,[5],[(0,5),(3,4)]) ⟨0,2,2,[1],[(0,3),(3,4),(3,4)],21⟩
.empty
.empty)
(.node (0,[5,1],[(0,5),(2,2)]) ⟨0,2,2,[2],[(0,3),(3,4),(2,2)],21⟩
.empty
.empty)))
(.node (0,[5,3],[(0,5),(1,2)]) ⟨0,2,2,[4],[(0,3),(3,4),(1,2)],21⟩
(.node (0,[5,2],[(0,5),(2,2)]) ⟨0,2,2,[3],[(0,3),(3,4),(2,2)],21⟩
(.node (0,[5,2],[(0,5),(1,2)]) ⟨0,2,2,[3],[(0,3),(3,4),(1,2)],21⟩
.empty
.empty)
(.node (0,[5,2],[(0,5),(3,4)]) ⟨0,2,2,[3],[(0,3),(3,4),(3,4)],21⟩
.empty
.empty))
(.node (0,[5,3],[(0,5),(3,4)]) ⟨0,2,2,[4],[(0,3),(3,4),(3,4)],21⟩
(.node (0,[5,3],[(0,5),(2,2)]) ⟨0,2,2,[4],[(0,3),(3,4),(2,2)],21⟩
.empty
.empty)
.empty)))))
}
theorem part5_checked : part5.all (fun s _ => checkState cert s) = true := by decide
theorem part6_checked : part6.all (fun s _ => checkState cert s) = true := by decide
theorem part4_key : checkState cert (0,[1],[(0,3),(3,4),(2,2)]) = true := by decide
theorem part4_checked : part4.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1],[(0,3),(3,4),(2,2)]) () part5 part6 part4_key part5_checked part6_checked
theorem part8_checked : part8.all (fun s _ => checkState cert s) = true := by decide
theorem part9_checked : part9.all (fun s _ => checkState cert s) = true := by decide
theorem part7_key : checkState cert (0,[1,1,2],[(0,2),(1,2),(3,4)]) = true := by decide
theorem part7_checked : part7.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,1,2],[(0,2),(1,2),(3,4)]) () part8 part9 part7_key part8_checked part9_checked
theorem part3_key : checkState cert (0,[1,1],[(0,2),(1,4),(2,2)]) = true := by decide
theorem part3_checked : part3.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,1],[(0,2),(1,4),(2,2)]) () part4 part7 part3_key part4_checked part7_checked
theorem part12_checked : part12.all (fun s _ => checkState cert s) = true := by decide
theorem part13_checked : part13.all (fun s _ => checkState cert s) = true := by decide
theorem part11_key : checkState cert (0,[1,1,2],[(2,4),(3,4),(3,4)]) = true := by decide
theorem part11_checked : part11.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,1,2],[(2,4),(3,4),(3,4)]) () part12 part13 part11_key part12_checked part13_checked
theorem part15_checked : part15.all (fun s _ => checkState cert s) = true := by decide
theorem part16_checked : part16.all (fun s _ => checkState cert s) = true := by decide
theorem part14_key : checkState cert (0,[1,2,2],[(0,3),(2,2),(3,4)]) = true := by decide
theorem part14_checked : part14.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2,2],[(0,3),(2,2),(3,4)]) () part15 part16 part14_key part15_checked part16_checked
theorem part10_key : checkState cert (0,[1,1,4],[(1,2),(3,4),(1,2)]) = true := by decide
theorem part10_checked : part10.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,1,4],[(1,2),(3,4),(1,2)]) () part11 part14 part10_key part11_checked part14_checked
theorem part2_key : checkState cert (0,[1,1,2],[(0,4),(2,2),(2,2)]) = true := by decide
theorem part2_checked : part2.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,1,2],[(0,4),(2,2),(2,2)]) () part3 part10 part2_key part3_checked part10_checked
theorem part20_checked : part20.all (fun s _ => checkState cert s) = true := by decide
theorem part21_checked : part21.all (fun s _ => checkState cert s) = true := by decide
theorem part19_key : checkState cert (0,[1,3,1],[(2,4),(3,4),(1,2)]) = true := by decide
theorem part19_checked : part19.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,3,1],[(2,4),(3,4),(1,2)]) () part20 part21 part19_key part20_checked part21_checked
theorem part23_checked : part23.all (fun s _ => checkState cert s) = true := by decide
theorem part24_checked : part24.all (fun s _ => checkState cert s) = true := by decide
theorem part22_key : checkState cert (0,[1,3,3],[(1,2),(3,4),(2,2)]) = true := by decide
theorem part22_checked : part22.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,3,3],[(1,2),(3,4),(2,2)]) () part23 part24 part22_key part23_checked part24_checked
theorem part18_key : checkState cert (0,[1,3,3],[(0,2)]) = true := by decide
theorem part18_checked : part18.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,3,3],[(0,2)]) () part19 part22 part18_key part19_checked part22_checked
theorem part27_checked : part27.all (fun s _ => checkState cert s) = true := by decide
theorem part28_checked : part28.all (fun s _ => checkState cert s) = true := by decide
theorem part26_key : checkState cert (0,[2,2,2],[(0,3),(2,2),(2,2)]) = true := by decide
theorem part26_checked : part26.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2],[(0,3),(2,2),(2,2)]) () part27 part28 part26_key part27_checked part28_checked
theorem part30_checked : part30.all (fun s _ => checkState cert s) = true := by decide
theorem part31_checked : part31.all (fun s _ => checkState cert s) = true := by decide
theorem part29_key : checkState cert (0,[2,4,1],[(0,3),(3,4),(2,2)]) = true := by decide
theorem part29_checked : part29.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4,1],[(0,3),(3,4),(2,2)]) () part30 part31 part29_key part30_checked part31_checked
theorem part25_key : checkState cert (0,[2,4],[(0,3),(3,4),(2,2)]) = true := by decide
theorem part25_checked : part25.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4],[(0,3),(3,4),(2,2)]) () part26 part29 part25_key part26_checked part29_checked
theorem part17_key : checkState cert (0,[1,3,3],[(2,4),(3,4),(2,2)]) = true := by decide
theorem part17_checked : part17.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,3,3],[(2,4),(3,4),(2,2)]) () part18 part25 part17_key part18_checked part25_checked
theorem part1_key : checkState cert (0,[1,3,1],[(1,2),(2,2),(3,4)]) = true := by decide
theorem part1_checked : part1.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,3,1],[(1,2),(2,2),(3,4)]) () part2 part17 part1_key part2_checked part17_checked
theorem part36_checked : part36.all (fun s _ => checkState cert s) = true := by decide
theorem part37_checked : part37.all (fun s _ => checkState cert s) = true := by decide
theorem part35_key : checkState cert (0,[2,4,3],[(0,3),(3,4),(3,4)]) = true := by decide
theorem part35_checked : part35.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4,3],[(0,3),(3,4),(3,4)]) () part36 part37 part35_key part36_checked part37_checked
theorem part39_checked : part39.all (fun s _ => checkState cert s) = true := by decide
theorem part40_checked : part40.all (fun s _ => checkState cert s) = true := by decide
theorem part38_key : checkState cert (0,[3,2],[(0,3),(1,2),(1,4)]) = true := by decide
theorem part38_checked : part38.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[3,2],[(0,3),(1,2),(1,4)]) () part39 part40 part38_key part39_checked part40_checked
theorem part34_key : checkState cert (0,[3],[(0,3),(3,4),(2,2)]) = true := by decide
theorem part34_checked : part34.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[3],[(0,3),(3,4),(2,2)]) () part35 part38 part34_key part35_checked part38_checked
theorem part43_checked : part43.all (fun s _ => checkState cert s) = true := by decide
theorem part44_checked : part44.all (fun s _ => checkState cert s) = true := by decide
theorem part42_key : checkState cert (0,[3,2,2],[(0,3),(3,4),(1,2)]) = true := by decide
theorem part42_checked : part42.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[3,2,2],[(0,3),(3,4),(1,2)]) () part43 part44 part42_key part43_checked part44_checked
theorem part46_checked : part46.all (fun s _ => checkState cert s) = true := by decide
theorem part47_checked : part47.all (fun s _ => checkState cert s) = true := by decide
theorem part45_key : checkState cert (0,[4,1,4],[(0,3),(2,2),(1,2)]) = true := by decide
theorem part45_checked : part45.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,1,4],[(0,3),(2,2),(1,2)]) () part46 part47 part45_key part46_checked part47_checked
theorem part41_key : checkState cert (0,[4,1,2],[(0,3),(1,2)]) = true := by decide
theorem part41_checked : part41.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,1,2],[(0,3),(1,2)]) () part42 part45 part41_key part42_checked part45_checked
theorem part33_key : checkState cert (0,[3,2],[(0,5),(2,2),(1,2)]) = true := by decide
theorem part33_checked : part33.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[3,2],[(0,5),(2,2),(1,2)]) () part34 part41 part33_key part34_checked part41_checked
theorem part51_checked : part51.all (fun s _ => checkState cert s) = true := by decide
theorem part52_checked : part52.all (fun s _ => checkState cert s) = true := by decide
theorem part50_key : checkState cert (0,[4,3,3],[(0,3),(1,2)]) = true := by decide
theorem part50_checked : part50.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,3,3],[(0,3),(1,2)]) () part51 part52 part50_key part51_checked part52_checked
theorem part54_checked : part54.all (fun s _ => checkState cert s) = true := by decide
theorem part55_checked : part55.all (fun s _ => checkState cert s) = true := by decide
theorem part53_key : checkState cert (0,[5],[(0,5),(3,4),(3,4)]) = true := by decide
theorem part53_checked : part53.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[5],[(0,5),(3,4),(3,4)]) () part54 part55 part53_key part54_checked part55_checked
theorem part49_key : checkState cert (0,[4,3,3],[(0,3),(3,4),(3,4)]) = true := by decide
theorem part49_checked : part49.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,3,3],[(0,3),(3,4),(3,4)]) () part50 part53 part49_key part50_checked part53_checked
theorem part58_checked : part58.all (fun s _ => checkState cert s) = true := by decide
theorem part59_checked : part59.all (fun s _ => checkState cert s) = true := by decide
theorem part57_key : checkState cert (0,[5,2,2],[(0,5),(1,2)]) = true := by decide
theorem part57_checked : part57.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[5,2,2],[(0,5),(1,2)]) () part58 part59 part57_key part58_checked part59_checked
theorem part61_checked : part61.all (fun s _ => checkState cert s) = true := by decide
theorem part62_checked : part62.all (fun s _ => checkState cert s) = true := by decide
theorem part60_key : checkState cert (0,[5,3,3],[(0,5),(1,2)]) = true := by decide
theorem part60_checked : part60.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[5,3,3],[(0,5),(1,2)]) () part61 part62 part60_key part61_checked part62_checked
theorem part56_key : checkState cert (0,[5,3,1],[(0,5),(1,2)]) = true := by decide
theorem part56_checked : part56.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[5,3,1],[(0,5),(1,2)]) () part57 part60 part56_key part57_checked part60_checked
theorem part48_key : checkState cert (0,[5,1,4],[(0,5),(3,4),(3,4)]) = true := by decide
theorem part48_checked : part48.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[5,1,4],[(0,5),(3,4),(3,4)]) () part49 part56 part48_key part49_checked part56_checked
theorem part32_key : checkState cert (0,[4,3,1],[(0,3),(1,2)]) = true := by decide
theorem part32_checked : part32.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,3,1],[(0,3),(1,2)]) () part33 part48 part32_key part33_checked part48_checked
theorem part0_key : checkState cert (0,[2,4,2],[(0,3),(3,4),(2,2)]) = true := by decide
theorem part0_checked : part0.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4,2],[(0,3),(3,4),(2,2)]) () part1 part32 part0_key part1_checked part32_checked

theorem graph_checked : check cert = true :=
  check_from_parts cert (by decide) part0_checked
theorem local_checked : checkLocalAll chunkEncoding table cert = true := by decide
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,2,11,4,13,21,17,6,10,24,22,3]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert chunkEncoding table cert graph_checked local_checked m hm)
#print axioms cover
end BB6.Agent2Raw132LCFastBank.L2708
