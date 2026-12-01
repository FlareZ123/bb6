import Raw132LCFastBridge
import Raw132RunStackFastChunks
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LCFastBank.L5106
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2RunStackFast BB6.Agent2RunStackEncoding
/-- 1RB0LA1RC0LD0RD1LA0RE1RF1LC---1LC0RF; generated from a finite unbounded-stack closure. -/
def table : PartialMachine := FAR.fromCodes [7,0,11,12,13,2,17,23,10,24,10,21]
def part9 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[],[(2,3),(0,1),(1,3),(0,3),(0,2)]) ()
(.node (0,[],[(2,3),(0,1)]) ()
(.node (0,[],[]) ()
.empty
.empty)
(.node (0,[],[(2,3),(0,1),(1,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[],[(4,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (0,[],[(2,3),(0,1),(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part10 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[],[(4,3),(0,3),(0,2)]) ()
(.node (0,[],[(4,3),(0,2)]) ()
(.node (0,[],[(4,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[],[(4,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[],[(4,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[],[(4,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part8 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[],[(4,3),(0,1),(2,3),(0,3),(0,2)]) () part9 part10
def part12 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[],[(6,3),(0,3),(0,2)]) ()
(.node (0,[],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[],[(4,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[],[(6,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[],[(6,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[],[(6,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part13 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,0,0],[(0,3)]) ()
(.node (0,[],[(6,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[],[(6,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,0,0,0,0],[(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,0,0,0],[(0,3),(0,2)]) ()
(.node (0,[0,0,0,0,0],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part11 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[],[(6,3),(0,3),(0,3),(0,2)]) () part12 part13
def part7 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[],[(4,3),(0,3),(0,3),(0,2)]) () part8 part11
def part16 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,0,0,0],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,0,0,0],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,0,0,0,0],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part17 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,0,1],[(0,3),(0,2)]) ()
(.node (0,[0,0,0,0,1],[(0,3)]) ()
(.node (0,[0,0,0,0,1],[(0,2)]) ()
.empty
.empty)
(.node (0,[0,0,0,0,1],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[0,0,0,0,1],[(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,0,0,1],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part15 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part16 part17
def part19 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,0,0,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,0,1,0],[(0,3)]) ()
(.node (0,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part20 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,1,0],[(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,0,1,0],[(0,3),(0,3)]) ()
(.node (0,[0,0,0,1,0],[(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[0,0,0,1,0],[(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,0,1,0],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part18 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,1,0],[(0,3),(0,1)]) () part19 part20
def part14 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,0,1],[(0,3),(0,3),(0,2)]) () part15 part18
def part6 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,0,0],[(0,3),(0,3)]) () part7 part14
def part24 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,1,2],[(0,3)]) ()
(.node (0,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[0,0,0,1,2],[(0,3),(0,2)]) ()
(.node (0,[0,0,0,1,2],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part25 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part23 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,1,2],[(0,3),(0,3)]) () part24 part25
def part27 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,1,4],[(0,3),(0,3)]) ()
(.node (0,[0,0,0,1,4],[(0,3),(0,1)]) ()
(.node (0,[0,0,0,1,4],[(0,3)]) ()
.empty
.empty)
(.node (0,[0,0,0,1,4],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,0,1,4],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,0,1,4],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part28 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,0,0,1,5],[(0,3),(0,1)]) ()
(.node (0,[0,0,0,1,5],[(0,3)]) ()
.empty
.empty)
.empty))
def part26 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,1,4],[(0,3),(0,3),(0,3)]) () part27 part28
def part22 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part23 part26
def part31 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,0,1,5],[(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,0,1,5],[(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,0,1,5],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,0,0,1,5],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part32 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,0,0],[(0,3),(0,3)]) ()
(.node (0,[0,0,1,0,0],[(0,3),(0,1)]) ()
(.node (0,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,0,1,0,0],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,1,0,0],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,1,0,0],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part30 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,3)]) () part31 part32
def part34 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,0,1,0,2],[(0,3),(0,2)]) ()
(.node (0,[0,0,1,0,2],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part35 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,0,2],[(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,1,0,2],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,1,0,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part33 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,0,2],[(0,3),(0,3)]) () part34 part35
def part29 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,0,0],[(0,3),(0,3),(0,3)]) () part30 part33
def part21 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,1,5],[(0,3),(0,2)]) () part22 part29
def part5 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) () part6 part21
def part40 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,0,3],[(0,3),(0,3)]) ()
(.node (0,[0,0,1,0,3],[(0,3),(0,1)]) ()
(.node (0,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,0,1,0,3],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,1,0,3],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,1,0,3],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part41 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,0,1,2],[(0,3),(0,1)]) ()
(.node (0,[0,0,1,2],[(0,2)]) ()
.empty
.empty)
.empty))
def part39 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,0,3],[(0,3),(0,3),(0,3)]) () part40 part41
def part43 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part44 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,2],[(1,3),(0,3),(0,3)]) ()
(.node (0,[0,0,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,0,1,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part42 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part43 part44
def part38 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,2],[(0,3),(0,2)]) () part39 part42
def part47 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,2,1],[(0,3),(0,2)]) ()
(.node (0,[0,0,1,2,1],[(0,2)]) ()
(.node (0,[0,0,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,0,1,2,1],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[0,0,1,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,2,1],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part48 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,1,2,1],[(1,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part46 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,2,1],[(0,3),(0,3),(0,2)]) () part47 part48
def part50 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,2,1],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,0,1,4],[(0,3),(0,1)]) ()
(.node (0,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part51 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,4],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,0,1,4],[(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,4],[(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (0,[0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part49 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,4],[(0,3),(0,2)]) () part50 part51
def part45 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,2,1],[(1,3),(0,3),(0,2)]) () part46 part49
def part37 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,2],[(1,3),(0,3),(0,3),(0,3)]) () part38 part45
def part55 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,5,2],[(0,3),(0,2)]) ()
(.node (0,[0,0,1,4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,4],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,0,1,5,2],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[0,0,1,5,2],[(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,5,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part56 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,0,1,5,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,1,0,0,1],[(0,3),(0,2)]) ()
(.node (0,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part54 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,5,2],[(0,3),(0,3),(0,2)]) () part55 part56
def part58 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,0,0,1],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,0,0,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,1,0,0,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part59 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,0,2],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,0,2],[(0,3),(0,3)]) ()
(.node (0,[0,1,0,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[0,1,0,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,0,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part57 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part58 part59
def part53 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,0,0,1],[(0,3),(0,3)]) () part54 part57
def part62 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,0,3,2],[(0,3),(0,3)]) ()
(.node (0,[0,1,0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,0,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,1,0,3,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,1,0,3,2],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,0,3,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part63 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,1,2],[(0,3),(0,2)]) ()
(.node (0,[0,1,2],[(0,3)]) ()
.empty
.empty)
.empty))
def part61 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,0,3,2],[(0,3),(0,3),(0,3)]) () part62 part63
def part65 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part66 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,2],[(2,3),(0,3),(0,3)]) ()
(.node (0,[0,1,2],[(2,3),(0,3),(0,2)]) ()
(.node (0,[0,1,2],[(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[0,1,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part64 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part65 part66
def part60 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,2],[(0,3),(0,3)]) () part61 part64
def part52 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) () part53 part60
def part36 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) () part37 part52
def part4 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,3)]) () part5 part36
def part72 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,2,1,2],[(0,3),(0,3)]) ()
(.node (0,[0,1,2,1,2],[(0,3)]) ()
(.node (0,[0,1,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,1,2,1,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,1,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part73 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,1,2,1,2],[(2,3),(0,3),(0,2)]) ()
(.node (0,[0,1,2,1,2],[(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part71 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,2,1,2],[(0,3),(0,3),(0,3)]) () part72 part73
def part75 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,2,1,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,2,1,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,2,1,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,1,2,1,2],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,1,4],[(0,3),(0,3)]) ()
(.node (0,[0,1,4],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part76 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,4],[(0,3),(0,3),(0,3)]) ()
(.node (0,[0,1,4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[0,1,4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,4],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part74 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,4],[(0,3),(0,3),(0,1)]) () part75 part76
def part70 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,2,1,2],[(2,3),(0,3),(0,3)]) () part71 part74
def part79 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,5,2],[(0,3),(0,3),(0,3)]) ()
(.node (0,[0,1,5,2],[(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,5,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[0,1,5,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[0,1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part80 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,1,5,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (0,[0,1,5,2,1],[(0,3),(0,2)]) ()
(.node (0,[0,1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,1,5,2,1],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,1,5,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (0,[0,1,5,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part78 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,5,2],[(0,3),(0,3),(0,3),(0,3)]) () part79 part80
def part82 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2],[(0,2)]) ()
(.node (0,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[0,2],[(0,2),(1,3),(0,3),(0,2)]) ()
(.node (0,[0,2],[(0,2),(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part83 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2],[(0,2),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,2],[(0,2),(1,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,2],[(0,2),(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2],[(1,3),(0,3),(0,2)]) ()
(.node (0,[0,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part81 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2],[(0,2),(1,3),(0,3),(0,3)]) () part82 part83
def part77 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1)]) () part78 part81
def part69 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,5,2],[(0,3),(0,2)]) () part70 part77
def part87 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,3,2],[(1,3),(0,3),(0,2)]) ()
(.node (0,[0,3,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part88 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,3,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,3,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,3,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,3,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,3,2,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (0,[0,3,2,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part86 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,3,2],[(1,3),(0,3),(0,3)]) () part87 part88
def part90 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,4],[(0,2),(2,3),(0,3),(0,2)]) ()
(.node (0,[0,4],[(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part91 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,4,1,2],[(0,2),(2,3),(0,3),(0,1)]) ()
(.node (0,[0,4],[(0,2),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[0,4],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[0,4],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3)]) ()
(.node (0,[0,4,1,2],[(0,2),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part89 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,4],[(0,2),(2,3),(0,3),(0,3)]) () part90 part91
def part85 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,3,2,1,2],[(1,3),(0,3),(0,3)]) () part86 part89
def part94 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,2)]) ()
(.node (0,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part95 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (0,[1,0,0,1,2],[(0,3),(0,3)]) ()
(.node (0,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[1,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part93 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part94 part95
def part97 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,0,2],[(0,3),(0,3),(0,1)]) ()
(.node (0,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[1,0,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[1,0,2],[(0,3),(0,3),(0,3)]) ()
(.node (0,[1,0,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part98 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,0,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[1,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[1,0,3,2],[(0,3),(0,3),(0,1)]) ()
(.node (0,[1,0,3,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part96 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,0,2],[(0,3),(0,3),(0,3),(0,1)]) () part97 part98
def part92 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part93 part96
def part84 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) () part85 part92
def part68 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2],[(1,3),(0,3),(0,3)]) () part69 part84
def part103 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,0,3,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[1,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,0,3,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[1,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[1,0,3,2,1],[(0,3),(0,3)]) ()
(.node (0,[1,0,3,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part104 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[1,0,3,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (0,[1,0,3,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part102 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,0,3,2,1],[(0,3),(0,3),(0,1)]) () part103 part104
def part106 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2],[(0,3),(0,3),(0,3)]) ()
(.node (0,[1,2],[(0,3),(0,3),(0,1)]) ()
(.node (0,[1,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part107 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2],[(4,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (0,[1,2],[(4,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (0,[1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[1,2],[(4,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[1,2],[(4,3),(0,3),(0,1)]) ()
(.node (0,[1,2],[(4,3),(0,2)]) ()
.empty
.empty)
.empty))
def part105 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2],[(0,3),(0,3),(0,3),(0,3)]) () part106 part107
def part101 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2],[(0,3),(0,1)]) () part102 part105
def part110 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2],[(4,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[1,2],[(4,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,2],[(4,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[1,2],[(4,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[1,2,1,2],[(0,3),(0,1)]) ()
(.node (0,[1,2],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part111 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (0,[1,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[1,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[1,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part109 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2,1,2],[(0,3),(0,3)]) () part110 part111
def part113 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2,1,2],[(4,3),(0,2)]) ()
(.node (0,[1,2,1,2],[(4,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (0,[1,2,1,2],[(4,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[1,2,1,2],[(4,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[1,2,1,2],[(4,3),(0,3),(0,2)]) ()
(.node (0,[1,2,1,2],[(4,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part114 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2,1,2],[(4,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[1,2,1,2],[(4,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[1,2,1,2],[(4,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[1,2,1,2,1],[(0,3),(0,1)]) ()
(.node (0,[1,2,1,2],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part112 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2,1,2],[(4,3),(0,3),(0,3)]) () part113 part114
def part108 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part109 part112
def part100 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2],[(4,3),(0,3),(0,2)]) () part101 part108
def part118 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,2,1,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (0,[1,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[1,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part119 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2,1,2,1],[(4,3),(0,2)]) ()
(.node (0,[1,2,1,2,1],[(4,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (0,[1,2,1,2,1],[(4,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[1,2,1,2,1],[(4,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[1,2,1,2,1],[(4,3),(0,3),(0,2)]) ()
(.node (0,[1,2,1,2,1],[(4,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part117 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part118 part119
def part121 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,2,1,2,1],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,2,1,2,1],[(4,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[1,2,1,2,1],[(4,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[1,2,1,2,1],[(4,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[1,4],[(0,3),(0,3),(0,1)]) ()
(.node (0,[1,4],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part122 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (0,[1,4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,4],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part120 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,4],[(0,3),(0,3),(0,2)]) () part121 part122
def part116 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2,1,2,1],[(4,3),(0,3),(0,3)]) () part117 part120
def part125 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[1,5,2],[(0,3),(0,3),(0,2)]) ()
(.node (0,[1,5,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[1,5,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[1,5,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part126 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[1,5,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (0,[1,5,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (0,[1,5,2,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[1,5,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part124 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part125 part126
def part128 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2],[(0,3),(1,3),(0,3),(0,2)]) ()
(.node (0,[2],[(0,3)]) ()
(.node (0,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[2],[(0,3),(1,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[2],[(0,3),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[2],[(0,3),(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part129 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2],[(1,3),(0,3),(0,1)]) ()
(.node (0,[2],[(1,3),(0,2)]) ()
(.node (0,[2],[(0,3),(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (0,[2],[(1,3),(0,3),(0,3)]) ()
(.node (0,[2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part127 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2],[(0,3),(1,3),(0,3),(0,3),(0,2)]) () part128 part129
def part123 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part124 part127
def part115 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,5,2],[(0,3),(0,3)]) () part116 part123
def part99 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,2,1,2,1],[(0,3),(0,3)]) () part100 part115
def part67 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[1,0,3,2],[(0,3),(0,3),(0,2)]) () part68 part99
def part3 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,1,2],[(2,3),(0,3),(0,3),(0,3)]) () part4 part67
def part136 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2],[(2,3),(0,3),(0,1)]) ()
(.node (0,[2],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[2],[(2,3),(0,3),(0,3)]) ()
(.node (0,[2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part137 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2],[(7,3),(0,3),(0,1)]) ()
(.node (0,[2],[(2,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[2],[(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[2],[(7,3),(0,3),(0,3)]) ()
(.node (0,[2],[(7,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part135 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2],[(2,3),(0,3),(0,3),(0,1)]) () part136 part137
def part139 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,1,2],[(1,3),(0,2)]) ()
(.node (0,[2],[(7,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[2],[(7,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[2],[(7,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[2,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (0,[2,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part140 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[2,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[2,1,2],[(7,3),(0,3),(0,2)]) ()
(.node (0,[2,1,2],[(7,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part138 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,1,2],[(1,3),(0,3),(0,3)]) () part139 part140
def part134 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2],[(7,3),(0,3),(0,3),(0,1)]) () part135 part138
def part143 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,1,2],[(7,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[2,1,2],[(7,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[2,1,2],[(7,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[2,1,2],[(7,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[2,1,2,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (0,[2,1,2,1,2],[(1,3),(0,2)]) ()
.empty
.empty)
.empty))
def part144 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[2,1,2,1,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[2,1,2,1,2],[(7,3),(0,3),(0,1)]) ()
(.node (0,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part142 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,1,2,1,2],[(1,3),(0,3),(0,2)]) () part143 part144
def part146 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,1,2,1,2],[(7,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[2,1,2,1,2],[(7,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[2,1,2,1,2],[(7,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[2,1,2,1,2],[(7,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[3,2],[(2,3),(0,3),(0,1)]) ()
(.node (0,[2,1,2,1,2],[(7,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part147 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[3,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[3,2],[(2,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[3,2],[(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (0,[3,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[3,2],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part145 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[3,2],[(2,3),(0,3),(0,2)]) () part146 part147
def part141 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,1,2,1,2],[(7,3),(0,3),(0,2)]) () part142 part145
def part133 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,1,2],[(7,3),(0,3),(0,3)]) () part134 part141
def part151 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[3,2,1,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[3,2,1,2],[(2,3),(0,3),(0,3)]) ()
(.node (0,[3,2,1,2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[3,2,1,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[3,2,1,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[3,2,1,2],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part152 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[3,2,1,2,1],[(2,3),(0,3),(0,3)]) ()
(.node (0,[3,2,1,2,1],[(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part150 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[3,2,1,2,1],[(2,3),(0,3),(0,1)]) () part151 part152
def part154 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4],[(0,3),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[4],[(0,3),(2,3),(0,3),(0,3)]) ()
(.node (0,[4],[(0,3),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[4],[(0,3),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[4],[(1,3),(0,3),(0,1)]) ()
(.node (0,[4],[(0,3),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part155 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[4],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[4],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[4],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[4,1,2],[(0,3),(2,3),(0,3),(0,1)]) ()
(.node (0,[4],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part153 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4],[(1,3),(0,3),(0,2)]) () part154 part155
def part149 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4],[(0,3),(2,3),(0,3),(0,1)]) () part150 part153
def part158 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,1,2],[(0,3),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[4,1,2],[(0,3),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[4,1,2],[(0,3),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (0,[4,1,2],[(0,3),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (0,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,2)]) ()
(.node (0,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part159 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5,2],[(1,3),(0,3),(0,1)]) ()
(.node (0,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (0,[5,2],[(1,3),(0,3),(0,3)]) ()
(.node (0,[5,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part157 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3)]) () part158 part159
def part161 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5,2,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (0,[5,2],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[5,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (0,[5,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (0,[5,2,1,2],[(1,3),(0,3),(0,3)]) ()
(.node (0,[5,2,1,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part162 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5,2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[5,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (0,[5,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[5,2,1,2,1],[(1,3),(0,3),(0,2)]) ()
(.node (0,[5,2,1,2,1],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part160 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[5,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) () part161 part162
def part156 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[5,2],[(1,3),(0,3),(0,3),(0,1)]) () part157 part160
def part148 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,1,2],[(0,3),(2,3),(0,3),(0,2)]) () part149 part156
def part132 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[3,2,1,2],[(2,3),(0,3),(0,1)]) () part133 part148
def part167 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (0,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (0,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (0,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (1,[],[(1,3),(0,1),(1,3),(0,3),(0,1)]) ()
(.node (1,[],[(1,3),(0,1)]) ()
.empty
.empty)
.empty))
def part168 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[],[(3,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (1,[],[(3,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (1,[],[(1,3),(0,1),(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[],[(3,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[],[(3,3),(0,3),(0,1)]) ()
(.node (1,[],[(3,3),(0,2)]) ()
.empty
.empty)
.empty))
def part166 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[],[(1,3),(0,1),(1,3),(0,3),(0,2)]) () part167 part168
def part170 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[],[(3,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[],[(3,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[],[(5,3),(0,3),(0,1)]) ()
(.node (1,[],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part171 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[],[(5,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[],[(5,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[],[(5,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[],[(5,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[0,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[],[(5,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part169 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[],[(5,3),(0,3),(0,2)]) () part170 part171
def part165 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[],[(3,3),(0,3),(0,2)]) () part166 part169
def part174 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[0,0,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (1,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part175 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,0,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,0,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,0,1,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[0,0,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[0,0,1,2,1],[(1,3),(0,3),(0,1)]) ()
(.node (1,[0,0,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part173 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,0,1,2],[(1,3),(0,3),(0,2)]) () part174 part175
def part177 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,0,1,2,1],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[0,0,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part178 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,0,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (1,[0,0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,0,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part176 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,0,2],[(0,3),(0,3),(0,2)]) () part177 part178
def part172 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,0,1,2,1],[(1,3),(0,3),(0,2)]) () part173 part176
def part164 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) () part165 part172
def part182 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,0,3,2],[(0,3),(0,3),(0,3)]) ()
(.node (1,[0,0,3,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[0,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[0,0,3,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,0,3,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part183 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,0,3,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (1,[0,0,3,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part181 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,0,3,2,1],[(0,3),(0,3),(0,1)]) () part182 part183
def part185 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,1,2],[(3,3),(0,3),(0,1)]) ()
(.node (1,[0,1,2],[(3,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (1,[0,1,2],[(3,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[0,1,2],[(3,3),(0,2)]) ()
.empty
.empty))
(.node (1,[0,1,2],[(3,3),(0,3),(0,3)]) ()
(.node (1,[0,1,2],[(3,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part186 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,1,2,1,2],[(3,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (1,[0,1,2],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,1,2],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[0,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[0,1,2,1,2],[(3,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (1,[0,1,2,1,2],[(3,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part184 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,1,2],[(3,3),(0,3),(0,3),(0,1)]) () part185 part186
def part180 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,1,2],[(3,3),(0,1),(2,3),(0,3),(0,1)]) () part181 part184
def part189 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,1,2,1,2],[(3,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,1,2,1,2],[(3,3),(0,3),(0,2)]) ()
(.node (1,[0,1,2,1,2],[(3,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[0,1,2,1,2],[(3,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (1,[0,1,2,1,2],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,1,2,1,2],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part190 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,2],[(0,3),(0,3),(0,3)]) ()
(.node (1,[0,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[0,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[0,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part188 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,1,2,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) () part189 part190
def part192 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,2],[(1,3),(0,3),(0,3)]) ()
(.node (1,[0,2],[(1,3),(0,3),(0,1)]) ()
(.node (1,[0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[0,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[0,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part193 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,2],[(6,3),(0,3),(0,2)]) ()
(.node (1,[0,2],[(6,3),(0,3),(0,1)]) ()
(.node (1,[0,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (1,[0,2],[(6,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,2],[(6,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part191 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,2],[(1,3),(0,3),(0,3),(0,3)]) () part192 part193
def part187 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,2],[(0,3),(0,3),(0,3),(0,3)]) () part188 part191
def part179 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,1,2,1,2],[(3,3),(0,2)]) () part180 part187
def part163 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,0,3,2],[(0,3),(0,3),(0,1)]) () part164 part179
def part131 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[5,2,1,2,1],[(1,3),(0,3),(0,3)]) () part132 part163
def part199 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[0,2],[(6,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,2],[(6,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[0,2,1,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[0,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (1,[0,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part200 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,2,1,2],[(6,3),(0,3),(0,1)]) ()
(.node (1,[0,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[0,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[0,2,1,2],[(6,3),(0,3),(0,3)]) ()
(.node (1,[0,2,1,2],[(6,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part198 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part199 part200
def part202 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,2,1,2,1],[(0,3),(0,2)]) ()
(.node (1,[0,2,1,2],[(6,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,2,1,2],[(6,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[0,2,1,2],[(6,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[0,2,1,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (1,[0,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part203 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,2,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[0,2,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (1,[0,2,1,2,1],[(6,3),(0,3),(0,2)]) ()
(.node (1,[0,2,1,2,1],[(6,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part201 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,2,1,2,1],[(0,3),(0,3),(0,3)]) () part202 part203
def part197 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,2,1,2],[(6,3),(0,3),(0,3),(0,1)]) () part198 part201
def part206 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,2,1,2,1],[(6,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,2,1,2,1],[(6,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,2,1,2,1],[(6,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[0,2,1,2,1],[(6,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (1,[0,3,2],[(1,3),(0,3),(0,2)]) ()
(.node (1,[0,3,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part207 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,3,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,3,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,3,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[0,3,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (1,[0,3,2,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (1,[0,3,2,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part205 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,3,2],[(1,3),(0,3),(0,3)]) () part206 part207
def part209 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (1,[0,4],[(0,3),(0,3),(0,2)]) ()
(.node (1,[0,4],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part210 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,4],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[0,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (1,[0,5,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[0,4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part208 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,4],[(0,3),(0,3),(0,3)]) () part209 part210
def part204 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,3,2,1,2],[(1,3),(0,3),(0,3)]) () part205 part208
def part196 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,2,1,2,1],[(6,3),(0,3),(0,3)]) () part197 part204
def part214 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,5,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,5,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[0,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[0,5,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[0,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part215 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[0,5,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[0,5,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[0,5,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[0,5,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[1],[(0,3),(0,1)]) ()
(.node (1,[0,5,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part213 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,5,2,1,2],[(0,3),(0,3),(0,2)]) () part214 part215
def part217 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1],[(2,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (1,[1],[(0,3),(0,1),(1,3),(0,3),(0,3)]) ()
(.node (1,[1],[(0,3),(0,1),(1,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[1],[(2,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[1],[(2,3),(0,2)]) ()
(.node (1,[1],[(2,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part218 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1],[(2,3),(0,3),(0,3)]) ()
(.node (1,[1],[(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[1],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[1],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[1],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part216 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1],[(2,3),(0,3),(0,1)]) () part217 part218
def part212 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1],[(0,3),(0,1),(1,3),(0,3),(0,1)]) () part213 part216
def part221 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1],[(4,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1],[(4,3),(0,3),(0,3)]) ()
(.node (1,[1],[(4,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[1],[(4,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[1],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[1],[(4,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part222 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (1,[1,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[1,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[1,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[1,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part220 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,0,1,2],[(0,3),(0,3),(0,1)]) () part221 part222
def part224 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1,0,1,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (1,[1,0,1,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part225 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,1,2],[(2,3),(0,2)]) ()
(.node (1,[1,1,2],[(2,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (1,[1,1,2],[(2,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (1,[1,1,2],[(2,3),(0,3),(0,2)]) ()
(.node (1,[1,1,2],[(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part223 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,1,2],[(2,3),(0,1),(2,3),(0,3),(0,1)]) () part224 part225
def part219 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,0,1,2,1],[(0,3),(0,3),(0,1)]) () part220 part223
def part211 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1],[(4,3),(0,3),(0,1)]) () part212 part219
def part195 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,5,2],[(0,3),(0,3),(0,2)]) () part196 part211
def part230 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,1,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[1,1,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1,1,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[1,1,2],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (1,[1,1,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (1,[1,1,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part231 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,1,2,1,2],[(2,3),(0,3),(0,3)]) ()
(.node (1,[1,1,2,1,2],[(2,3),(0,3),(0,1)]) ()
(.node (1,[1,1,2,1,2],[(2,3),(0,2)]) ()
.empty
.empty)
(.node (1,[1,1,2,1,2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[1,1,2,1,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1,1,2,1,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part229 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,1,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,3)]) () part230 part231
def part233 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,2],[(0,3),(0,3),(0,3)]) ()
(.node (1,[1,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[1,1,2,1,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part234 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,2],[(5,3),(0,3),(0,3)]) ()
(.node (1,[1,2],[(5,3),(0,3),(0,1)]) ()
(.node (1,[1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[1,2],[(5,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[1,2],[(5,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1,2],[(5,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part232 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,2],[(0,3),(0,3),(0,3),(0,3)]) () part233 part234
def part228 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,1,2,1,2],[(2,3),(0,3),(0,3),(0,3)]) () part229 part232
def part237 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,2,1,2],[(5,3),(0,3),(0,3)]) ()
(.node (1,[1,2,1,2],[(5,3),(0,3),(0,1)]) ()
(.node (1,[1,2],[(5,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[1,2,1,2],[(5,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[1,2,1,2],[(5,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1,2,1,2],[(5,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part238 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,2,1,2,1],[(5,3),(0,3),(0,3)]) ()
(.node (1,[1,2,1,2,1],[(5,3),(0,3),(0,1)]) ()
(.node (1,[1,2,1,2],[(5,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[1,2,1,2,1],[(5,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[1,2,1,2,1],[(5,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1,2,1,2,1],[(5,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part236 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,2,1,2],[(5,3),(0,3),(0,3),(0,3)]) () part237 part238
def part240 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,3,2],[(0,3),(0,3),(0,3)]) ()
(.node (1,[1,3,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[1,2,1,2,1],[(5,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[1,3,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[1,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[1,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part241 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[1,3,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (1,[1,3,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[1,3,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (1,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[1,3,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part239 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,3,2],[(0,3),(0,3),(0,3),(0,3)]) () part240 part241
def part235 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,2,1,2,1],[(5,3),(0,3),(0,3),(0,3)]) () part236 part239
def part227 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,2],[(5,3),(0,3),(0,3),(0,3)]) () part228 part235
def part245 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2],[(1,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (1,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[2],[(1,3),(0,2)]) ()
(.node (1,[2],[(1,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part246 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[2],[(1,3),(0,3),(0,3)]) ()
(.node (1,[2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part244 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2],[(1,3),(0,3),(0,1)]) () part245 part246
def part248 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2],[(3,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[2],[(3,3),(0,3),(0,3)]) ()
(.node (1,[2],[(3,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[2],[(3,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[2],[(3,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part249 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2,1,2],[(1,3),(0,2)]) ()
(.node (1,[2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (1,[2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (1,[2,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (1,[2,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part247 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) () part248 part249
def part243 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2],[(3,3),(0,3),(0,1)]) () part244 part247
def part252 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[2,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (1,[2,1,2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (1,[2,1,2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part253 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2,1,2,1,2],[(1,3),(0,3),(0,3)]) ()
(.node (1,[2,1,2,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (1,[2,1,2,1,2],[(1,3),(0,2)]) ()
.empty
.empty)
(.node (1,[2,1,2,1,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part251 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2,1,2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,3)]) () part252 part253
def part255 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2,2],[(4,3),(0,3),(0,3)]) ()
(.node (1,[2,2],[(4,3),(0,3),(0,1)]) ()
(.node (1,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[2,2],[(4,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[2,2],[(4,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[2,2],[(4,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part256 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2,2,1,2],[(4,3),(0,3),(0,2)]) ()
(.node (1,[2,2,1,2],[(4,3),(0,3),(0,1)]) ()
(.node (1,[2,2],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (1,[2,2,1,2],[(4,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[2,2,1,2],[(4,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part254 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2,2],[(4,3),(0,3),(0,3),(0,3)]) () part255 part256
def part250 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) () part251 part254
def part242 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2,1,2],[(1,3),(0,3),(0,3)]) () part243 part250
def part226 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part227 part242
def part194 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[1,1,2],[(2,3),(0,3),(0,3)]) () part195 part226
def part130 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[0,2],[(6,3),(0,3),(0,3),(0,2)]) () part131 part194
def part2 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2],[(1,3),(0,3),(0,3),(0,1)]) () part3 part130
def part264 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[2,2,1,2,1],[(4,3),(0,3),(0,2)]) ()
(.node (1,[2,2,1,2],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[2,2,1,2],[(4,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[2,2,1,2,1],[(4,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[2,2,1,2,1],[(4,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[2,2,1,2,1],[(4,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part265 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[3],[(0,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (1,[2,2,1,2,1],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[2,2,1,2,1],[(4,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[3],[(0,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[3],[(0,3),(0,2)]) ()
(.node (1,[3],[(0,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part263 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2,2,1,2,1],[(4,3),(0,3),(0,3),(0,2)]) () part264 part265
def part267 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[3],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[3],[(0,3),(0,3),(0,3)]) ()
(.node (1,[3],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[3],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[3],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[3],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part268 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[3],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[3],[(2,3),(0,3),(0,3)]) ()
(.node (1,[3],[(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[3],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[3],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[3],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part266 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[3],[(2,3),(0,3),(0,1)]) () part267 part268
def part262 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[3],[(0,3),(0,3),(0,1)]) () part263 part266
def part271 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[3,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (1,[3,1,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (1,[3,1,2],[(0,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[3,1,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[3,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (1,[3,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part272 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[3,1,2,1,2],[(0,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (1,[3,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[3,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (1,[3,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[3,1,2,1,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (1,[3,1,2,1,2],[(0,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part270 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[3,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part271 part272
def part274 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[3,1,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (1,[3,1,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[3,1,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (1,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (1,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part275 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[3,2],[(3,3),(0,3),(0,3)]) ()
(.node (1,[3,2],[(3,3),(0,3),(0,2)]) ()
(.node (1,[3,2],[(3,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (1,[3,2],[(3,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[3,2],[(3,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part273 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part274 part275
def part269 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[3,1,2,1,2],[(0,3),(0,2)]) () part270 part273
def part261 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[3,1,2],[(0,3),(0,1),(2,3),(0,3),(0,1)]) () part262 part269
def part279 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[3,2,1,2],[(3,3),(0,3),(0,3)]) ()
(.node (1,[3,2,1,2],[(3,3),(0,3),(0,1)]) ()
(.node (1,[3,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[3,2,1,2],[(3,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[3,2,1,2],[(3,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[3,2,1,2],[(3,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part280 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[3,2,1,2,1],[(3,3),(0,3),(0,3)]) ()
(.node (1,[3,2,1,2,1],[(3,3),(0,3),(0,1)]) ()
(.node (1,[3,2,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[3,2,1,2,1],[(3,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[3,2,1,2,1],[(3,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[3,2,1,2,1],[(3,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part278 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[3,2,1,2],[(3,3),(0,3),(0,3),(0,3)]) () part279 part280
def part282 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[4],[(1,3),(0,3),(0,3)]) ()
(.node (1,[4],[(1,3),(0,3),(0,1)]) ()
(.node (1,[3,2,1,2,1],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[4],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[4],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[4],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part283 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[4,2],[(2,3),(0,3),(0,3)]) ()
(.node (1,[4,2],[(2,3),(0,3),(0,1)]) ()
(.node (1,[4],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[4,2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[4,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[4,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part281 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[4],[(1,3),(0,3),(0,3),(0,3)]) () part282 part283
def part277 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[3,2,1,2,1],[(3,3),(0,3),(0,3),(0,3)]) () part278 part281
def part286 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[4,2,1,2],[(2,3),(0,3),(0,3)]) ()
(.node (1,[4,2,1,2],[(2,3),(0,3),(0,1)]) ()
(.node (1,[4,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[4,2,1,2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[4,2,1,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[4,2,1,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part287 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[4,2,1,2,1],[(2,3),(0,3),(0,3)]) ()
(.node (1,[4,2,1,2,1],[(2,3),(0,3),(0,1)]) ()
(.node (1,[4,2,1,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[4,2,1,2,1],[(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[4,2,1,2,1],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[4,2,1,2,1],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part285 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[4,2,1,2],[(2,3),(0,3),(0,3),(0,3)]) () part286 part287
def part289 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[5],[(0,3),(0,3),(0,3)]) ()
(.node (1,[5],[(0,3),(0,3),(0,1)]) ()
(.node (1,[4,2,1,2,1],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (1,[5],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (1,[5],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (1,[5],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part290 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[5,2],[(1,3),(0,3),(0,2)]) ()
(.node (1,[5,2],[(1,3),(0,3),(0,1)]) ()
(.node (1,[5],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (1,[5,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[5,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part288 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[5],[(0,3),(0,3),(0,3),(0,3)]) () part289 part290
def part284 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[4,2,1,2,1],[(2,3),(0,3),(0,3),(0,3)]) () part285 part288
def part276 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[4,2],[(2,3),(0,3),(0,3),(0,3)]) () part277 part284
def part260 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[3,2],[(3,3),(0,3),(0,3),(0,3)]) () part261 part276
def part295 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[5,2,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (1,[5,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[5,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[5,2,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[5,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[5,2,1,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part296 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[5,2,1,2,1],[(1,3),(0,3),(0,2)]) ()
(.node (1,[5,2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[5,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[5,2,1,2,1],[(1,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[5,2,1,2,1],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part294 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[5,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) () part295 part296
def part298 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[6,2],[(0,3),(0,3),(0,2)]) ()
(.node (1,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[6,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[6,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[6,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part299 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[6,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (1,[6,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[6,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[6,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[6,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[6,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part297 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[6,2],[(0,3),(0,3),(0,3),(0,2)]) () part298 part299
def part293 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,2)]) () part294 part297
def part302 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (1,[6,2,1,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (1,[6,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[6,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (1,[6,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (1,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[6,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part303 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1],[(1,3),(0,1)]) ()
(.node (1,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (1,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[1],[]) ()
.empty
.empty))
(.node (2,[1],[(1,3),(0,1),(1,3),(0,3),(0,2)]) ()
(.node (2,[1],[(1,3),(0,1),(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part301 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) () part302 part303
def part305 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1],[(3,3),(0,2)]) ()
(.node (2,[1],[(3,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (2,[1],[(3,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[1],[(3,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (2,[1],[(3,3),(0,3),(0,2)]) ()
(.node (2,[1],[(3,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part306 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[1],[(3,3),(0,3),(0,3),(0,2)]) ()
(.node (2,[1],[(3,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (2,[1],[(5,3),(0,3),(0,1)]) ()
(.node (2,[1],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part304 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1],[(3,3),(0,3),(0,3)]) () part305 part306
def part300 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1],[(1,3),(0,1),(1,3),(0,3),(0,3)]) () part301 part304
def part292 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[6,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part293 part300
def part310 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1],[(5,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[1],[(5,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[1],[(5,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[1],[(5,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[1,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (2,[1],[(5,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part311 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[1,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[1,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[1,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[1,0,1,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (2,[1,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part309 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1,0,1,2],[(0,3),(0,3),(0,2)]) () part310 part311
def part313 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[1,0,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[1,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (2,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part314 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[1,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[1,1,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[1,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[1,1,2,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (2,[1,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part312 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1,1,2],[(1,3),(0,3),(0,2)]) () part313 part314
def part308 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1,0,1,2,1],[(0,3),(0,3),(0,2)]) () part309 part312
def part317 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1,1,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[1,1,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[1,1,2,1,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[1,1,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[1,2],[(0,3),(0,3),(0,1)]) ()
(.node (2,[1,1,2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part318 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[1,3,2],[(0,3),(0,3),(0,1)]) ()
(.node (2,[1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part316 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1,2],[(0,3),(0,3),(0,2)]) () part317 part318
def part320 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1,3,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[1,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[1,3,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[1,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[1,3,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (2,[1,3,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part321 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (2,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[1,3,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (2,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part319 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1,3,2,1,2],[(0,3),(0,3),(0,2)]) () part320 part321
def part315 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1,3,2],[(0,3),(0,3),(0,2)]) () part316 part319
def part307 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1,1,2,1,2],[(1,3),(0,3),(0,2)]) () part308 part315
def part291 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[1],[(5,3),(0,3),(0,2)]) () part292 part307
def part259 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[5,2],[(1,3),(0,3),(0,3),(0,2)]) () part260 part291
def part327 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[2,2],[(3,3),(0,3),(0,1)]) ()
(.node (2,[2,2],[(3,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (2,[2,2],[(3,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (2,[2,2],[(3,3),(0,2)]) ()
.empty
.empty))
(.node (2,[2,2],[(3,3),(0,3),(0,3)]) ()
(.node (2,[2,2],[(3,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part328 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[2,2,1,2],[(3,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (2,[2,2],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[2,2],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (2,[2,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (2,[2,2,1,2],[(3,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (2,[2,2,1,2],[(3,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part326 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[2,2],[(3,3),(0,3),(0,3),(0,1)]) () part327 part328
def part330 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[2,2,1,2],[(3,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[2,2,1,2],[(3,3),(0,3),(0,2)]) ()
(.node (2,[2,2,1,2],[(3,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[2,2,1,2],[(3,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (2,[2,2,1,2],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[2,2,1,2],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part331 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[2,2,1,2,1],[(3,3),(0,2)]) ()
(.node (2,[2,2,1,2,1],[(3,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (2,[2,2,1,2,1],[(3,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[2,2,1,2,1],[(3,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (2,[2,2,1,2,1],[(3,3),(0,3),(0,2)]) ()
(.node (2,[2,2,1,2,1],[(3,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part329 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[2,2,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) () part330 part331
def part325 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[2,2,1,2],[(3,3),(0,2)]) () part326 part329
def part334 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[2,2,1,2,1],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[2,2,1,2,1],[(3,3),(0,3),(0,3),(0,2)]) ()
(.node (2,[2,2,1,2,1],[(3,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[2,2,1,2,1],[(3,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (2,[3],[(0,3),(0,3),(0,1)]) ()
(.node (2,[3],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part335 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[3],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[3],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[3],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[3],[(1,3),(0,3),(0,1)]) ()
(.node (2,[3],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part333 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3],[(0,3),(0,3),(0,2)]) () part334 part335
def part337 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[3],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[3],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[3],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[3],[(6,3),(0,3),(0,1)]) ()
(.node (2,[3],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part338 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3],[(6,3),(0,3),(0,3),(0,2)]) ()
(.node (2,[3],[(6,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[3],[(6,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (2,[3],[(6,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[3],[(6,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part336 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3],[(6,3),(0,3),(0,2)]) () part337 part338
def part332 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3],[(1,3),(0,3),(0,2)]) () part333 part336
def part324 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[2,2,1,2,1],[(3,3),(0,3),(0,3)]) () part325 part332
def part342 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[3,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (2,[3,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[3,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (2,[3,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[3,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part343 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3,1,2],[(6,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[3,1,2],[(6,3),(0,3),(0,2)]) ()
(.node (2,[3,1,2],[(6,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[3,1,2],[(6,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (2,[3,1,2],[(6,3),(0,3),(0,3),(0,3)]) ()
(.node (2,[3,1,2],[(6,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part341 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part342 part343
def part345 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3,1,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (2,[3,1,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (2,[3,1,2,1,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (2,[3,1,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (2,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part346 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[3,1,2,1,2],[(6,3),(0,3),(0,3)]) ()
(.node (2,[3,1,2,1,2],[(6,3),(0,3),(0,1)]) ()
(.node (2,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[3,1,2,1,2],[(6,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[3,1,2,1,2],[(6,3),(0,3),(0,3),(0,2)]) ()
(.node (2,[3,1,2,1,2],[(6,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part344 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part345 part346
def part340 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3,1,2],[(6,3),(0,3),(0,3),(0,3),(0,1)]) () part341 part344
def part349 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[4,2],[(1,3),(0,3),(0,3)]) ()
(.node (2,[4,2],[(1,3),(0,3),(0,1)]) ()
(.node (2,[3,1,2,1,2],[(6,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[4,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[4,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (2,[4,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part350 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[4,2,1,2],[(1,3),(0,3),(0,3)]) ()
(.node (2,[4,2,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (2,[4,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[4,2,1,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[4,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (2,[4,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part348 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[4,2],[(1,3),(0,3),(0,3),(0,3)]) () part349 part350
def part352 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[4,2,1,2,1],[(1,3),(0,3),(0,3)]) ()
(.node (2,[4,2,1,2,1],[(1,3),(0,3),(0,1)]) ()
(.node (2,[4,2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (2,[4,2,1,2,1],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (2,[4,2,1,2,1],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (2,[4,2,1,2,1],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part353 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[5],[(0,3),(0,3),(0,2)]) ()
(.node (2,[5],[(0,3),(0,3),(0,1)]) ()
(.node (2,[4,2,1,2,1],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (2,[5],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[5],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part351 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[4,2,1,2,1],[(1,3),(0,3),(0,3),(0,3)]) () part352 part353
def part347 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[4,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) () part348 part351
def part339 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3,1,2,1,2],[(6,3),(0,3),(0,3),(0,3)]) () part340 part347
def part323 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[3,1,2],[(0,3),(0,2)]) () part324 part339
def part358 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[6,2],[(0,3),(0,3),(0,2)]) ()
(.node (2,[5],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[5],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[6,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (2,[6,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[6,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part359 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[6,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (2,[6,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[6,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[6,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (2,[6,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[6,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part357 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[6,2],[(0,3),(0,3),(0,3),(0,2)]) () part358 part359
def part361 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (2,[6,2,1,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (2,[6,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[6,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (2,[6,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (2,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[6,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part362 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,0,0],[(0,2)]) ()
(.node (2,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (2,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[1,0,0,0,0],[(0,1)]) ()
.empty
.empty))
(.node (3,[1,0,0,0,0],[(0,3),(0,1)]) ()
(.node (3,[1,0,0,0,0],[(0,3)]) ()
.empty
.empty)
.empty))
def part360 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) () part361 part362
def part356 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[6,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part357 part360
def part365 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,0,0],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,0,0,0],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,0,0,0],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[1,0,0,0,0],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[1,0,0,0,0],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,0,0,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part366 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,0,1],[(0,3),(0,1)]) ()
(.node (3,[1,0,0,0,1],[(0,2)]) ()
(.node (3,[1,0,0,0,1],[(0,1)]) ()
.empty
.empty)
(.node (3,[1,0,0,0,1],[(0,3)]) ()
.empty
.empty))
(.node (3,[1,0,0,0,1],[(0,3),(0,3)]) ()
(.node (3,[1,0,0,0,1],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part364 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,0,0],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part365 part366
def part368 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,0,0,0,1],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,0,0,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,0,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,0,0,1,0],[(0,2)]) ()
(.node (3,[1,0,0,0,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part369 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,1,0],[(0,3),(0,3)]) ()
(.node (3,[1,0,0,1,0],[(0,3),(0,2)]) ()
(.node (3,[1,0,0,1,0],[(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (3,[1,0,0,1,0],[(0,3),(0,3),(0,2)]) ()
(.node (3,[1,0,0,1,0],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part367 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,1,0],[(0,3)]) () part368 part369
def part363 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,0,1],[(0,3),(0,3),(0,1)]) () part364 part367
def part355 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,0,0],[(0,3),(0,2)]) () part356 part363
def part373 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,1,2],[(0,2)]) ()
(.node (3,[1,0,0,1,0],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[1,0,0,1,0],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (3,[1,0,0,1,2],[(0,3),(0,1)]) ()
(.node (3,[1,0,0,1,2],[(0,3)]) ()
.empty
.empty)
.empty))
def part374 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,0,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[1,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part372 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,1,2],[(0,3),(0,2)]) () part373 part374
def part376 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,1,4],[(0,3),(0,2)]) ()
(.node (3,[1,0,0,1,4],[(0,3)]) ()
(.node (3,[1,0,0,1,4],[(0,2)]) ()
.empty
.empty)
(.node (3,[1,0,0,1,4],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,0,0,1,4],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,0,1,4],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part377 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,0,1,4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (3,[1,0,0,1,5],[(0,2)]) ()
(.node (3,[1,0,0,1,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part375 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,1,4],[(0,3),(0,3),(0,2)]) () part376 part377
def part371 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part372 part375
def part380 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,0,1,5],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,0,1,5],[(0,3),(0,2)]) ()
(.node (3,[1,0,0,1,5],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[1,0,0,1,5],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[1,0,0,1,5],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,0,1,5],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part381 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,0,0],[(0,3),(0,1)]) ()
(.node (3,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,0,1,0,0],[(0,3)]) ()
.empty
.empty))
(.node (3,[1,0,1,0,0],[(0,3),(0,3)]) ()
(.node (3,[1,0,1,0,0],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part379 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,1)]) () part380 part381
def part383 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,0,0],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,0,1,0,0],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,1,0,0],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,0,1,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,0,1,0,2],[(0,3)]) ()
(.node (3,[1,0,1,0,0],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part384 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,0,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,1,0,2],[(0,3),(0,3)]) ()
(.node (3,[1,0,1,0,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (3,[1,0,1,0,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,1,0,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part382 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,0,2],[(0,3),(0,1)]) () part383 part384
def part378 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,0,0],[(0,3),(0,3),(0,1)]) () part379 part382
def part370 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,1,5],[(0,3)]) () part371 part378
def part354 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,0,1,0],[(0,3),(0,3),(0,3)]) () part355 part370
def part322 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[5],[(0,3),(0,3),(0,3),(0,2)]) () part323 part354
def part258 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (2,[2,2],[(3,3),(0,1),(2,3),(0,3),(0,1)]) () part259 part322
def part391 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,0,3],[(0,3),(0,1)]) ()
(.node (3,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,0,1,0,3],[(0,3)]) ()
.empty
.empty))
(.node (3,[1,0,1,0,3],[(0,3),(0,3)]) ()
(.node (3,[1,0,1,0,3],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part392 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,0,3],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,0,1,0,3],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,1,0,3],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,0,1,0,3],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,0,1,2],[(0,1)]) ()
(.node (3,[1,0,1,0,3],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part390 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,0,3],[(0,3),(0,3),(0,1)]) () part391 part392
def part394 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,1,2],[(0,3),(0,2)]) ()
(.node (3,[1,0,1,2],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[1,0,1,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[1,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part395 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,2,1],[(0,3)]) ()
(.node (3,[1,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[1,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,0,1,2,1],[(0,1)]) ()
.empty
.empty))
(.node (3,[1,0,1,2,1],[(0,3),(0,2)]) ()
(.node (3,[1,0,1,2,1],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part393 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part394 part395
def part389 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,2],[(0,3)]) () part390 part393
def part398 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,1,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (3,[1,0,1,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[1,0,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part399 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,4],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,1,4],[(0,3),(0,2)]) ()
(.node (3,[1,0,1,4],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[1,0,1,4],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[1,0,1,4],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,1,4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part397 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,4],[(0,3)]) () part398 part399
def part401 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,5,2],[(0,3),(0,1)]) ()
(.node (3,[1,0,1,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[1,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,0,1,5,2],[(0,3)]) ()
.empty
.empty))
(.node (3,[1,0,1,5,2],[(0,3),(0,3)]) ()
(.node (3,[1,0,1,5,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part402 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,0,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[1,0,1,5,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,0,1,5,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (3,[1,0,1,5,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[1,0,1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part400 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,5,2],[(0,3),(0,3),(0,1)]) () part401 part402
def part396 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) () part397 part400
def part388 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,2,1],[(0,3),(0,3)]) () part389 part396
def part406 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,0,0,1],[(0,3),(0,3),(0,2)]) ()
(.node (3,[1,1,0,0,1],[(0,3),(0,3)]) ()
(.node (3,[1,1,0,0,1],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,1,0,0,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[1,1,0,0,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part407 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,0,2],[(0,3),(0,3)]) ()
(.node (3,[1,1,0,2],[(0,3),(0,1)]) ()
(.node (3,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (3,[1,1,0,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[1,1,0,2],[(0,3),(0,3),(0,2)]) ()
(.node (3,[1,1,0,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part405 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) () part406 part407
def part409 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,0,3,2],[(0,3),(0,1)]) ()
(.node (3,[1,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[1,1,0,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (3,[1,1,0,3,2],[(0,3),(0,3)]) ()
(.node (3,[1,1,0,3,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part410 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,1,0,3,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,1,0,3,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,1,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,1,2],[(0,2)]) ()
(.node (3,[1,1,0,3,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part408 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,0,3,2],[(0,3),(0,3),(0,1)]) () part409 part410
def part404 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,0,2],[(0,3),(0,3),(0,3)]) () part405 part408
def part413 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (3,[1,1,2],[(0,3),(0,3)]) ()
(.node (3,[1,1,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[1,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part414 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,2,1,2],[(0,3),(0,2)]) ()
(.node (3,[1,1,2,1,2],[(0,2)]) ()
(.node (3,[1,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (3,[1,1,2,1,2],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,1,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,1,2,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part412 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part413 part414
def part416 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[1,1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[1,1,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[1,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[1,1,4],[(0,3),(0,2)]) ()
(.node (3,[1,1,4],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part417 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,4],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,1,4],[(0,3),(0,3),(0,2)]) ()
(.node (3,[1,1,4],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (3,[1,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part415 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,4],[(0,3),(0,3)]) () part416 part417
def part411 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,2,1,2],[(0,3),(0,3),(0,2)]) () part412 part415
def part403 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,2],[(0,3),(0,1)]) () part404 part411
def part387 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,0,0,1],[(0,3),(0,1)]) () part388 part403
def part422 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,5,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,1,5,2],[(0,3),(0,2)]) ()
(.node (3,[1,1,5,2],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[1,1,5,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[1,1,5,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[1,1,5,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part423 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,5,2,1],[(0,3),(0,2)]) ()
(.node (3,[1,1,5,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[1,1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,1,5,2,1],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,1,5,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (3,[1,1,5,2,1],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part421 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) () part422 part423
def part425 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,1,5,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[1,1,5,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[1,1,5,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[1,1,5,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[1,2],[(0,1),(1,3),(0,3),(0,1)]) ()
(.node (3,[1,2],[(0,1)]) ()
.empty
.empty)
.empty))
def part426 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,2],[(0,1),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (3,[1,2],[(0,1),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[1,2],[(0,1),(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[1,2],[(0,1),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[1,4],[(0,1),(2,3),(0,3),(0,2)]) ()
(.node (3,[1,4],[(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part424 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,2],[(0,1),(1,3),(0,3),(0,2)]) () part425 part426
def part420 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,5,2,1],[(0,3),(0,3),(0,2)]) () part421 part424
def part429 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,4,1,2],[(0,1),(2,3),(0,3),(0,1)]) ()
(.node (3,[1,4],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[1,4],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[1,4],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3)]) ()
(.node (3,[1,4,1,2],[(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part430 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,2)]) ()
(.node (3,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (3,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part428 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,1)]) () part429 part430
def part432 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[2,0,0,1,2],[(0,3),(0,2)]) ()
(.node (3,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[2,0,0,1,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[2,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[2,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part433 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,0,2],[(0,3),(0,2)]) ()
(.node (3,[2,0,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[2,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (3,[2,0,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[2,0,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part431 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part432 part433
def part427 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3),(0,2)]) () part428 part431
def part419 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,4],[(0,1),(2,3),(0,3),(0,3)]) () part420 part427
def part437 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,0,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[2,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[2,0,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[2,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[2,0,3,2],[(0,3),(0,3)]) ()
(.node (3,[2,0,3,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part438 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[2,0,3,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[2,0,3,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[2,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[2,0,3,2,1],[(0,3),(0,2)]) ()
(.node (3,[2,0,3,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part436 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,0,3,2],[(0,3),(0,3),(0,1)]) () part437 part438
def part440 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[2,0,3,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (3,[2,0,3,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[2,0,3,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[2,0,3,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[2,0,3,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part441 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[2,2],[(0,3),(0,3)]) ()
(.node (3,[2,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (3,[2,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[2,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part439 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,2],[(0,3)]) () part440 part441
def part435 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,0,3,2,1],[(0,3),(0,3)]) () part436 part439
def part444 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,2,1,2],[(0,3),(0,2)]) ()
(.node (3,[2,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[2,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[2,2,1,2],[(0,3)]) ()
.empty
.empty))
(.node (3,[2,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[2,2,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part445 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[2,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[2,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[2,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[2,2,1,2,1],[(0,3),(0,2)]) ()
(.node (3,[2,2,1,2,1],[(0,3)]) ()
.empty
.empty)
.empty))
def part443 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,2,1,2],[(0,3),(0,3),(0,2)]) () part444 part445
def part447 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[2,2,1,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (3,[2,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[2,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[2,2,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[2,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part448 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,4],[(0,3),(0,3),(0,2)]) ()
(.node (3,[2,4],[(0,3),(0,3),(0,1)]) ()
(.node (3,[2,4],[(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (3,[2,4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[2,4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part446 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,4],[(0,3),(0,2)]) () part447 part448
def part442 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,2,1,2,1],[(0,3),(0,3)]) () part443 part446
def part434 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,2],[(0,3),(0,3),(0,3),(0,1)]) () part435 part442
def part418 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,0,2],[(0,3),(0,3),(0,2)]) () part419 part434
def part386 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,1,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part387 part418
def part454 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,5,2],[(0,3),(0,3),(0,1)]) ()
(.node (3,[2,5,2],[(0,3),(0,2)]) ()
(.node (3,[2,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (3,[2,5,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[2,5,2],[(0,3),(0,3),(0,3)]) ()
(.node (3,[2,5,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part455 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[2,5,2,1,2],[(0,3),(0,3)]) ()
(.node (3,[2,5,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (3,[2,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[2,5,2,1,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[2,5,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (3,[2,5,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part453 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,5,2],[(0,3),(0,3),(0,3),(0,1)]) () part454 part455
def part457 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[3],[(0,2)]) ()
(.node (3,[2,5,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[2,5,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[2,5,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (3,[3],[(0,2),(1,3),(0,3),(0,2)]) ()
(.node (3,[3],[(0,2),(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part458 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[5],[(0,2),(2,3),(0,3),(0,1)]) ()
(.node (3,[3],[(0,2),(1,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[3],[(0,2),(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (3,[3],[(0,2),(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (3,[5],[(0,2),(2,3),(0,3),(0,3)]) ()
(.node (3,[5],[(0,2),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part456 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[3],[(0,2),(1,3),(0,3),(0,3)]) () part457 part458
def part452 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,5,2,1,2],[(0,3),(0,3),(0,3)]) () part453 part456
def part461 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[5,1,2],[(0,2),(2,3),(0,3),(0,2)]) ()
(.node (3,[5],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (3,[5],[(0,2),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (3,[5,1,2],[(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (3,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (3,[5,1,2],[(0,2),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part462 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (3,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3)]) ()
(.node (3,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,1)]) ()
(.node (3,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (3,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (3,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (3,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part460 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part461 part462
def part464 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,0,0,1,0],[(0,1),(1,3),(0,3),(0,2)]) ()
(.node (4,[0,0,0,0,1],[(0,1)]) ()
(.node (4,[0,0,0,0,0],[(0,1)]) ()
.empty
.empty)
(.node (4,[0,0,0,1,0],[(0,1),(1,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[0,0,0,1,0],[(0,1),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,0,0,1,0],[(0,1),(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part465 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,0,0,1,2],[(0,1),(1,3),(0,3),(0,2)]) ()
(.node (4,[0,0,0,1,2],[(0,1),(1,3),(0,3),(0,1)]) ()
(.node (4,[0,0,0,1,0],[(0,1),(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (4,[0,0,0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,0,0,1,2],[(0,1),(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part463 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,0,0,1,0],[(0,1),(1,3),(0,3),(0,3),(0,2)]) () part464 part465
def part459 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) () part460 part463
def part451 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[5],[(0,2),(2,3),(0,3),(0,3),(0,1)]) () part452 part459
def part469 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,0,0,1,4],[(0,1),(1,3),(0,3),(0,3)]) ()
(.node (4,[0,0,0,1,4],[(0,1),(1,3),(0,3),(0,1)]) ()
(.node (4,[0,0,0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[0,0,0,1,4],[(0,1),(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (4,[0,0,0,1,4],[(0,1),(1,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[0,0,0,1,4],[(0,1),(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part470 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,0,0,1,5],[(0,1),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,0,0,1,5],[(0,1),(1,3),(0,3),(0,2)]) ()
(.node (4,[0,0,0,1,5],[(0,1),(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (4,[0,0,0,1,5],[(0,1),(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (4,[0,0,0,1,5],[(0,1),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (4,[0,0,0,1,5],[(0,1),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part468 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,0,0,1,4],[(0,1),(1,3),(0,3),(0,3),(0,3)]) () part469 part470
def part472 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[0,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (4,[0,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (4,[0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part473 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[0,0,1,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (4,[0,0,1,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (4,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part471 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,0,1,2,1],[(0,1)]) () part472 part473
def part467 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,0,1,2],[(0,1)]) () part468 part471
def part476 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,2],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,2],[(0,1),(2,3),(0,3),(0,2)]) ()
(.node (4,[0,2],[(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (4,[0,2],[(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (4,[0,2],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (4,[0,2],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part477 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,2],[(0,3),(0,3),(0,2)]) ()
(.node (4,[0,2],[(0,3),(0,2),(2,3),(0,3),(0,3)]) ()
(.node (4,[0,2],[(0,3),(0,2),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (4,[0,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (4,[0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part475 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,2],[(0,3),(0,2),(2,3),(0,3),(0,1)]) () part476 part477
def part479 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,3,2],[(0,3),(0,2),(2,3),(0,3),(0,2)]) ()
(.node (4,[0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[0,3,2],[(0,3),(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[0,3,2],[(0,3),(0,3)]) ()
(.node (4,[0,3,2],[(0,3),(0,2),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part480 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,3,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (4,[0,3,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,3,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part478 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,3,2],[(0,3),(0,3),(0,2)]) () part479 part480
def part474 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,2],[(0,3),(0,3),(0,3),(0,2)]) () part475 part478
def part466 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,2],[(0,1)]) () part467 part474
def part450 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,0,0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,2)]) () part451 part466
def part485 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,3,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (4,[0,3,2,1,2],[(0,3),(0,2),(2,3),(0,3),(0,3)]) ()
(.node (4,[0,3,2,1,2],[(0,3),(0,2),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (4,[0,3,2,1,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (4,[0,3,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,3,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part486 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,4],[(0,1),(3,3),(0,3),(0,2)]) ()
(.node (4,[0,3,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,3,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[0,4],[(0,1),(3,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[0,4],[(0,1),(3,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,4],[(0,1),(3,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part484 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,3,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part485 part486
def part488 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,4,1,2],[(0,1),(3,3),(0,3),(0,3)]) ()
(.node (4,[0,4,1,2],[(0,1),(3,3),(0,3),(0,1)]) ()
(.node (4,[0,4],[(0,1),(3,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[0,4,1,2],[(0,1),(3,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (4,[0,4,1,2],[(0,1),(3,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[0,4,1,2],[(0,1),(3,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part489 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[0,4,1,2,1],[(0,1),(3,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[0,4,1,2,1],[(0,1),(3,3),(0,3),(0,2)]) ()
(.node (4,[0,4,1,2,1],[(0,1),(3,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (4,[0,4,1,2,1],[(0,1),(3,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (4,[0,4,1,2,1],[(0,1),(3,3),(0,3),(0,3),(0,3)]) ()
(.node (4,[0,4,1,2,1],[(0,1),(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part487 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,4,1,2],[(0,1),(3,3),(0,3),(0,3),(0,3)]) () part488 part489
def part483 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,4],[(0,1),(3,3),(0,3),(0,3),(0,2)]) () part484 part487
def part492 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[2],[(0,3),(0,1),(1,3),(0,3),(0,3)]) ()
(.node (4,[2],[(0,3),(0,1),(1,3),(0,3),(0,1)]) ()
(.node (4,[2],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (4,[2],[(0,3),(0,1),(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (4,[2],[(2,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (4,[2],[(2,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part493 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[2],[(2,3),(0,3),(0,3)]) ()
(.node (4,[2],[(2,3),(0,3),(0,1)]) ()
(.node (4,[2],[(2,3),(0,2)]) ()
.empty
.empty)
(.node (4,[2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (4,[2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part491 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[2],[(2,3),(0,1),(2,3),(0,3),(0,3)]) () part492 part493
def part495 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[2],[(4,3),(0,3),(0,3)]) ()
(.node (4,[2],[(4,3),(0,3),(0,1)]) ()
(.node (4,[2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (4,[2],[(4,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (4,[2],[(4,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[2],[(4,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part496 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (4,[2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (4,[2],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (4,[2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part494 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[2],[(4,3),(0,3),(0,3),(0,3)]) () part495 part496
def part490 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[2],[(2,3),(0,3),(0,3),(0,3)]) () part491 part494
def part482 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[2],[]) () part483 part490
def part500 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[2,1,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (4,[2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[2,1,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[2,1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[2,1,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part501 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[3,2],[(2,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (4,[2,1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[2,1,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[3,2],[(2,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[3,2],[(2,3),(0,2)]) ()
(.node (4,[3,2],[(2,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part499 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[2,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part500 part501
def part503 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[3,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[3,2],[(2,3),(0,3),(0,3)]) ()
(.node (4,[3,2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (4,[3,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[3,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[3,2],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part504 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[3,2,1,2],[(2,3),(0,2)]) ()
(.node (4,[3,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (4,[3,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (4,[3,2,1,2],[(2,3),(0,3),(0,2)]) ()
(.node (4,[3,2,1,2],[(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part502 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[3,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,1)]) () part503 part504
def part498 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[3,2],[(2,3),(0,3),(0,1)]) () part499 part502
def part507 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[3,2,1,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[3,2,1,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[3,2,1,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (4,[3,2,1,2],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (4,[3,2,1,2,1],[(2,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (4,[3,2,1,2,1],[(2,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part508 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[3,2,1,2,1],[(2,3),(0,3),(0,3)]) ()
(.node (4,[3,2,1,2,1],[(2,3),(0,3),(0,1)]) ()
(.node (4,[3,2,1,2,1],[(2,3),(0,2)]) ()
.empty
.empty)
(.node (4,[3,2,1,2,1],[(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (4,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part506 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[3,2,1,2,1],[(2,3),(0,1),(2,3),(0,3),(0,3)]) () part507 part508
def part510 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[4],[(0,3),(0,3),(0,3)]) ()
(.node (4,[4],[(0,3),(0,3),(0,1)]) ()
(.node (4,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (4,[4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (4,[4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (4,[4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part511 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[4],[(5,3),(0,3),(0,2)]) ()
(.node (4,[4],[(5,3),(0,3),(0,1)]) ()
(.node (4,[4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (4,[4],[(5,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[4],[(5,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part509 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[4],[(0,3),(0,3),(0,3),(0,3)]) () part510 part511
def part505 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,3)]) () part506 part509
def part497 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[3,2,1,2],[(2,3),(0,3),(0,3)]) () part498 part505
def part481 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part482 part497
def part449 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[0,3,2,1,2],[(0,3),(0,2),(2,3),(0,3),(0,1)]) () part450 part481
def part385 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[2,4],[(0,3),(0,3),(0,3),(0,2)]) () part386 part449
def part257 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (3,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) () part258 part385
def part1 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (1,[2,2,1,2],[(4,3),(0,3),(0,3),(0,2)]) () part2 part257
def part520 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[4,1,2],[(5,3),(0,3),(0,2)]) ()
(.node (4,[4],[(5,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[4],[(5,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[4,1,2],[(5,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[4,1,2],[(5,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[4,1,2],[(5,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part521 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[4,1,2,1,2],[(5,3),(0,3),(0,2)]) ()
(.node (4,[4,1,2],[(5,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[4,1,2],[(5,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[4,1,2,1,2],[(5,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[4,1,2,1,2],[(5,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[4,1,2,1,2],[(5,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part519 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[4,1,2],[(5,3),(0,3),(0,3),(0,2)]) () part520 part521
def part523 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[5,2],[(0,3),(0,3),(0,2)]) ()
(.node (4,[4,1,2,1,2],[(5,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[4,1,2,1,2],[(5,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[5,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[5,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part524 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[5,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (4,[5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[5,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[5,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[5,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[5,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part522 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[5,2],[(0,3),(0,3),(0,3),(0,2)]) () part523 part524
def part518 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[4,1,2,1,2],[(5,3),(0,3),(0,3),(0,2)]) () part519 part522
def part527 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (4,[5,2,1,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (4,[5,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[5,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (4,[5,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (4,[5,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[5,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part528 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,0,0],[(0,2)]) ()
(.node (4,[5,2,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (4,[5,2,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[0,0,0,0,0],[(0,1)]) ()
.empty
.empty))
(.node (5,[0,0,0,0,0],[(0,3),(0,1)]) ()
(.node (5,[0,0,0,0,0],[(0,3)]) ()
.empty
.empty)
.empty))
def part526 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[5,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) () part527 part528
def part530 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,0,0],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,0,0,0],[(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,0,0,0],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[0,0,0,0,0],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part531 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,0,1],[(0,3)]) ()
(.node (5,[0,0,0,0,1],[(0,2)]) ()
(.node (5,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (5,[0,0,0,0,1],[(0,3),(0,2)]) ()
(.node (5,[0,0,0,0,1],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part529 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,3)]) () part530 part531
def part525 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,0,0],[(0,3),(0,2)]) () part526 part529
def part517 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[5,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part518 part525
def part535 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,0,0,1],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,0,0,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,0,0,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part536 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,1,0],[(0,3),(0,3)]) ()
(.node (5,[0,0,0,1,0],[(0,3),(0,1)]) ()
(.node (5,[0,0,0,1,0],[(0,3)]) ()
.empty
.empty)
(.node (5,[0,0,0,1,0],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[0,0,0,1,0],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,0,1,0],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part534 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part535 part536
def part538 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,0,1,2],[(0,3)]) ()
(.node (5,[0,0,0,1,2],[(0,1)]) ()
.empty
.empty)
.empty))
def part539 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,0,1,2],[(0,3),(0,3)]) ()
(.node (5,[0,0,0,1,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[0,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part537 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,1,2],[(0,3),(0,1)]) () part538 part539
def part533 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,1,0],[(0,3),(0,3),(0,3)]) () part534 part537
def part542 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,1,4],[(0,3),(0,1)]) ()
(.node (5,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[0,0,0,1,4],[(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,0,1,4],[(0,3),(0,3)]) ()
(.node (5,[0,0,0,1,4],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part543 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,0,1,4],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,0,1,4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part541 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,1,4],[(0,3),(0,3),(0,1)]) () part542 part543
def part545 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,1,5],[(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,0,1,5],[(0,3),(0,2)]) ()
(.node (5,[0,0,0,1,5],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,0,1,5],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,0,1,5],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,0,1,5],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part546 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (5,[0,0,1,0,0],[(0,3),(0,2)]) ()
(.node (5,[0,0,1,0,0],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part544 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,1)]) () part545 part546
def part540 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,1,5],[(0,3)]) () part541 part544
def part532 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part533 part540
def part516 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,0,0,1],[(0,3),(0,3)]) () part517 part532
def part551 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,1,0,0],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,1,0,0],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,1,0,0],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part552 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,0,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,1,0,2],[(0,3),(0,2)]) ()
(.node (5,[0,0,1,0,2],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,1,0,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,1,0,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,1,0,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part550 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part551 part552
def part554 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,0,3],[(0,3),(0,1)]) ()
(.node (5,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[0,0,1,0,3],[(0,3),(0,3)]) ()
(.node (5,[0,0,1,0,3],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part555 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,1,0,3],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,1,0,3],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part553 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,0,3],[(0,3),(0,3),(0,1)]) () part554 part555
def part549 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) () part550 part553
def part558 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,1,2],[(0,3),(0,2)]) ()
(.node (5,[0,0,1,2],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,1,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part559 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,2,1],[(0,2)]) ()
(.node (5,[0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[0,0,1,2,1],[(0,3),(0,2)]) ()
(.node (5,[0,0,1,2,1],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part557 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part558 part559
def part561 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,1,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,1,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part562 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,4],[(0,3),(0,3)]) ()
(.node (5,[0,0,1,4],[(0,3),(0,2)]) ()
(.node (5,[0,0,1,4],[(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (5,[0,0,1,4],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,1,4],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part560 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part561 part562
def part556 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,2,1],[(0,3),(0,3)]) () part557 part560
def part548 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,2],[(0,2)]) () part549 part556
def part566 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,1,4],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,1,5,2],[(0,3),(0,2)]) ()
(.node (5,[0,0,1,5,2],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part567 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,1,5,2],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,1,5,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,1,5,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part565 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,5,2],[(0,3),(0,3)]) () part566 part567
def part569 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,2],[(0,1),(1,3),(0,3),(0,3)]) ()
(.node (5,[0,0,2],[(0,1),(1,3),(0,3),(0,1)]) ()
(.node (5,[0,0,2],[(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,2],[(0,1),(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[0,0,2],[(0,1),(1,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,2],[(0,1),(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part570 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,4],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,0,4],[(0,1),(2,3),(0,3),(0,2)]) ()
(.node (5,[0,0,4],[(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,0,4],[(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,0,4],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,0,4],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part568 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,2],[(0,1),(1,3),(0,3),(0,3),(0,3)]) () part569 part570
def part564 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part565 part568
def part573 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,0,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,0,4,1,2],[(0,1),(2,3),(0,3),(0,3)]) ()
(.node (5,[0,0,4,1,2],[(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[0,0,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[0,1,0,0,1],[(0,3),(0,2)]) ()
(.node (5,[0,0,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part574 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,0,0,1],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,1,0,0,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,1,0,0,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part572 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,0,0,1],[(0,3),(0,3)]) () part573 part574
def part576 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,0,2],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,1,0,2],[(0,3),(0,3)]) ()
(.node (5,[0,1,0,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[0,1,0,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,0,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part577 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,0,3,2],[(0,3),(0,2)]) ()
(.node (5,[0,1,0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,0,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (5,[0,1,0,3,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,0,3,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part575 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) () part576 part577
def part571 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part572 part575
def part563 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,4,1,2],[(0,1),(2,3),(0,3),(0,1)]) () part564 part571
def part547 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,4],[(0,3),(0,3),(0,3)]) () part548 part563
def part515 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,0,1,0,0],[(0,3),(0,3)]) () part516 part547
def part583 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,0,3,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[0,1,2],[(0,3)]) ()
(.node (5,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part584 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part582 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,2],[(0,3),(0,2)]) () part583 part584
def part586 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,2,1,2],[(0,3),(0,3)]) ()
(.node (5,[0,1,2,1,2],[(0,3)]) ()
(.node (5,[0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,1,2,1,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[0,1,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (5,[0,1,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part587 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,1,4],[(0,3),(0,3)]) ()
(.node (5,[0,1,4],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part585 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,2,1,2],[(0,3),(0,3),(0,3)]) () part586 part587
def part581 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part582 part585
def part590 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,1,4],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,1,4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[0,1,4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,4],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part591 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,5,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,1,5,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,5,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[0,1,5,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[0,1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part589 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,5,2],[(0,3),(0,2)]) () part590 part591
def part593 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,5,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,5,2,1],[(0,3),(0,2)]) ()
(.node (5,[0,1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,1,5,2,1],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,1,5,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (5,[0,1,5,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part594 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (5,[0,2],[(0,2),(1,3),(0,3),(0,1)]) ()
(.node (5,[0,2],[(0,2)]) ()
.empty
.empty)
.empty))
def part592 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1)]) () part593 part594
def part588 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,5,2],[(0,3),(0,3),(0,3),(0,3)]) () part589 part592
def part580 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,4],[(0,3),(0,3),(0,1)]) () part581 part588
def part598 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,2],[(0,2),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,2],[(0,2),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,2],[(0,2),(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[0,2],[(0,2),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[0,4],[(0,2),(2,3),(0,3),(0,2)]) ()
(.node (5,[0,4],[(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part599 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,4,1,2],[(0,2),(2,3),(0,3),(0,1)]) ()
(.node (5,[0,4],[(0,2),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[0,4],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[0,4],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3)]) ()
(.node (5,[0,4,1,2],[(0,2),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part597 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,4],[(0,2),(2,3),(0,3),(0,3)]) () part598 part599
def part601 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,2)]) ()
(.node (5,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part602 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (5,[1,0,0,1,2],[(0,3),(0,3)]) ()
(.node (5,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[1,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[1,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part600 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part601 part602
def part596 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) () part597 part600
def part605 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,0,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[1,0,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[1,0,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[1,0,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part606 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,0,3,2],[(0,3),(0,3)]) ()
(.node (5,[1,0,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[1,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[1,0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[1,0,3,2],[(0,3),(0,3),(0,2)]) ()
(.node (5,[1,0,3,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part604 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,0,2],[(0,3),(0,3),(0,3),(0,1)]) () part605 part606
def part608 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,0,3,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[1,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[1,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[1,0,3,2],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[1,0,3,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (5,[1,0,3,2,1],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part609 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[1,0,3,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (5,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part607 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,0,3,2,1],[(0,3),(0,3),(0,2)]) () part608 part609
def part603 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,0,3,2],[(0,3),(0,3),(0,3)]) () part604 part607
def part595 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part596 part603
def part579 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,2],[(0,2),(1,3),(0,3),(0,2)]) () part580 part595
def part614 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[1,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[1,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part615 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[1,2,1,2],[(0,3),(0,1)]) ()
(.node (5,[1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[1,2,1,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[1,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[1,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part613 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,2],[(0,3),(0,3),(0,3),(0,3)]) () part614 part615
def part617 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,2,1,2,1],[(0,3),(0,1)]) ()
(.node (5,[1,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[1,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (5,[1,2,1,2,1],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part618 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[1,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[1,4],[(0,3),(0,3)]) ()
(.node (5,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part616 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,2,1,2,1],[(0,3),(0,3),(0,2)]) () part617 part618
def part612 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part613 part616
def part621 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[1,4],[(0,3),(0,3),(0,3)]) ()
(.node (5,[1,4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[1,4],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[1,4],[(0,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part622 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[1,5,2],[(0,3),(0,3),(0,2)]) ()
(.node (5,[1,5,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[1,5,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[1,5,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part620 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,5,2],[(0,3),(0,3)]) () part621 part622
def part624 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[1,5,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[1,5,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[1,5,2,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[1,5,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part625 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[2],[(0,3),(1,3),(0,3),(0,1)]) ()
(.node (5,[2],[(0,3)]) ()
(.node (5,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (5,[2],[(0,3),(1,3),(0,3),(0,3)]) ()
(.node (5,[2],[(0,3),(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part623 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part624 part625
def part619 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part620 part623
def part611 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,4],[(0,3),(0,3),(0,1)]) () part612 part619
def part629 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[2,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[2],[(0,3),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[2],[(0,3),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[2,0,1,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[2,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[2,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part630 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[2,0,1,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (5,[2,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (5,[2,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[2,0,1,2,1],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[2,0,1,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (5,[2,0,1,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part628 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[2,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part629 part630
def part632 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[2,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[2,0,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (5,[2,0,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[2,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (5,[2,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[2,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part633 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[2,3,2],[(0,3),(0,3)]) ()
(.node (5,[2,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (5,[2,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (5,[2,3,2],[(0,3),(0,3),(0,2)]) ()
(.node (5,[2,3,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part631 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[2,2],[(0,3),(0,3),(0,3),(0,1)]) () part632 part633
def part627 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[2,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) () part628 part631
def part636 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[2,3,2,1,2],[(0,3),(0,3)]) ()
(.node (5,[2,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[2,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[2,3,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (5,[2,3,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (5,[2,3,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part637 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[4],[(0,3),(0,1)]) ()
(.node (5,[2,3,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[2,3,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (5,[2,3,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (5,[4],[(0,3),(0,3),(0,1)]) ()
(.node (5,[4],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part635 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[2,3,2,1,2],[(0,3),(0,3),(0,3)]) () part636 part637
def part639 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (5,[4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[4],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[4],[(0,3),(2,3),(0,3),(0,2)]) ()
(.node (5,[4],[(0,3),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part640 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[4],[(0,3),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[4],[(0,3),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[4],[(0,3),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (5,[4,1,2],[(0,3),(0,3)]) ()
(.node (5,[4,1,2],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part638 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[4],[(0,3),(2,3),(0,3),(0,3)]) () part639 part640
def part634 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[4],[(0,3),(0,3),(0,2)]) () part635 part638
def part626 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[2,3,2],[(0,3),(0,3),(0,3)]) () part627 part634
def part610 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[2],[(0,3),(1,3),(0,3),(0,3),(0,1)]) () part611 part626
def part578 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[1,2],[(0,3),(0,1)]) () part579 part610
def part514 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[0,1,0,3,2],[(0,3),(0,3),(0,2)]) () part515 part578
def part647 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[4,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[4,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[4,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[4,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[4,1,2],[(0,3),(2,3),(0,3),(0,1)]) ()
(.node (5,[4,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part648 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[4,1,2],[(0,3),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[4,1,2],[(0,3),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[4,1,2],[(0,3),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[4,1,2],[(0,3),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[4,1,2,1,2],[(0,3),(0,3)]) ()
(.node (5,[4,1,2,1,2],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part646 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[4,1,2],[(0,3),(2,3),(0,3),(0,2)]) () part647 part648
def part650 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[4,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[4,1,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (5,[4,1,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (5,[4,1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (5,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,1)]) ()
(.node (5,[4,1,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part651 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (5,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[6],[(0,3),(0,3),(0,1)]) ()
(.node (5,[6],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part649 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,2)]) () part650 part651
def part645 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[4,1,2,1,2],[(0,3),(0,3),(0,1)]) () part646 part649
def part654 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[6],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (5,[6],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[6],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[6],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[7,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[7,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part655 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[7,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (5,[7,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[7,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[7,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[7,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (5,[7,2,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part653 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[7,2],[(0,3),(0,3),(0,2)]) () part654 part655
def part657 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[7,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (5,[7,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[7,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (5,[7,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (5,[7,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (5,[7,2,1,2,1],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part658 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (5,[7,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (5,[7,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (5,[7,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (6,[0,2],[]) ()
(.node (5,[7,2,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part656 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[7,2,1,2,1],[(0,3),(0,3),(0,2)]) () part657 part658
def part652 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[7,2,1,2],[(0,3),(0,3),(0,2)]) () part653 part656
def part644 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[6],[(0,3),(0,3),(0,2)]) () part645 part652
def part662 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,2],[(1,3),(0,3),(0,1)]) ()
(.node (6,[0,2],[(1,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (6,[0,2],[(1,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (6,[0,2],[(1,3),(0,2)]) ()
.empty
.empty))
(.node (6,[0,2],[(1,3),(0,3),(0,3)]) ()
(.node (6,[0,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part663 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,2],[(3,3),(0,3),(0,1)]) ()
(.node (6,[0,2],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (6,[0,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (6,[0,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (6,[0,2],[(3,3),(0,3),(0,3)]) ()
(.node (6,[0,2],[(3,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part661 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[0,2],[(1,3),(0,3),(0,3),(0,1)]) () part662 part663
def part665 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,3,2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (6,[0,2],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (6,[0,2],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (6,[0,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (6,[0,3,2],[(1,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (6,[0,3,2],[(1,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part666 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,3,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (6,[0,3,2],[(1,3),(0,3),(0,2)]) ()
(.node (6,[0,3,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (6,[0,3,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (6,[0,3,2],[(1,3),(0,3),(0,3),(0,3)]) ()
(.node (6,[0,3,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part664 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[0,3,2],[(1,3),(0,2)]) () part665 part666
def part660 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[0,2],[(3,3),(0,3),(0,3),(0,1)]) () part661 part664
def part669 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,3,2,1,2],[(1,3),(0,2)]) ()
(.node (6,[0,3,2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (6,[0,3,2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (6,[0,3,2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (6,[0,3,2,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (6,[0,3,2,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part670 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (6,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (6,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (6,[0,3,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (6,[0,4],[(4,3),(0,3),(0,2)]) ()
(.node (6,[0,4],[(4,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part668 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[0,3,2,1,2],[(1,3),(0,3),(0,3)]) () part669 part670
def part672 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,4],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (6,[0,4],[(4,3),(0,3),(0,3),(0,2)]) ()
(.node (6,[0,4],[(4,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (6,[0,4],[(4,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (6,[0,4,1,2],[(4,3),(0,3),(0,2)]) ()
(.node (6,[0,4,1,2],[(4,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part673 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,4,1,2],[(4,3),(0,3),(0,3),(0,3)]) ()
(.node (6,[0,4,1,2],[(4,3),(0,3),(0,3),(0,2)]) ()
(.node (6,[0,4,1,2],[(4,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (6,[0,4,1,2,1],[(4,3),(0,3),(0,1)]) ()
(.node (6,[0,4,1,2],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part671 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[0,4,1,2],[(4,3),(0,3),(0,3)]) () part672 part673
def part667 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[0,4],[(4,3),(0,3),(0,3)]) () part668 part671
def part659 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[0,3,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) () part660 part667
def part643 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[0,2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) () part644 part659
def part678 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (6,[0,4,1,2,1],[(4,3),(0,3),(0,3),(0,3)]) ()
(.node (6,[0,4,1,2,1],[(4,3),(0,3),(0,3),(0,1)]) ()
(.node (6,[0,4,1,2,1],[(4,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (6,[0,4,1,2,1],[(4,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,0,0,0],[]) ()
(.node (6,[0,4,1,2,1],[(4,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part679 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,0,0],[(1,3),(0,2)]) ()
(.node (7,[0,0,0,0,0],[(1,3)]) ()
(.node (7,[0,0,0,0,0],[(1,2)]) ()
.empty
.empty)
(.node (7,[0,0,0,0,0],[(1,3),(0,1)]) ()
.empty
.empty))
(.node (7,[0,0,0,0,0],[(1,3),(0,3),(0,1)]) ()
(.node (7,[0,0,0,0,0],[(1,3),(0,3)]) ()
.empty
.empty)
.empty))
def part677 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,0,0],[(1,1)]) () part678 part679
def part681 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,0,0],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,0,0,0,0],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,0,0,0],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (7,[0,0,0,0,0],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,0,0,1],[(1,2)]) ()
(.node (7,[0,0,0,0,1],[(1,1)]) ()
.empty
.empty)
.empty))
def part682 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,0,1],[(1,3),(0,3),(0,1)]) ()
(.node (7,[0,0,0,0,1],[(1,3),(0,2)]) ()
(.node (7,[0,0,0,0,1],[(1,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,0,0,1],[(1,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,0,0,0,1],[(1,3),(0,3),(0,3)]) ()
(.node (7,[0,0,0,0,1],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part680 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,0,1],[(1,3)]) () part681 part682
def part676 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,0,0],[(1,3),(0,3),(0,2)]) () part677 part680
def part685 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,0,0,1,0],[(1,3)]) ()
(.node (7,[0,0,0,1,0],[(1,2)]) ()
.empty
.empty)
.empty))
def part686 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,1,0],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,0,0,1,0],[(1,3),(0,3)]) ()
(.node (7,[0,0,0,1,0],[(1,3),(0,2)]) ()
.empty
.empty)
(.node (7,[0,0,0,1,0],[(1,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[0,0,0,1,0],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,0,1,0],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part684 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,1,0],[(1,3),(0,1)]) () part685 part686
def part688 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,0,1,2],[]) ()
(.node (7,[0,0,0,1,0],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part689 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,1,2],[(1,3)]) ()
(.node (7,[0,0,0,1,2],[(1,2)]) ()
(.node (7,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty)
(.node (7,[0,0,0,1,2],[(1,3),(0,2)]) ()
(.node (7,[0,0,0,1,2],[(1,3),(0,1)]) ()
.empty
.empty)
.empty))
def part687 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part688 part689
def part683 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,1,0],[(1,3),(0,3),(0,3),(0,2)]) () part684 part687
def part675 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,1)]) () part676 part683
def part693 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,0,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,0,0,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,0,1,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,0,0,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,0,0,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part694 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,1,4],[(1,3),(0,3)]) ()
(.node (7,[0,0,0,1,4],[(1,3),(0,1)]) ()
(.node (7,[0,0,0,1,4],[(1,3)]) ()
.empty
.empty)
(.node (7,[0,0,0,1,4],[(1,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,0,1,4],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,0,0,1,4],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part692 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,1,4],[(1,2)]) () part693 part694
def part696 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,1,5],[(1,2)]) ()
(.node (7,[0,0,0,1,4],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,0,1,4],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,0,1,4],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (7,[0,0,0,1,5],[(1,3),(0,1)]) ()
(.node (7,[0,0,0,1,5],[(1,3)]) ()
.empty
.empty)
.empty))
def part697 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,0,1,5],[(1,3),(0,3),(0,3)]) ()
(.node (7,[0,0,0,1,5],[(1,3),(0,3),(0,1)]) ()
(.node (7,[0,0,0,1,5],[(1,3),(0,3)]) ()
.empty
.empty)
(.node (7,[0,0,0,1,5],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,0,1,5],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,0,1,5],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part695 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,1,5],[(1,3),(0,2)]) () part696 part697
def part691 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,1,4],[(1,3),(0,3),(0,3)]) () part692 part695
def part700 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,0,0],[(1,3),(0,3)]) ()
(.node (7,[0,0,1,0,0],[(1,3),(0,1)]) ()
(.node (7,[0,0,1,0,0],[(1,3)]) ()
.empty
.empty)
(.node (7,[0,0,1,0,0],[(1,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,1,0,0],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,0,1,0,0],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part701 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,0,2],[(1,3)]) ()
(.node (7,[0,0,1,0,0],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,1,0,0],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,1,0,0],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (7,[0,0,1,0,2],[(1,3),(0,2)]) ()
(.node (7,[0,0,1,0,2],[(1,3),(0,1)]) ()
.empty
.empty)
.empty))
def part699 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,0,0],[(1,3),(0,3),(0,3)]) () part700 part701
def part703 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,0,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,1,0,2],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,0,1,0,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,1,0,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,0,1,0,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,0,1,0,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part704 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,0,3],[(1,3),(0,3)]) ()
(.node (7,[0,0,1,0,3],[(1,3),(0,2)]) ()
(.node (7,[0,0,1,0,3],[(1,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (7,[0,0,1,0,3],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,0,1,0,3],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part702 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,0,3],[(1,3)]) () part703 part704
def part698 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,0,2],[(1,3),(0,3)]) () part699 part702
def part690 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,1,5],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part691 part698
def part674 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,0,1,2],[(1,3),(0,3)]) () part675 part690
def part642 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (6,[0,4,1,2,1],[(4,3),(0,3),(0,2)]) () part643 part674
def part710 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,2],[(1,1)]) ()
(.node (7,[0,0,1,0,3],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,1,0,3],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,1,0,3],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (7,[0,0,1,2],[(1,3),(0,1)]) ()
(.node (7,[0,0,1,2],[(1,3)]) ()
.empty
.empty)
.empty))
def part711 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,2],[(1,3),(0,3),(0,3)]) ()
(.node (7,[0,0,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (7,[0,0,1,2],[(1,3),(0,3)]) ()
.empty
.empty)
(.node (7,[0,0,1,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part709 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,2],[(1,3),(0,2)]) () part710 part711
def part713 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,2,1],[(1,3),(0,2)]) ()
(.node (7,[0,0,1,2,1],[(1,3)]) ()
(.node (7,[0,0,1,2,1],[(1,1)]) ()
.empty
.empty)
(.node (7,[0,0,1,2,1],[(1,3),(0,1)]) ()
.empty
.empty))
(.node (7,[0,0,1,2,1],[(1,3),(0,3),(0,1)]) ()
(.node (7,[0,0,1,2,1],[(1,3),(0,3)]) ()
.empty
.empty)
.empty))
def part714 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,1,2,1],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (7,[0,0,1,2,1],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,1,4],[(1,3),(0,1)]) ()
(.node (7,[0,0,1,4],[(1,3)]) ()
.empty
.empty)
.empty))
def part712 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,2,1],[(1,3),(0,3),(0,2)]) () part713 part714
def part708 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part709 part712
def part717 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,4],[(1,3),(0,3),(0,3)]) ()
(.node (7,[0,0,1,4],[(1,3),(0,3),(0,1)]) ()
(.node (7,[0,0,1,4],[(1,3),(0,3)]) ()
.empty
.empty)
(.node (7,[0,0,1,4],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,1,4],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,1,4],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part718 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,1,5,2],[(1,3),(0,3)]) ()
(.node (7,[0,0,1,5,2],[(1,3),(0,1)]) ()
(.node (7,[0,0,1,5,2],[(1,3)]) ()
.empty
.empty)
(.node (7,[0,0,1,5,2],[(1,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,1,5,2],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,0,1,5,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part716 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,4],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part717 part718
def part720 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,2],[]) ()
(.node (7,[0,0,1,5,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,1,5,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,1,5,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (7,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (7,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part721 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,2],[(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,2],[(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (7,[0,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part719 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) () part720 part721
def part715 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,5,2],[(1,3),(0,3),(0,3)]) () part716 part719
def part707 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,4],[(1,3),(0,2)]) () part708 part715
def part725 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,2],[(2,3),(0,3),(0,3)]) ()
(.node (7,[0,0,2],[(2,3),(0,3),(0,1)]) ()
(.node (7,[0,0,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part726 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,3,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (7,[0,0,3,2],[(0,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (7,[0,0,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,3,2],[(0,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,3,2],[(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,3,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part724 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,2],[(2,3),(0,3),(0,3),(0,3)]) () part725 part726
def part728 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,3,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,3,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (7,[0,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (7,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part729 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,3,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (7,[0,0,3,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,3,2,1],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[0,0,3,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part727 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,3)]) () part728 part729
def part723 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,3,2],[(0,3),(0,3),(0,2)]) () part724 part727
def part732 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,4],[(3,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,4],[(3,3),(0,3),(0,2)]) ()
(.node (7,[0,0,4],[(3,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,4],[(3,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,0,4],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (7,[0,0,4],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part733 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,0,4,1,2],[(3,3),(0,3),(0,2)]) ()
(.node (7,[0,0,4,1,2],[(3,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,0,4,1,2],[(3,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (7,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part731 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,4],[(3,3),(0,3),(0,3),(0,3),(0,1)]) () part732 part733
def part735 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,0,0,1],[(1,3),(0,3),(0,1)]) ()
(.node (7,[0,1,0,0,1],[(1,3),(0,2)]) ()
(.node (7,[0,1,0,0,1],[(1,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,1,0,0,1],[(1,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,1,0,0,1],[(1,3),(0,3),(0,3)]) ()
(.node (7,[0,1,0,0,1],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part736 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,0,2],[(1,3),(0,1)]) ()
(.node (7,[0,1,0,0,1],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,1,0,0,1],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (7,[0,1,0,2],[(1,3),(0,3)]) ()
(.node (7,[0,1,0,2],[(1,3),(0,2)]) ()
.empty
.empty)
.empty))
def part734 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,0,0,1],[(1,3),(0,3),(0,3),(0,1)]) () part735 part736
def part730 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) () part731 part734
def part722 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part723 part730
def part706 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,2],[(0,3),(0,3),(0,3),(0,2)]) () part707 part722
def part741 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,0,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,1,0,2],[(1,3),(0,3),(0,3)]) ()
(.node (7,[0,1,0,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[0,1,0,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[0,1,0,3,2],[(1,3),(0,1)]) ()
(.node (7,[0,1,0,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part742 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,0,3,2],[(1,3),(0,3),(0,3)]) ()
(.node (7,[0,1,0,3,2],[(1,3),(0,3),(0,1)]) ()
(.node (7,[0,1,0,3,2],[(1,3),(0,3)]) ()
.empty
.empty)
(.node (7,[0,1,0,3,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,1,0,3,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,1,0,3,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part740 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,0,3,2],[(1,3),(0,2)]) () part741 part742
def part744 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,2],[(1,3),(0,3)]) ()
(.node (7,[0,1,2],[(1,3),(0,1)]) ()
(.node (7,[0,1,2],[(1,2)]) ()
.empty
.empty)
(.node (7,[0,1,2],[(1,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part745 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,2,1,2],[(1,2)]) ()
(.node (7,[0,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (7,[0,1,2,1,2],[(1,3),(0,2)]) ()
(.node (7,[0,1,2,1,2],[(1,3),(0,1)]) ()
.empty
.empty)
.empty))
def part743 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,2],[(1,3),(0,3),(0,3)]) () part744 part745
def part739 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,0,3,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part740 part743
def part748 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,1,2,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,1,2,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,1,2,1,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,1,2,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,1,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part749 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,4],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,1,4],[(1,3),(0,3)]) ()
(.node (7,[0,1,4],[(1,3),(0,2)]) ()
.empty
.empty)
(.node (7,[0,1,4],[(1,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[0,1,4],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,1,4],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part747 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,4],[(1,3),(0,1)]) () part748 part749
def part751 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,5,2],[(1,3),(0,3)]) ()
(.node (7,[0,1,5,2],[(1,3),(0,1)]) ()
(.node (7,[0,1,4],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (7,[0,1,5,2],[(1,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,1,5,2],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,1,5,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part752 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,5,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,1,5,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,1,5,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (7,[0,1,5,2,1],[(1,3),(0,2)]) ()
(.node (7,[0,1,5,2,1],[(1,3),(0,1)]) ()
.empty
.empty)
.empty))
def part750 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,5,2],[(1,3),(0,3),(0,3)]) () part751 part752
def part746 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,4],[(1,3),(0,3),(0,3),(0,2)]) () part747 part750
def part738 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,2,1,2],[(1,3),(0,3)]) () part739 part746
def part756 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,1,5,2,1],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,1,5,2,1],[(1,3),(0,3),(0,2)]) ()
(.node (7,[0,1,5,2,1],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,1,5,2,1],[(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,1,5,2,1],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[0,1,5,2,1],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part757 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,2],[(0,3),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,2],[(0,3),(1,3),(0,3),(0,2)]) ()
(.node (7,[0,2],[(0,3),(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,2],[(0,3),(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,2],[(0,3),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (7,[0,2],[(0,3),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part755 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,2],[(0,3)]) () part756 part757
def part759 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,2],[(1,1),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,2],[(1,1),(1,3),(0,3),(0,2)]) ()
(.node (7,[0,2],[(1,1),(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,2],[(1,1),(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,2],[(1,1),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (7,[0,2],[(1,1),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part760 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (7,[0,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (7,[0,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (7,[0,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part758 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,2,1,2],[(0,3),(0,3)]) () part759 part760
def part754 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,2],[(1,1)]) () part755 part758
def part763 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (7,[0,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (7,[0,2,1,2,1],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (7,[0,2,1,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part764 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,4],[(0,3),(0,3),(0,3)]) ()
(.node (7,[0,4],[(0,3),(0,3),(0,1)]) ()
(.node (7,[0,4],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (7,[0,4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[0,4],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part762 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,2,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part763 part764
def part766 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,4],[(1,1),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,4],[(1,1),(2,3),(0,3),(0,2)]) ()
(.node (7,[0,4],[(1,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[0,4],[(1,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[0,4],[(1,1),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (7,[0,4],[(1,1),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part767 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,4,1,2],[(1,1),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[0,4,1,2],[(1,1),(2,3),(0,3),(0,3)]) ()
(.node (7,[0,4,1,2],[(1,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (7,[0,4,1,2],[(1,1),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (7,[0,4,1,2],[(1,1),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part765 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,4,1,2],[(1,1),(2,3),(0,3),(0,1)]) () part766 part767
def part761 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part762 part765
def part753 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part754 part761
def part737 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,5,2,1],[(1,3),(0,3)]) () part738 part753
def part705 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,1,0,2],[(1,3),(0,3),(0,1)]) () part706 part737
def part641 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,0,1,0,3],[(1,3),(0,3),(0,3)]) () part642 part705
def part513 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (5,[4,1,2],[(0,3),(0,3),(0,1)]) () part514 part641
def part775 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,4,1,2,1],[(1,1),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,4,1,2,1],[(1,1),(2,3),(0,3),(0,3)]) ()
(.node (7,[0,4,1,2,1],[(1,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[0,4,1,2,1],[(1,1),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[0,5,2],[(0,3),(0,3)]) ()
(.node (7,[0,4,1,2,1],[(1,1),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part776 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,5,2],[(0,3),(0,3),(0,3)]) ()
(.node (7,[0,5,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[0,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[0,5,2,1,2],[(0,3),(0,3)]) ()
(.node (7,[0,5,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part774 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,5,2],[(0,3),(0,3),(0,1)]) () part775 part776
def part778 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[0,5,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[0,5,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (7,[0,5,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[0,5,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[1,0,0,1,2],[(1,3),(0,2)]) ()
(.node (7,[0,5,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part779 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,0,0,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[1,0,0,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (7,[1,0,0,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[1,0,0,1,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (7,[1,0,0,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[1,0,0,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part777 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,0,0,1,2],[(1,3),(0,3)]) () part778 part779
def part773 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,5,2,1,2],[(0,3),(0,3),(0,1)]) () part774 part777
def part782 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,0,2],[(1,3),(0,3),(0,3)]) ()
(.node (7,[1,0,2],[(1,3),(0,3),(0,1)]) ()
(.node (7,[1,0,2],[(1,3),(0,3)]) ()
.empty
.empty)
(.node (7,[1,0,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[1,0,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[1,0,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part783 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,0,3,2],[(1,3),(0,3),(0,2)]) ()
(.node (7,[1,0,3,2],[(1,3),(0,3)]) ()
(.node (7,[1,0,3,2],[(1,3),(0,2)]) ()
.empty
.empty)
(.node (7,[1,0,3,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[1,0,3,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[1,0,3,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part781 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,0,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part782 part783
def part785 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,0,3,2,1],[(1,3),(0,3),(0,1)]) ()
(.node (7,[1,0,3,2,1],[(1,3),(0,2)]) ()
(.node (7,[1,0,3,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (7,[1,0,3,2,1],[(1,3),(0,3)]) ()
.empty
.empty))
(.node (7,[1,0,3,2,1],[(1,3),(0,3),(0,3)]) ()
(.node (7,[1,0,3,2,1],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part786 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,2],[(1,3)]) ()
(.node (7,[1,0,3,2,1],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[1,0,3,2,1],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (7,[1,2],[(1,3),(0,3)]) ()
(.node (7,[1,2],[(1,3),(0,2)]) ()
.empty
.empty)
.empty))
def part784 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,0,3,2,1],[(1,3),(0,3),(0,3),(0,1)]) () part785 part786
def part780 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,0,3,2],[(1,3),(0,3),(0,3),(0,2)]) () part781 part784
def part772 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,0,2],[(1,3),(0,2)]) () part773 part780
def part790 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[1,2],[(1,3),(0,3),(0,3)]) ()
(.node (7,[1,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[1,2,1,2],[(1,3)]) ()
(.node (7,[1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part791 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,2,1,2],[(1,3),(0,3),(0,3)]) ()
(.node (7,[1,2,1,2],[(1,3),(0,3),(0,1)]) ()
(.node (7,[1,2,1,2],[(1,3),(0,3)]) ()
.empty
.empty)
(.node (7,[1,2,1,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[1,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[1,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part789 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,2,1,2],[(1,3),(0,2)]) () part790 part791
def part793 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,2,1,2,1],[(1,3),(0,3),(0,1)]) ()
(.node (7,[1,2,1,2,1],[(1,3),(0,2)]) ()
(.node (7,[1,2,1,2,1],[(1,3)]) ()
.empty
.empty)
(.node (7,[1,2,1,2,1],[(1,3),(0,3)]) ()
.empty
.empty))
(.node (7,[1,2,1,2,1],[(1,3),(0,3),(0,3)]) ()
(.node (7,[1,2,1,2,1],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part794 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,4],[(1,3),(0,3)]) ()
(.node (7,[1,2,1,2,1],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[1,2,1,2,1],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[1,4],[(1,3),(0,2)]) ()
.empty
.empty))
(.node (7,[1,4],[(1,3),(0,3),(0,2)]) ()
(.node (7,[1,4],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part792 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,2,1,2,1],[(1,3),(0,3),(0,3),(0,1)]) () part793 part794
def part788 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,2,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part789 part792
def part797 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,5,2],[(1,3),(0,2)]) ()
(.node (7,[1,4],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[1,4],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[1,4],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (7,[1,5,2],[(1,3),(0,3),(0,1)]) ()
(.node (7,[1,5,2],[(1,3),(0,3)]) ()
.empty
.empty)
.empty))
def part798 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,5,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (7,[1,5,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[1,5,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (7,[1,5,2],[(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[1,5,2,1,2],[(1,3),(0,3)]) ()
(.node (7,[1,5,2,1,2],[(1,3),(0,2)]) ()
.empty
.empty)
.empty))
def part796 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,5,2],[(1,3),(0,3),(0,2)]) () part797 part798
def part800 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[1,5,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[1,5,2,1,2],[(1,3),(0,3),(0,3)]) ()
(.node (7,[1,5,2,1,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[1,5,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[2],[(1,2)]) ()
(.node (7,[1,5,2,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part801 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[2],[(1,2),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[2],[(1,2),(1,3),(0,3),(0,3)]) ()
(.node (7,[2],[(1,2),(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (7,[2],[(1,2),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (7,[2],[(1,2),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part799 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[2],[(1,2),(1,3),(0,3),(0,1)]) () part800 part801
def part795 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,5,2,1,2],[(1,3),(0,3),(0,1)]) () part796 part799
def part787 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,4],[(1,3),(0,3),(0,3)]) () part788 part795
def part771 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[1,2],[(1,3),(0,3),(0,1)]) () part772 part787
def part806 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[4],[(1,2),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[4],[(1,2),(2,3),(0,3),(0,3)]) ()
(.node (7,[4],[(1,2),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (7,[4],[(1,2),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (7,[4,1,2],[(1,2),(2,3),(0,3),(0,1)]) ()
(.node (7,[4],[(1,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part807 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (7,[4,1,2],[(1,2),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (7,[4,1,2],[(1,2),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (7,[4,1,2],[(1,2),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (7,[4,1,2],[(1,2),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (7,[4,1,2,1,2],[(1,2),(2,3),(0,3),(0,2)]) ()
(.node (7,[4,1,2,1,2],[(1,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part805 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[4,1,2],[(1,2),(2,3),(0,3),(0,2)]) () part806 part807
def part809 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,0,2],[]) ()
(.node (7,[4,1,2,1,2],[(1,2),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (7,[4,1,2,1,2],[(1,2),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (7,[4,1,2,1,2],[(1,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (8,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,2)]) ()
(.node (8,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part810 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,0,2],[(0,3),(0,3),(0,3)]) ()
(.node (8,[0,0,2],[(0,3),(0,3),(0,1)]) ()
(.node (8,[0,0,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (8,[0,0,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (8,[0,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (8,[0,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part808 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) () part809 part810
def part804 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[4,1,2,1,2],[(1,2),(2,3),(0,3),(0,3)]) () part805 part808
def part813 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,0,2],[(2,3),(0,3),(0,3)]) ()
(.node (8,[0,0,2],[(2,3),(0,3),(0,1)]) ()
(.node (8,[0,0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (8,[0,0,2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (8,[0,0,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (8,[0,0,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part814 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,0,3,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) ()
(.node (8,[0,0,3,2],[(0,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (8,[0,0,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (8,[0,0,3,2],[(0,3),(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (8,[0,0,3,2],[(0,3),(0,3),(0,1)]) ()
(.node (8,[0,0,3,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part812 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,0,2],[(2,3),(0,3),(0,3),(0,3)]) () part813 part814
def part816 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,0,3,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (8,[0,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (8,[0,0,3,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (8,[0,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (8,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,1)]) ()
(.node (8,[0,0,3,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part817 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,0,3,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (8,[0,0,3,2,1],[(0,3),(0,2)]) ()
(.node (8,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (8,[0,0,3,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (8,[0,0,3,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part815 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,2)]) () part816 part817
def part811 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,0,3,2],[(0,3),(0,3),(0,2)]) () part812 part815
def part803 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,0,2],[(0,3),(0,3),(0,3),(0,3)]) () part804 part811
def part821 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,0,4],[(3,3),(0,3),(0,1)]) ()
(.node (8,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (8,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (8,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (8,[0,0,4],[(3,3),(0,3),(0,3)]) ()
(.node (8,[0,0,4],[(3,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part822 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (8,[0,0,4,1,2],[(3,3),(0,3),(0,1)]) ()
(.node (8,[0,0,4],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (8,[0,0,4],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (8,[0,0,4],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (8,[0,0,4,1,2],[(3,3),(0,3),(0,3)]) ()
(.node (8,[0,0,4,1,2],[(3,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part820 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,0,4],[(3,3),(0,3),(0,3),(0,1)]) () part821 part822
def part824 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[0,0,0,0,0],[]) ()
(.node (8,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,3)]) ()
(.node (8,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (8,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[0,0,0,0,1],[(1,3),(0,3),(0,2)]) ()
(.node (10,[0,0,0,0,1],[(1,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part825 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (10,[0,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (10,[0,0,0,1,2],[]) ()
.empty
.empty)
.empty))
def part823 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[0,0,0,0,1],[(1,3),(0,3),(0,3)]) () part824 part825
def part819 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,1)]) () part820 part823
def part828 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (10,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[0,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (10,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[1,0,0,0,0],[]) ()
(.node (10,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part829 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,0,0],[(0,3),(0,2)]) ()
(.node (10,[1,0,0,0,0],[(0,3)]) ()
(.node (10,[1,0,0,0,0],[(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,0,0,0],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,0,0,0],[(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,0,0,0],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part827 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,0,0],[(0,1)]) () part828 part829
def part831 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,0,0],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,0,0,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,0,0,0],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (10,[1,0,0,0,0],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[1,0,0,0,1],[(0,2)]) ()
(.node (10,[1,0,0,0,1],[(0,1)]) ()
.empty
.empty)
.empty))
def part832 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,0,1],[(0,3),(0,3)]) ()
(.node (10,[1,0,0,0,1],[(0,3),(0,2)]) ()
(.node (10,[1,0,0,0,1],[(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (10,[1,0,0,0,1],[(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,0,0,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part830 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,0,1],[(0,3)]) () part831 part832
def part826 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,0,0],[(0,3),(0,3),(0,2)]) () part827 part830
def part818 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) () part819 part826
def part802 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (8,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) () part803 part818
def part770 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[4],[(1,2),(2,3),(0,3),(0,1)]) () part771 part802
def part838 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,0,1],[(0,3),(0,3),(0,3),(0,3)]) ()
(.node (10,[1,0,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[1,0,0,0,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,0,1,0],[(0,2)]) ()
(.node (10,[1,0,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part839 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,1,0],[(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,0,1,0],[(0,3),(0,2)]) ()
(.node (10,[1,0,0,1,0],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[1,0,0,1,0],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (10,[1,0,0,1,0],[(0,3),(0,3),(0,3)]) ()
(.node (10,[1,0,0,1,0],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part837 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,1,0],[(0,3)]) () part838 part839
def part841 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,1,2],[(0,2)]) ()
(.node (10,[1,0,0,1,0],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,0,0,1,0],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,0,1,2],[]) ()
.empty
.empty))
(.node (10,[1,0,0,1,2],[(0,3),(0,1)]) ()
(.node (10,[1,0,0,1,2],[(0,3)]) ()
.empty
.empty)
.empty))
def part842 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (10,[1,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,0,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (10,[1,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part840 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,1,2],[(0,3),(0,2)]) () part841 part842
def part836 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) () part837 part840
def part845 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,1,4],[(0,3),(0,2)]) ()
(.node (10,[1,0,0,1,4],[(0,3)]) ()
(.node (10,[1,0,0,1,4],[(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,0,1,4],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,0,1,4],[(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,0,1,4],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part846 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,1,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,0,1,4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (10,[1,0,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[1,0,0,1,5],[(0,3)]) ()
(.node (10,[1,0,0,1,5],[(0,2)]) ()
.empty
.empty)
.empty))
def part844 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,1,4],[(0,3),(0,3),(0,2)]) () part845 part846
def part848 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,0,1,5],[(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,0,1,5],[(0,3),(0,3)]) ()
(.node (10,[1,0,0,1,5],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,0,1,5],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,0,1,5],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part849 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,0,0],[(0,3),(0,1)]) ()
(.node (10,[1,0,1,0,0],[(0,3)]) ()
(.node (10,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty)
(.node (10,[1,0,1,0,0],[(0,3),(0,3)]) ()
(.node (10,[1,0,1,0,0],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part847 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,2)]) () part848 part849
def part843 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,1,5],[(0,3),(0,1)]) () part844 part847
def part835 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part836 part843
def part853 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,0,0],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,1,0,0],[(0,3),(0,3),(0,3)]) ()
(.node (10,[1,0,1,0,0],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,1,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,1,0,2],[(0,3)]) ()
(.node (10,[1,0,1,0,0],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part854 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,0,2],[(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,1,0,2],[(0,3),(0,3)]) ()
(.node (10,[1,0,1,0,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,1,0,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,1,0,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part852 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,0,2],[(0,3),(0,1)]) () part853 part854
def part856 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,0,3],[(0,3),(0,2)]) ()
(.node (10,[1,0,1,0,3],[(0,3)]) ()
(.node (10,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (10,[1,0,1,0,3],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,1,0,3],[(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,1,0,3],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part857 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,0,3],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,0,1,0,3],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,1,0,3],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (10,[1,0,1,0,3],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[1,0,1,2],[(0,3)]) ()
(.node (10,[1,0,1,2],[(0,1)]) ()
.empty
.empty)
.empty))
def part855 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,0,3],[(0,3),(0,3),(0,2)]) () part856 part857
def part851 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) () part852 part855
def part860 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,1,2],[(0,3),(0,3)]) ()
(.node (10,[1,0,1,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part861 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,2,1],[(0,3),(0,1)]) ()
(.node (10,[1,0,1,2,1],[(0,1)]) ()
(.node (10,[1,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (10,[1,0,1,2,1],[(0,3)]) ()
.empty
.empty))
(.node (10,[1,0,1,2,1],[(0,3),(0,3)]) ()
(.node (10,[1,0,1,2,1],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part859 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part860 part861
def part863 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,1,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (10,[1,0,1,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,1,4],[(0,3)]) ()
(.node (10,[1,0,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part864 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,4],[(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,1,4],[(0,3),(0,3)]) ()
(.node (10,[1,0,1,4],[(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (10,[1,0,1,4],[(0,3),(0,3),(0,3)]) ()
(.node (10,[1,0,1,4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part862 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,4],[(0,3),(0,1)]) () part863 part864
def part858 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,2,1],[(0,3),(0,3),(0,1)]) () part859 part862
def part850 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,2],[(0,3),(0,1)]) () part851 part858
def part834 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,0,0],[(0,3),(0,3),(0,1)]) () part835 part850
def part869 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,5,2],[(0,3),(0,1)]) ()
(.node (10,[1,0,1,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,1,5,2],[(0,3)]) ()
.empty
.empty))
(.node (10,[1,0,1,5,2],[(0,3),(0,3)]) ()
(.node (10,[1,0,1,5,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part870 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,1,5,2],[(0,3),(0,3),(0,3)]) ()
(.node (10,[1,0,1,5,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,2],[]) ()
(.node (10,[1,0,1,5,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part868 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,5,2],[(0,3),(0,3),(0,1)]) () part869 part870
def part872 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,2],[(1,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,2],[(1,3),(0,3),(0,3)]) ()
(.node (10,[1,0,2],[(1,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,2],[(1,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part873 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,4],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,4],[(2,3),(0,3),(0,3)]) ()
(.node (10,[1,0,4],[(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,4],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,4],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,4],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part871 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,4],[(2,3),(0,3),(0,1)]) () part872 part873
def part867 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,2],[(1,3),(0,3),(0,1)]) () part868 part871
def part876 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,0,4,1,2],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,0,4,1,2],[(2,3),(0,3),(0,3)]) ()
(.node (10,[1,0,4,1,2],[(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,0,4,1,2],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,0,4,1,2],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,0,4,1,2],[(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part877 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,0,0,1],[(0,3),(0,3),(0,2)]) ()
(.node (10,[1,1,0,0,1],[(0,3),(0,3)]) ()
(.node (10,[1,1,0,0,1],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,1,0,0,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,1,0,0,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part875 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,0,0,1],[(0,3),(0,1)]) () part876 part877
def part879 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,0,2],[(0,3),(0,3)]) ()
(.node (10,[1,1,0,2],[(0,3),(0,1)]) ()
(.node (10,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (10,[1,1,0,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[1,1,0,2],[(0,3),(0,3),(0,2)]) ()
(.node (10,[1,1,0,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part880 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,0,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (10,[1,1,0,3,2],[(0,3),(0,2)]) ()
(.node (10,[1,1,0,3,2],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part878 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,0,2],[(0,3),(0,3),(0,3)]) () part879 part880
def part874 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) () part875 part878
def part866 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,4,1,2],[(2,3),(0,3),(0,1)]) () part867 part874
def part884 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,1,0,3,2],[(0,3),(0,3),(0,2)]) ()
(.node (10,[1,1,0,3,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[1,1,0,3,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (10,[1,1,0,3,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,1,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part885 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (10,[1,1,2],[(0,3),(0,2)]) ()
(.node (10,[1,1,2],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[1,1,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (10,[1,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (10,[1,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part883 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,2],[(0,2)]) () part884 part885
def part887 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,2,1,2],[(0,3),(0,1)]) ()
(.node (10,[1,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,1,2,1,2],[(0,2)]) ()
.empty
.empty))
(.node (10,[1,1,2,1,2],[(0,3),(0,3)]) ()
(.node (10,[1,1,2,1,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part888 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,1,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (10,[1,1,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (10,[1,1,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part886 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,2,1,2],[(0,3),(0,3),(0,1)]) () part887 part888
def part882 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part883 part886
def part891 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,4],[(0,3),(0,3),(0,2)]) ()
(.node (10,[1,1,4],[(0,3),(0,3)]) ()
(.node (10,[1,1,4],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,1,4],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,1,4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part892 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,5,2],[(0,3),(0,3)]) ()
(.node (10,[1,1,5,2],[(0,3),(0,1)]) ()
(.node (10,[1,1,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (10,[1,1,5,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[1,1,5,2],[(0,3),(0,3),(0,2)]) ()
(.node (10,[1,1,5,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part890 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,4],[(0,3),(0,3),(0,3),(0,2)]) () part891 part892
def part894 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,5,2,1],[(0,3),(0,1)]) ()
(.node (10,[1,1,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[1,1,5,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (10,[1,1,5,2,1],[(0,3),(0,3)]) ()
(.node (10,[1,1,5,2,1],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part895 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,1,5,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,1,5,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (10,[1,1,5,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (10,[1,1,5,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[1,1,5,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part893 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,5,2,1],[(0,3),(0,3),(0,1)]) () part894 part895
def part889 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,5,2],[(0,3),(0,3),(0,3)]) () part890 part893
def part881 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,4],[(0,3),(0,1)]) () part882 part889
def part865 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,1,0,3,2],[(0,3),(0,3)]) () part866 part881
def part833 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) () part834 part865
def part769 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,0,0,0,1],[(0,3),(0,3),(0,3)]) () part770 part833
def part902 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,2],[(0,1),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,2],[(0,1),(1,3),(0,3),(0,2)]) ()
(.node (10,[1,2],[(0,1),(1,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[1,2],[(0,1),(1,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (10,[1,2],[(0,1),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (10,[1,2],[(0,1),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part903 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,4],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,4],[(0,1),(2,3),(0,3),(0,3)]) ()
(.node (10,[1,4],[(0,1),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[1,4],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[1,4,1,2],[(0,1),(2,3),(0,3),(0,1)]) ()
(.node (10,[1,4],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part901 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,4],[(0,1),(2,3),(0,3),(0,1)]) () part902 part903
def part905 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (10,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (10,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,2)]) ()
(.node (10,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part906 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,0,0,1,2],[(0,3),(0,2)]) ()
(.node (10,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (10,[2,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (10,[2,0,0,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part904 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3)]) () part905 part906
def part900 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,4,1,2],[(0,1),(2,3),(0,3),(0,2)]) () part901 part904
def part909 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,0,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[2,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[2,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (10,[2,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[2,0,2],[(0,3),(0,3)]) ()
(.node (10,[2,0,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part910 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,0,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[2,0,2],[(0,3),(0,3),(0,3)]) ()
(.node (10,[2,0,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[2,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[2,0,3,2],[(0,3),(0,2)]) ()
(.node (10,[2,0,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part908 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,0,2],[(0,3),(0,3),(0,1)]) () part909 part910
def part912 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[2,0,3,2],[(0,3),(0,3),(0,2)]) ()
(.node (10,[2,0,3,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[2,0,3,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (10,[2,0,3,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[2,0,3,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part913 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,0,3,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (10,[2,0,3,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (10,[2,0,3,2,1],[(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (10,[2,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[2,0,3,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part911 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,0,3,2,1],[(0,3),(0,2)]) () part912 part913
def part907 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,0,3,2],[(0,3),(0,3)]) () part908 part911
def part899 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,0,0,1,2],[(0,3),(0,3),(0,2)]) () part900 part907
def part917 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,2],[(0,3),(0,3)]) ()
(.node (10,[2,2],[(0,3)]) ()
(.node (10,[2,0,3,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (10,[2,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[2,2],[(0,3),(0,3),(0,2)]) ()
(.node (10,[2,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part918 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,2,1,2],[(0,3)]) ()
(.node (10,[2,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[2,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[2,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty))
(.node (10,[2,2,1,2],[(0,3),(0,3)]) ()
(.node (10,[2,2,1,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part916 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,2],[(0,3),(0,3),(0,3)]) () part917 part918
def part920 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[2,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (10,[2,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[2,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[2,2,1,2,1],[(0,3)]) ()
(.node (10,[2,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
.empty))
def part921 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (10,[2,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
(.node (10,[2,2,1,2,1],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (10,[2,2,1,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[2,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[2,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part919 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,2,1,2,1],[(0,3),(0,2)]) () part920 part921
def part915 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,2,1,2],[(0,3),(0,3),(0,1)]) () part916 part919
def part924 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,4],[(0,3),(0,3),(0,2)]) ()
(.node (10,[2,4],[(0,3),(0,3)]) ()
(.node (10,[2,4],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[2,4],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[2,4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[2,4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part925 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,5,2],[(0,3),(0,3),(0,1)]) ()
(.node (10,[2,5,2],[(0,3),(0,2)]) ()
(.node (10,[2,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
.empty
.empty)
(.node (10,[2,5,2],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (10,[2,5,2],[(0,3),(0,3),(0,3)]) ()
(.node (10,[2,5,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part923 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,4],[(0,3),(0,3),(0,3),(0,2)]) () part924 part925
def part927 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,5,2,1,2],[(0,3),(0,3)]) ()
(.node (10,[2,5,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[2,5,2],[(0,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[2,5,2,1,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[2,5,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (10,[2,5,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part928 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[2,5,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) ()
(.node (10,[2,5,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[2,5,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (10,[3],[(0,2),(1,3),(0,3),(0,1)]) ()
(.node (10,[3],[(0,2)]) ()
.empty
.empty)
.empty))
def part926 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,5,2,1,2],[(0,3),(0,3),(0,3)]) () part927 part928
def part922 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,5,2],[(0,3),(0,3),(0,3),(0,1)]) () part923 part926
def part914 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,2,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part915 part922
def part898 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[2,0,3,2,1],[(0,3),(0,3),(0,3),(0,2)]) () part899 part914
def part933 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[3],[(0,2),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (10,[3],[(0,2),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[3],[(0,2),(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (10,[3],[(0,2),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (10,[5],[(0,2),(2,3),(0,3),(0,2)]) ()
(.node (10,[5],[(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part934 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[5,1,2],[(0,2),(2,3),(0,3),(0,1)]) ()
(.node (10,[5],[(0,2),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (10,[5],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (10,[5],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (10,[5,1,2],[(0,2),(2,3),(0,3),(0,3)]) ()
(.node (10,[5,1,2],[(0,2),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part932 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[5],[(0,2),(2,3),(0,3),(0,3)]) () part933 part934
def part936 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (10,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,2)]) ()
(.node (10,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (10,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (10,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (10,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (10,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part937 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,0,0],[(0,2)]) ()
(.node (11,[0,0,0,0,0],[]) ()
(.node (10,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[0,0,0,0,0],[(0,1)]) ()
.empty
.empty))
(.node (11,[0,0,0,0,0],[(0,3),(0,1)]) ()
(.node (11,[0,0,0,0,0],[(0,3)]) ()
.empty
.empty)
.empty))
def part935 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part936 part937
def part931 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) () part932 part935
def part940 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,0,0],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,0,0,0],[(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,0,0,0],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[0,0,0,0,0],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part941 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,0,1],[(0,3),(0,1)]) ()
(.node (11,[0,0,0,0,1],[(0,2)]) ()
(.node (11,[0,0,0,0,1],[(0,1)]) ()
.empty
.empty)
(.node (11,[0,0,0,0,1],[(0,3)]) ()
.empty
.empty))
(.node (11,[0,0,0,0,1],[(0,3),(0,3)]) ()
(.node (11,[0,0,0,0,1],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part939 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,0,1],[]) () part940 part941
def part943 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,0,0,0,1],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,0,0,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (11,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,0,0,1,0],[(0,3)]) ()
(.node (11,[0,0,0,1,0],[(0,1)]) ()
.empty
.empty)
.empty))
def part944 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,1,0],[(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,0,1,0],[(0,3),(0,3)]) ()
(.node (11,[0,0,0,1,0],[(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (11,[0,0,0,1,0],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,0,1,0],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part942 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,1,0],[(0,3),(0,1)]) () part943 part944
def part938 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,0,1],[(0,3),(0,3),(0,1)]) () part939 part942
def part930 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,0,0],[(0,3),(0,2)]) () part931 part938
def part948 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,1,0],[(2,3),(0,3),(0,3)]) ()
(.node (11,[0,0,0,1,0],[(2,3),(0,3),(0,1)]) ()
(.node (11,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
(.node (11,[0,0,0,1,0],[(2,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[0,0,0,1,0],[(2,3),(0,3),(0,3),(0,2)]) ()
(.node (11,[0,0,0,1,0],[(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part949 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,1,2],[(0,3),(0,1)]) ()
(.node (11,[0,0,0,1,2],[(0,2)]) ()
(.node (11,[0,0,0,1,0],[(2,3),(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[0,0,0,1,2],[(0,3)]) ()
.empty
.empty))
(.node (11,[0,0,0,1,2],[(0,3),(0,3)]) ()
(.node (11,[0,0,0,1,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part947 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,1,0],[(2,3),(0,3),(0,3),(0,3)]) () part948 part949
def part951 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (11,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,0,0,1,4],[(0,3)]) ()
(.node (11,[0,0,0,1,4],[(0,2)]) ()
.empty
.empty)
.empty))
def part952 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,1,4],[(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,0,1,4],[(0,3),(0,3)]) ()
(.node (11,[0,0,0,1,4],[(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (11,[0,0,0,1,4],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,0,1,4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part950 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,1,4],[(0,3),(0,1)]) () part951 part952
def part946 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,1,2],[(0,3),(0,3),(0,1)]) () part947 part950
def part955 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,1,5],[(0,3),(0,1)]) ()
(.node (11,[0,0,0,1,5],[(0,2)]) ()
(.node (11,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
(.node (11,[0,0,0,1,5],[(0,3)]) ()
.empty
.empty))
(.node (11,[0,0,0,1,5],[(0,3),(0,3)]) ()
(.node (11,[0,0,0,1,5],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part956 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,0,0,1,5],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,0,1,5],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (11,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,0,1,0,0],[(0,3),(0,2)]) ()
(.node (11,[0,0,1,0,0],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part954 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,1,5],[(0,3),(0,3),(0,1)]) () part955 part956
def part958 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,1,0,0],[(0,3),(0,3),(0,2)]) ()
(.node (11,[0,0,1,0,0],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[0,0,1,0,0],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (11,[0,0,1,0,2],[(0,1),(2,3),(0,3),(0,1)]) ()
(.node (11,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
.empty))
def part959 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,0,2],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (11,[0,0,1,0,2],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,1,0,2],[(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (11,[0,0,1,0,2],[(0,2)]) ()
(.node (11,[0,0,1,0,2],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part957 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,0,2],[(0,1),(2,3),(0,3),(0,2)]) () part958 part959
def part953 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,0,0],[(0,3),(0,3)]) () part954 part957
def part945 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) () part946 part953
def part929 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) () part930 part945
def part897 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[3],[(0,2),(1,3),(0,3),(0,2)]) () part898 part929
def part965 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,0,2],[(0,3),(0,3),(0,2)]) ()
(.node (11,[0,0,1,0,2],[(0,3),(0,3)]) ()
(.node (11,[0,0,1,0,2],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (11,[0,0,1,0,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,1,0,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part966 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,0,3],[(0,1),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,1,0,3],[(0,1),(2,3),(0,3),(0,2)]) ()
(.node (11,[0,0,1,0,3],[(0,1),(2,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[0,0,1,0,3],[(0,1),(2,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (11,[0,0,1,0,3],[(0,1),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,1,0,3],[(0,1),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part964 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) () part965 part966
def part968 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,0,3],[(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,1,0,3],[(0,3),(0,2)]) ()
(.node (11,[0,0,1,0,3],[(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[0,0,1,0,3],[(0,3),(0,3)]) ()
.empty
.empty))
(.node (11,[0,0,1,0,3],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,1,0,3],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part969 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,2],[(1,3),(0,3),(0,2)]) ()
(.node (11,[0,0,1,2],[]) ()
(.node (11,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
(.node (11,[0,0,1,2],[(1,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,0,1,2],[(1,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,1,2],[(1,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part967 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,1)]) () part968 part969
def part963 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,0,3],[(0,2)]) () part964 part967
def part972 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,2,1],[(0,3),(0,1)]) ()
(.node (11,[0,0,1,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,1,2],[(1,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[0,0,1,2,1],[(0,3)]) ()
.empty
.empty))
(.node (11,[0,0,1,2,1],[(0,3),(0,3)]) ()
(.node (11,[0,0,1,2,1],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part973 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,0,1,2,1],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,1,2,1],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (11,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,0,1,4],[(0,3),(0,1)]) ()
(.node (11,[0,0,1,4],[(0,3)]) ()
.empty
.empty)
.empty))
def part971 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,2,1],[(0,3),(0,3),(0,1)]) () part972 part973
def part975 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,4],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,0,1,4],[(0,3),(0,3),(0,1)]) ()
(.node (11,[0,0,1,4],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[0,0,1,4],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[0,0,1,4],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part976 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,0,1,5,2],[(0,3),(0,3)]) ()
(.node (11,[0,0,1,5,2],[(0,3),(0,2)]) ()
(.node (11,[0,0,1,5,2],[(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (11,[0,0,1,5,2],[(0,3),(0,3),(0,2)]) ()
(.node (11,[0,0,1,5,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part974 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,5,2],[(0,3)]) () part975 part976
def part970 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,4],[(0,3),(0,2)]) () part971 part974
def part962 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,2],[(1,3),(0,3),(0,3),(0,2)]) () part963 part970
def part980 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,0,0,1],[(0,3),(0,3)]) ()
(.node (11,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[0,1,0,0,1],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[0,1,0,0,1],[(0,3),(0,3),(0,2)]) ()
(.node (11,[0,1,0,0,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part981 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,0,2],[(0,2),(2,3),(0,3),(0,2)]) ()
(.node (11,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[0,1,0,2],[(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,1,0,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,1,0,2],[(0,2),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part979 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,0,0,1],[(0,3),(0,3),(0,3)]) () part980 part981
def part983 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,0,2],[(0,3),(0,3)]) ()
(.node (11,[0,1,0,2],[(0,3)]) ()
(.node (11,[0,1,0,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[0,1,0,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[0,1,0,2],[(0,3),(0,3),(0,2)]) ()
(.node (11,[0,1,0,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part984 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,0,3,2],[(0,2),(2,3),(0,3),(0,2)]) ()
(.node (11,[0,1,0,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[0,1,0,3,2],[(0,2),(2,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,1,0,3,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,1,0,3,2],[(0,2),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part982 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,0,2],[(0,3),(0,3),(0,3)]) () part983 part984
def part978 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,0,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part979 part982
def part987 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,0,3,2],[(0,3),(0,3)]) ()
(.node (11,[0,1,0,3,2],[(0,3)]) ()
(.node (11,[0,1,0,3,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[0,1,0,3,2],[(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[0,1,0,3,2],[(0,3),(0,3),(0,2)]) ()
(.node (11,[0,1,0,3,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part988 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,2],[(0,1),(1,3),(0,3),(0,1)]) ()
(.node (11,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,1,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[0,1,2],[(0,1)]) ()
.empty
.empty))
(.node (11,[0,1,2],[(0,1),(1,3),(0,3),(0,3)]) ()
(.node (11,[0,1,2],[(0,1),(1,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part986 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,0,3,2],[(0,3),(0,3),(0,3)]) () part987 part988
def part990 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,2,1,2],[(0,3),(0,2)]) ()
(.node (11,[0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (11,[0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (11,[0,1,2,1,2],[(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,1,2,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (11,[0,1,2,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part991 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,1,2,1,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (11,[0,1,4],[(0,3),(0,2)]) ()
(.node (11,[0,1,4],[(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part989 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,2,1,2],[(0,3),(0,3),(0,2)]) () part990 part991
def part985 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,1)]) () part986 part989
def part977 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,0,3,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part978 part985
def part961 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,5,2],[(0,3),(0,3),(0,3)]) () part962 part977
def part996 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,1,4],[(0,3),(0,3),(0,2)]) ()
(.node (11,[0,1,4],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[0,1,4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (11,[0,1,5,2],[(0,3),(0,1)]) ()
(.node (11,[0,1,4],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
.empty))
def part997 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,5,2],[(0,3),(0,3),(0,3)]) ()
(.node (11,[0,1,5,2],[(0,3),(0,3),(0,1)]) ()
(.node (11,[0,1,5,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[0,1,5,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[0,1,5,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[0,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part995 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,5,2],[(0,3),(0,2)]) () part996 part997
def part999 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[0,1,5,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (11,[0,1,5,2,1],[(0,3),(0,3)]) ()
(.node (11,[0,1,5,2,1],[(0,3),(0,2)]) ()
.empty
.empty)
(.node (11,[0,1,5,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[0,1,5,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part1000 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,0,0,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (11,[1,0,0,1,2],[(0,3),(0,3),(0,1)]) ()
(.node (11,[1,0,0,1,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[1,0,0,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part998 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1),(0,1)]) () part999 part1000
def part994 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,5,2,1],[(0,3),(0,1)]) () part995 part998
def part1003 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,0,2],[(0,3),(0,3),(0,3)]) ()
(.node (11,[1,0,2],[(0,3),(0,3),(0,1)]) ()
(.node (11,[1,0,2],[(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[1,0,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[1,0,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[1,0,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part1004 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,0,2],[(0,3),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (11,[1,0,2],[(0,3),(2,3),(0,3),(0,3)]) ()
(.node (11,[1,0,2],[(0,3),(2,3),(0,3),(0,2)]) ()
.empty
.empty)
(.node (11,[1,0,2],[(0,3),(2,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty))
(.node (11,[1,0,3,2],[(0,3),(0,1)]) ()
(.node (11,[1,0,2],[(0,3),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part1002 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,0,2],[(0,3),(2,3),(0,3),(0,1)]) () part1003 part1004
def part1006 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,0,3,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[1,0,3,2],[(0,3),(0,3),(0,2)]) ()
(.node (11,[1,0,3,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[1,0,3,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (11,[1,0,3,2],[(0,3),(2,3),(0,3),(0,1)]) ()
(.node (11,[1,0,3,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
.empty))
def part1007 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,0,3,2],[(0,3),(2,3),(0,3),(0,3),(0,2)]) ()
(.node (11,[1,0,3,2],[(0,3),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[1,0,3,2],[(0,3),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (11,[1,0,3,2,1],[(0,3),(0,1)]) ()
(.node (11,[1,0,3,2],[(0,3),(2,3),(0,3),(0,3),(0,3)]) ()
.empty
.empty)
.empty))
def part1005 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,0,3,2],[(0,3),(2,3),(0,3),(0,2)]) () part1006 part1007
def part1001 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,0,3,2],[(0,3),(0,3)]) () part1002 part1005
def part993 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,0,2],[(0,3),(0,1)]) () part994 part1001
def part1011 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[1,0,3,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (11,[1,0,3,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[1,0,3,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (11,[1,0,3,2,1],[(0,3),(2,3),(0,3),(0,1)]) ()
(.node (11,[1,0,3,2,1],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
.empty))
def part1012 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,0,3,2,1],[(0,3),(2,3),(0,3),(0,3),(0,3)]) ()
(.node (11,[1,0,3,2,1],[(0,3),(2,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[1,0,3,2,1],[(0,3),(2,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[1,0,3,2,1],[(0,3),(2,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[1,2],[(0,2),(1,3),(0,3),(0,1)]) ()
(.node (11,[1,2],[(0,2)]) ()
.empty
.empty)
.empty))
def part1010 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,0,3,2,1],[(0,3),(2,3),(0,3),(0,2)]) () part1011 part1012
def part1014 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,2],[(0,2),(1,3),(0,3),(0,3),(0,3)]) ()
(.node (11,[1,2],[(0,2),(1,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[1,2],[(0,2),(1,3),(0,3),(0,3)]) ()
.empty
.empty)
(.node (11,[1,2],[(0,2),(1,3),(0,3),(0,3),(0,2)]) ()
.empty
.empty))
(.node (11,[1,2,1,2],[(0,3),(0,3)]) ()
(.node (11,[1,2,1,2],[(0,3),(0,2)]) ()
.empty
.empty)
.empty))
def part1015 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[1,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (11,[1,2,1,2],[(0,3),(0,3),(0,2)]) ()
.empty
.empty)
.empty)
(.node (11,[1,2,1,2,1],[(0,3),(0,2)]) ()
(.node (11,[1,2,1,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
.empty))
def part1013 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,2,1,2],[(0,3),(0,3),(0,1)]) () part1014 part1015
def part1009 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,2],[(0,2),(1,3),(0,3),(0,2)]) () part1010 part1013
def part1018 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[1,2,1,2,1],[(0,3),(0,3),(0,2)]) ()
(.node (11,[1,2,1,2,1],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[1,2,1,2,1],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (11,[1,4],[(0,3),(0,2)]) ()
(.node (11,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
.empty))
def part1019 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,4],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[1,4],[(0,3),(0,3),(0,2)]) ()
(.node (11,[1,4],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[1,4],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (11,[1,5,2],[(0,3),(0,2)]) ()
(.node (11,[1,4],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
.empty))
def part1017 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,4],[(0,3),(0,3)]) () part1018 part1019
def part1021 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,5,2],[(0,3),(0,3),(0,3),(0,1)]) ()
(.node (11,[1,5,2],[(0,3),(0,3),(0,2)]) ()
(.node (11,[1,5,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
(.node (11,[1,5,2],[(0,3),(0,3),(0,3)]) ()
.empty
.empty))
(.node (11,[1,5,2,1,2],[(0,3),(0,2)]) ()
(.node (11,[1,5,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
.empty
.empty)
.empty))
def part1022 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (11,[1,5,2,1,2],[(0,3),(0,3),(0,3)]) ()
(.node (11,[1,5,2,1,2],[(0,3),(0,3),(0,2)]) ()
(.node (11,[1,5,2,1,2],[(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty)
(.node (11,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) ()
(.node (11,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) ()
.empty
.empty)
.empty))
def part1020 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,5,2,1,2],[(0,3),(0,3)]) () part1021 part1022
def part1016 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,5,2],[(0,3),(0,3)]) () part1017 part1020
def part1008 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,2,1,2,1],[(0,3),(0,3)]) () part1009 part1016
def part992 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[1,0,3,2,1],[(0,3),(0,3)]) () part993 part1008
def part960 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,1,4],[(0,3),(0,3)]) () part961 part992
def part896 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (11,[0,0,1,0,2],[(0,3),(0,1)]) () part897 part960
def part768 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (10,[1,2],[(0,1)]) () part769 part896
def part512 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (7,[0,4,1,2,1],[(1,1),(2,3),(0,3),(0,1)]) () part513 part768
def part0 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (4,[4],[(5,3),(0,3),(0,3),(0,2)]) () part1 part512

def cert : Certificate := {
  depth := 5
  ctxL := 2
  ctxR := 4
  states := part0
  leftEdges := (.node [1,1,0,3,2] [[1,0,3,2],[1,0,3,2,1]]
(.node [0,2,1,2,1] [[2,1,2,1,2]]
(.node [0,0,2] [[0,2]]
(.node [0,0,1,0,0] [[0,1,0,0,1]]
(.node [0,0,0,1,0] [[0,0,1,0,2],[0,0,1,0,0],[0,0,1,0,3]]
(.node [0,0,0,0,0] [[0,0,0,0,1],[0,0,0,0,0]]
(.node [] [[]]
.empty
.empty)
(.node [0,0,0,0,1] [[0,0,0,1,0],[0,0,0,1,4],[0,0,0,1,2],[0,0,0,1,5]]
.empty
.empty))
(.node [0,0,0,1,4] [[0,0,1,4]]
(.node [0,0,0,1,2] [[0,0,1,2],[0,0,1,2,1]]
.empty
.empty)
(.node [0,0,0,1,5] [[0,0,1,5,2]]
.empty
.empty)))
(.node [0,0,1,2,1] [[0,1,2,1,2]]
(.node [0,0,1,0,3] [[0,1,0,3,2]]
(.node [0,0,1,0,2] [[0,1,0,2]]
.empty
.empty)
(.node [0,0,1,2] [[0,1,2]]
.empty
.empty))
(.node [0,0,1,5,2] [[0,1,5,2],[0,1,5,2,1]]
(.node [0,0,1,4] [[0,1,4]]
.empty
.empty)
.empty)))
(.node [0,1,2] [[1,2]]
(.node [0,0,4,1,2] [[0,4,1,2],[0,4,1,2,1]]
(.node [0,0,3,2,1] [[0,3,2,1,2]]
(.node [0,0,3,2] [[0,3,2]]
.empty
.empty)
(.node [0,0,4] [[0,4]]
.empty
.empty))
(.node [0,1,0,2] [[1,0,2]]
(.node [0,1,0,0,1] [[1,0,0,1,2]]
.empty
.empty)
(.node [0,1,0,3,2] [[1,0,3,2],[1,0,3,2,1]]
.empty
.empty)))
(.node [0,1,5,2,1] [[1,5,2,1,2]]
(.node [0,1,4] [[1,4]]
(.node [0,1,2,1,2] [[1,2,1,2],[1,2,1,2,1]]
.empty
.empty)
(.node [0,1,5,2] [[1,5,2]]
.empty
.empty))
(.node [0,2,1,2] [[2,1,2]]
(.node [0,2] [[2]]
.empty
.empty)
.empty))))
(.node [1,0,1,0,0] [[0,1,0,0,1]]
(.node [1] [[]]
(.node [0,4,1,2] [[4,1,2]]
(.node [0,3,2,1,2] [[3,2,1,2],[3,2,1,2,1]]
(.node [0,3,2] [[3,2]]
.empty
.empty)
(.node [0,4] [[4]]
.empty
.empty))
(.node [0,5,2] [[5,2]]
(.node [0,4,1,2,1] [[4,1,2,1,2]]
.empty
.empty)
(.node [0,5,2,1,2] [[5,2,1,2],[5,2,1,2,1]]
.empty
.empty)))
(.node [1,0,0,1,2] [[0,0,1,2],[0,0,1,2,1]]
(.node [1,0,0,0,1] [[0,0,0,1,0],[0,0,0,1,4],[0,0,0,1,2],[0,0,0,1,5]]
(.node [1,0,0,0,0] [[0,0,0,0,1],[0,0,0,0,0]]
.empty
.empty)
(.node [1,0,0,1,0] [[0,0,1,0,2],[0,0,1,0,0],[0,0,1,0,3]]
.empty
.empty))
(.node [1,0,0,1,5] [[0,0,1,5,2]]
(.node [1,0,0,1,4] [[0,0,1,4]]
.empty
.empty)
.empty)))
(.node [1,0,2] [[0,2]]
(.node [1,0,1,2,1] [[0,1,2,1,2]]
(.node [1,0,1,0,3] [[0,1,0,3,2]]
(.node [1,0,1,0,2] [[0,1,0,2]]
.empty
.empty)
(.node [1,0,1,2] [[0,1,2]]
.empty
.empty))
(.node [1,0,1,5,2] [[0,1,5,2],[0,1,5,2,1]]
(.node [1,0,1,4] [[0,1,4]]
.empty
.empty)
.empty))
(.node [1,0,4,1,2] [[0,4,1,2],[0,4,1,2,1]]
(.node [1,0,3,2,1] [[0,3,2,1,2]]
(.node [1,0,3,2] [[0,3,2]]
.empty
.empty)
(.node [1,0,4] [[0,4]]
.empty
.empty))
(.node [1,1,0,2] [[1,0,2]]
(.node [1,1,0,0,1] [[1,0,0,1,2]]
.empty
.empty)
.empty)))))
(.node [2,3,2,1,2] [[3,2,1,2],[3,2,1,2,1]]
(.node [1,5,2,1,2] [[5,2,1,2],[5,2,1,2,1]]
(.node [1,2,1,2,1] [[2,1,2,1,2]]
(.node [1,1,5,2] [[1,5,2]]
(.node [1,1,2,1,2] [[1,2,1,2],[1,2,1,2,1]]
(.node [1,1,2] [[1,2]]
.empty
.empty)
(.node [1,1,4] [[1,4]]
.empty
.empty))
(.node [1,2] [[2]]
(.node [1,1,5,2,1] [[1,5,2,1,2]]
.empty
.empty)
(.node [1,2,1,2] [[2,1,2]]
.empty
.empty)))
(.node [1,4,1,2] [[4,1,2]]
(.node [1,3,2,1,2] [[3,2,1,2],[3,2,1,2,1]]
(.node [1,3,2] [[3,2]]
.empty
.empty)
(.node [1,4] [[4]]
.empty
.empty))
(.node [1,5,2] [[5,2]]
(.node [1,4,1,2,1] [[4,1,2,1,2]]
.empty
.empty)
.empty)))
(.node [2,0,3,2,1] [[0,3,2,1,2]]
(.node [2,0,1,2,1] [[0,1,2,1,2]]
(.node [2,0,0,1,2] [[0,0,1,2],[0,0,1,2,1]]
(.node [2] [[]]
.empty
.empty)
(.node [2,0,1,2] [[0,1,2]]
.empty
.empty))
(.node [2,0,3,2] [[0,3,2]]
(.node [2,0,2] [[0,2]]
.empty
.empty)
.empty))
(.node [2,2,1,2] [[2,1,2]]
(.node [2,1,2,1,2] [[1,2,1,2],[1,2,1,2,1]]
(.node [2,1,2] [[1,2]]
.empty
.empty)
(.node [2,2] [[2]]
.empty
.empty))
(.node [2,3,2] [[3,2]]
(.node [2,2,1,2,1] [[2,1,2,1,2]]
.empty
.empty)
.empty))))
(.node [4,2,1,2,1] [[2,1,2,1,2]]
(.node [3,2,1,2] [[2,1,2]]
(.node [3] [[]]
(.node [2,5,2] [[5,2]]
(.node [2,4] [[4]]
.empty
.empty)
(.node [2,5,2,1,2] [[5,2,1,2],[5,2,1,2,1]]
.empty
.empty))
(.node [3,1,2,1,2] [[1,2,1,2],[1,2,1,2,1]]
(.node [3,1,2] [[1,2]]
.empty
.empty)
(.node [3,2] [[2]]
.empty
.empty)))
(.node [4,1,2,1,2] [[1,2,1,2],[1,2,1,2,1]]
(.node [4] [[]]
(.node [3,2,1,2,1] [[2,1,2,1,2]]
.empty
.empty)
(.node [4,1,2] [[1,2]]
.empty
.empty))
(.node [4,2,1,2] [[2,1,2]]
(.node [4,2] [[2]]
.empty
.empty)
.empty)))
(.node [6] [[]]
(.node [5,2] [[2]]
(.node [5,1,2] [[1,2]]
(.node [5] [[]]
.empty
.empty)
(.node [5,1,2,1,2] [[1,2,1,2],[1,2,1,2,1]]
.empty
.empty))
(.node [5,2,1,2,1] [[2,1,2,1,2]]
(.node [5,2,1,2] [[2,1,2]]
.empty
.empty)
.empty))
(.node [7,2] [[2]]
(.node [6,2,1,2] [[2,1,2]]
(.node [6,2] [[2]]
.empty
.empty)
(.node [6,2,1,2,1] [[2,1,2,1,2]]
.empty
.empty))
(.node [7,2,1,2,1] [[2,1,2,1,2]]
(.node [7,2,1,2] [[2,1,2]]
.empty
.empty)
.empty))))))
  rightEdges := (.node [(1,1),(2,3),(0,3),(0,2)] [[(2,3),(0,3),(0,2)]]
(.node [(0,3),(0,1),(1,3),(0,3),(0,1)] [[(0,1),(1,3),(0,3),(0,1)]]
(.node [(0,1),(3,3),(0,3),(0,3),(0,3)] [[(3,3),(0,3),(0,3),(0,3)],[(3,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(0,1),(1,3),(0,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3),(0,3)],[(1,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(0,1),(0,1),(0,1),(0,1),(0,1)] [[(0,1),(0,1),(0,1),(0,1)],[(0,1),(0,1),(0,1),(0,1),(0,1)]]
(.node [(0,1),(0,1)] [[(0,1)]]
(.node [(0,1)] [[]]
(.node [] [[]]
.empty
.empty)
.empty)
(.node [(0,1),(0,1),(0,1),(0,1)] [[(0,1),(0,1),(0,1)]]
(.node [(0,1),(0,1),(0,1)] [[(0,1),(0,1)]]
.empty
.empty)
.empty))
(.node [(0,1),(1,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3)]]
(.node [(0,1),(1,3),(0,3),(0,2)] [[(1,3),(0,3),(0,2)]]
(.node [(0,1),(1,3),(0,3),(0,1)] [[(1,3),(0,3),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,1),(1,3),(0,3),(0,3),(0,2)] [[(1,3),(0,3),(0,3),(0,2)]]
(.node [(0,1),(1,3),(0,3),(0,3),(0,1)] [[(1,3),(0,3),(0,3),(0,1)]]
.empty
.empty)
.empty)))
(.node [(0,1),(2,3),(0,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3),(0,3)],[(2,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(0,1),(2,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3)]]
(.node [(0,1),(2,3),(0,3),(0,2)] [[(2,3),(0,3),(0,2)]]
(.node [(0,1),(2,3),(0,3),(0,1)] [[(2,3),(0,3),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,1),(2,3),(0,3),(0,3),(0,2)] [[(2,3),(0,3),(0,3),(0,2)]]
(.node [(0,1),(2,3),(0,3),(0,3),(0,1)] [[(2,3),(0,3),(0,3),(0,1)]]
.empty
.empty)
.empty))
(.node [(0,1),(3,3),(0,3),(0,3)] [[(3,3),(0,3),(0,3)]]
(.node [(0,1),(3,3),(0,3),(0,2)] [[(3,3),(0,3),(0,2)]]
(.node [(0,1),(3,3),(0,3),(0,1)] [[(3,3),(0,3),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,1),(3,3),(0,3),(0,3),(0,2)] [[(3,3),(0,3),(0,3),(0,2)]]
(.node [(0,1),(3,3),(0,3),(0,3),(0,1)] [[(3,3),(0,3),(0,3),(0,1)]]
.empty
.empty)
.empty))))
(.node [(0,2),(2,3),(0,3),(0,1)] [[(2,3),(0,3),(0,1)]]
(.node [(0,2),(1,3),(0,3),(0,1)] [[(1,3),(0,3),(0,1)]]
(.node [(0,2),(0,1),(0,1)] [[(0,1),(0,1)]]
(.node [(0,2),(0,1)] [[(0,1)]]
(.node [(0,2)] [[]]
.empty
.empty)
.empty)
(.node [(0,2),(0,1),(0,1),(0,1),(0,1)] [[(0,1),(0,1),(0,1),(0,1)],[(0,1),(0,1),(0,1),(0,1),(0,1)]]
(.node [(0,2),(0,1),(0,1),(0,1)] [[(0,1),(0,1),(0,1)]]
.empty
.empty)
.empty))
(.node [(0,2),(1,3),(0,3),(0,3),(0,1)] [[(1,3),(0,3),(0,3),(0,1)]]
(.node [(0,2),(1,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3)]]
(.node [(0,2),(1,3),(0,3),(0,2)] [[(1,3),(0,3),(0,2)]]
.empty
.empty)
.empty)
(.node [(0,2),(1,3),(0,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3),(0,3)],[(1,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(0,2),(1,3),(0,3),(0,3),(0,2)] [[(1,3),(0,3),(0,3),(0,2)]]
.empty
.empty)
.empty)))
(.node [(0,3)] [[]]
(.node [(0,2),(2,3),(0,3),(0,3),(0,1)] [[(2,3),(0,3),(0,3),(0,1)]]
(.node [(0,2),(2,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3)]]
(.node [(0,2),(2,3),(0,3),(0,2)] [[(2,3),(0,3),(0,2)]]
.empty
.empty)
.empty)
(.node [(0,2),(2,3),(0,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3),(0,3)],[(2,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(0,2),(2,3),(0,3),(0,3),(0,2)] [[(2,3),(0,3),(0,3),(0,2)]]
.empty
.empty)
.empty))
(.node [(0,3),(0,1),(0,1),(0,1)] [[(0,1),(0,1),(0,1)]]
(.node [(0,3),(0,1),(0,1)] [[(0,1),(0,1)]]
(.node [(0,3),(0,1)] [[(0,1)]]
.empty
.empty)
.empty)
(.node [(0,3),(0,1),(0,1),(0,1),(0,1)] [[(0,1),(0,1),(0,1),(0,1)],[(0,1),(0,1),(0,1),(0,1),(0,1)]]
.empty
.empty)))))
(.node [(0,3),(0,3),(0,3),(0,2),(0,1)] [[(0,3),(0,3),(0,2),(0,1)],[(0,3),(0,3),(0,2),(0,1),(0,1)]]
(.node [(0,3),(0,2),(2,3),(0,3),(0,3)] [[(0,2),(2,3),(0,3),(0,3)],[(0,2),(2,3),(0,3),(0,3),(0,1)],[(0,2),(2,3),(0,3),(0,3),(0,2)],[(0,2),(2,3),(0,3),(0,3),(0,3)]]
(.node [(0,3),(0,2)] [[(0,2)]]
(.node [(0,3),(0,1),(2,3),(0,3),(0,1)] [[(0,1),(2,3),(0,3),(0,1)]]
(.node [(0,3),(0,1),(1,3),(0,3),(0,3)] [[(0,1),(1,3),(0,3),(0,3)],[(0,1),(1,3),(0,3),(0,3),(0,1)],[(0,1),(1,3),(0,3),(0,3),(0,2)],[(0,1),(1,3),(0,3),(0,3),(0,3)]]
(.node [(0,3),(0,1),(1,3),(0,3),(0,2)] [[(0,1),(1,3),(0,3),(0,2)]]
.empty
.empty)
.empty)
(.node [(0,3),(0,1),(2,3),(0,3),(0,3)] [[(0,1),(2,3),(0,3),(0,3)],[(0,1),(2,3),(0,3),(0,3),(0,1)],[(0,1),(2,3),(0,3),(0,3),(0,2)],[(0,1),(2,3),(0,3),(0,3),(0,3)]]
(.node [(0,3),(0,1),(2,3),(0,3),(0,2)] [[(0,1),(2,3),(0,3),(0,2)]]
.empty
.empty)
.empty))
(.node [(0,3),(0,2),(0,1),(0,1),(0,1)] [[(0,2),(0,1),(0,1),(0,1)],[(0,2),(0,1),(0,1),(0,1),(0,1)]]
(.node [(0,3),(0,2),(0,1),(0,1)] [[(0,2),(0,1),(0,1)]]
(.node [(0,3),(0,2),(0,1)] [[(0,2),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,3),(0,2),(2,3),(0,3),(0,2)] [[(0,2),(2,3),(0,3),(0,2)]]
(.node [(0,3),(0,2),(2,3),(0,3),(0,1)] [[(0,2),(2,3),(0,3),(0,1)]]
.empty
.empty)
.empty)))
(.node [(0,3),(0,3),(0,2),(0,1)] [[(0,3),(0,2),(0,1)]]
(.node [(0,3),(0,3),(0,1),(0,1)] [[(0,3),(0,1),(0,1)]]
(.node [(0,3),(0,3),(0,1)] [[(0,3),(0,1)]]
(.node [(0,3),(0,3)] [[(0,3)]]
.empty
.empty)
.empty)
(.node [(0,3),(0,3),(0,2)] [[(0,3),(0,2)]]
(.node [(0,3),(0,3),(0,1),(0,1),(0,1)] [[(0,3),(0,1),(0,1),(0,1)],[(0,3),(0,1),(0,1),(0,1),(0,1)]]
.empty
.empty)
.empty))
(.node [(0,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,1)]]
(.node [(0,3),(0,3),(0,3)] [[(0,3),(0,3)]]
(.node [(0,3),(0,3),(0,2),(0,1),(0,1)] [[(0,3),(0,2),(0,1),(0,1)],[(0,3),(0,2),(0,1),(0,1),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,3),(0,3),(0,3),(0,2)] [[(0,3),(0,3),(0,2)]]
(.node [(0,3),(0,3),(0,3),(0,1),(0,1)] [[(0,3),(0,3),(0,1),(0,1)],[(0,3),(0,3),(0,1),(0,1),(0,1)]]
.empty
.empty)
.empty))))
(.node [(0,3),(2,3),(0,3),(0,3),(0,1)] [[(2,3),(0,3),(0,3),(0,1)]]
(.node [(0,3),(1,3),(0,3),(0,3),(0,1)] [[(1,3),(0,3),(0,3),(0,1)]]
(.node [(0,3),(1,3),(0,3),(0,1)] [[(1,3),(0,3),(0,1)]]
(.node [(0,3),(0,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,3),(0,1)],[(0,3),(0,3),(0,3),(0,1),(0,1)]]
(.node [(0,3),(0,3),(0,3),(0,3)] [[(0,3),(0,3),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,3),(1,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3)]]
(.node [(0,3),(1,3),(0,3),(0,2)] [[(1,3),(0,3),(0,2)]]
.empty
.empty)
.empty))
(.node [(0,3),(2,3),(0,3),(0,1)] [[(2,3),(0,3),(0,1)]]
(.node [(0,3),(1,3),(0,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3),(0,3)],[(1,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(0,3),(1,3),(0,3),(0,3),(0,2)] [[(1,3),(0,3),(0,3),(0,2)]]
.empty
.empty)
.empty)
(.node [(0,3),(2,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3)]]
(.node [(0,3),(2,3),(0,3),(0,2)] [[(2,3),(0,3),(0,2)]]
.empty
.empty)
.empty)))
(.node [(1,1),(1,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3)]]
(.node [(1,1)] [[]]
(.node [(0,3),(2,3),(0,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3),(0,3)],[(2,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(0,3),(2,3),(0,3),(0,3),(0,2)] [[(2,3),(0,3),(0,3),(0,2)]]
.empty
.empty)
.empty)
(.node [(1,1),(1,3),(0,3),(0,2)] [[(1,3),(0,3),(0,2)]]
(.node [(1,1),(1,3),(0,3),(0,1)] [[(1,3),(0,3),(0,1)]]
.empty
.empty)
.empty))
(.node [(1,1),(1,3),(0,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3),(0,3)],[(1,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(1,1),(1,3),(0,3),(0,3),(0,2)] [[(1,3),(0,3),(0,3),(0,2)]]
(.node [(1,1),(1,3),(0,3),(0,3),(0,1)] [[(1,3),(0,3),(0,3),(0,1)]]
.empty
.empty)
.empty)
(.node [(1,1),(2,3),(0,3),(0,1)] [[(2,3),(0,3),(0,1)]]
.empty
.empty))))))
(.node [(2,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,1)]]
(.node [(1,3),(0,1),(2,3),(0,3),(0,2)] [[(0,1),(2,3),(0,3),(0,2)]]
(.node [(1,2),(2,3),(0,3),(0,1)] [[(2,3),(0,3),(0,1)]]
(.node [(1,2),(1,3),(0,3),(0,1)] [[(1,3),(0,3),(0,1)]]
(.node [(1,1),(2,3),(0,3),(0,3),(0,2)] [[(2,3),(0,3),(0,3),(0,2)]]
(.node [(1,1),(2,3),(0,3),(0,3),(0,1)] [[(2,3),(0,3),(0,3),(0,1)]]
(.node [(1,1),(2,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3)]]
.empty
.empty)
.empty)
(.node [(1,2)] [[]]
(.node [(1,1),(2,3),(0,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3),(0,3)],[(2,3),(0,3),(0,3),(0,3),(0,1)]]
.empty
.empty)
.empty))
(.node [(1,2),(1,3),(0,3),(0,3),(0,1)] [[(1,3),(0,3),(0,3),(0,1)]]
(.node [(1,2),(1,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3)]]
(.node [(1,2),(1,3),(0,3),(0,2)] [[(1,3),(0,3),(0,2)]]
.empty
.empty)
.empty)
(.node [(1,2),(1,3),(0,3),(0,3),(0,3)] [[(1,3),(0,3),(0,3),(0,3)],[(1,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(1,2),(1,3),(0,3),(0,3),(0,2)] [[(1,3),(0,3),(0,3),(0,2)]]
.empty
.empty)
.empty)))
(.node [(1,3)] [[]]
(.node [(1,2),(2,3),(0,3),(0,3),(0,1)] [[(2,3),(0,3),(0,3),(0,1)]]
(.node [(1,2),(2,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3)]]
(.node [(1,2),(2,3),(0,3),(0,2)] [[(2,3),(0,3),(0,2)]]
.empty
.empty)
.empty)
(.node [(1,2),(2,3),(0,3),(0,3),(0,3)] [[(2,3),(0,3),(0,3),(0,3)],[(2,3),(0,3),(0,3),(0,3),(0,1)]]
(.node [(1,2),(2,3),(0,3),(0,3),(0,2)] [[(2,3),(0,3),(0,3),(0,2)]]
.empty
.empty)
.empty))
(.node [(1,3),(0,1),(1,3),(0,3),(0,2)] [[(0,1),(1,3),(0,3),(0,2)]]
(.node [(1,3),(0,1),(1,3),(0,3),(0,1)] [[(0,1),(1,3),(0,3),(0,1)]]
(.node [(1,3),(0,1)] [[(0,1)]]
.empty
.empty)
.empty)
(.node [(1,3),(0,1),(2,3),(0,3),(0,1)] [[(0,1),(2,3),(0,3),(0,1)]]
(.node [(1,3),(0,1),(1,3),(0,3),(0,3)] [[(0,1),(1,3),(0,3),(0,3)],[(0,1),(1,3),(0,3),(0,3),(0,1)],[(0,1),(1,3),(0,3),(0,3),(0,2)],[(0,1),(1,3),(0,3),(0,3),(0,3)]]
.empty
.empty)
.empty))))
(.node [(2,3),(0,1)] [[(0,1)]]
(.node [(1,3),(0,3),(0,3)] [[(0,3),(0,3)]]
(.node [(1,3),(0,3)] [[(0,3)]]
(.node [(1,3),(0,2)] [[(0,2)]]
(.node [(1,3),(0,1),(2,3),(0,3),(0,3)] [[(0,1),(2,3),(0,3),(0,3)],[(0,1),(2,3),(0,3),(0,3),(0,1)],[(0,1),(2,3),(0,3),(0,3),(0,2)],[(0,1),(2,3),(0,3),(0,3),(0,3)]]
.empty
.empty)
.empty)
(.node [(1,3),(0,3),(0,2)] [[(0,3),(0,2)]]
(.node [(1,3),(0,3),(0,1)] [[(0,3),(0,1)]]
.empty
.empty)
.empty))
(.node [(1,3),(0,3),(0,3),(0,2),(0,1)] [[(0,3),(0,3),(0,2),(0,1)],[(0,3),(0,3),(0,2),(0,1),(0,1)]]
(.node [(1,3),(0,3),(0,3),(0,2)] [[(0,3),(0,3),(0,2)]]
(.node [(1,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,1)]]
.empty
.empty)
.empty)
(.node [(1,3),(0,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,3),(0,1)],[(0,3),(0,3),(0,3),(0,1),(0,1)]]
(.node [(1,3),(0,3),(0,3),(0,3)] [[(0,3),(0,3),(0,3)]]
.empty
.empty)
.empty)))
(.node [(2,3),(0,1),(2,3),(0,3),(0,3)] [[(0,1),(2,3),(0,3),(0,3)],[(0,1),(2,3),(0,3),(0,3),(0,1)],[(0,1),(2,3),(0,3),(0,3),(0,2)],[(0,1),(2,3),(0,3),(0,3),(0,3)]]
(.node [(2,3),(0,1),(1,3),(0,3),(0,3)] [[(0,1),(1,3),(0,3),(0,3)],[(0,1),(1,3),(0,3),(0,3),(0,1)],[(0,1),(1,3),(0,3),(0,3),(0,2)],[(0,1),(1,3),(0,3),(0,3),(0,3)]]
(.node [(2,3),(0,1),(1,3),(0,3),(0,2)] [[(0,1),(1,3),(0,3),(0,2)]]
(.node [(2,3),(0,1),(1,3),(0,3),(0,1)] [[(0,1),(1,3),(0,3),(0,1)]]
.empty
.empty)
.empty)
(.node [(2,3),(0,1),(2,3),(0,3),(0,2)] [[(0,1),(2,3),(0,3),(0,2)]]
(.node [(2,3),(0,1),(2,3),(0,3),(0,1)] [[(0,1),(2,3),(0,3),(0,1)]]
.empty
.empty)
.empty))
(.node [(2,3),(0,3),(0,2)] [[(0,3),(0,2)]]
(.node [(2,3),(0,3),(0,1)] [[(0,3),(0,1)]]
(.node [(2,3),(0,2)] [[(0,2)]]
.empty
.empty)
.empty)
(.node [(2,3),(0,3),(0,3)] [[(0,3),(0,3)]]
.empty
.empty)))))
(.node [(4,3),(0,3),(0,3),(0,3)] [[(0,3),(0,3),(0,3)]]
(.node [(3,3),(0,3),(0,3),(0,2)] [[(0,3),(0,3),(0,2)]]
(.node [(3,3),(0,1),(2,3),(0,3),(0,3)] [[(0,1),(2,3),(0,3),(0,3)],[(0,1),(2,3),(0,3),(0,3),(0,1)],[(0,1),(2,3),(0,3),(0,3),(0,2)],[(0,1),(2,3),(0,3),(0,3),(0,3)]]
(.node [(2,3),(0,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,3),(0,1)],[(0,3),(0,3),(0,3),(0,1),(0,1)]]
(.node [(2,3),(0,3),(0,3),(0,3)] [[(0,3),(0,3),(0,3)]]
(.node [(2,3),(0,3),(0,3),(0,2)] [[(0,3),(0,3),(0,2)]]
.empty
.empty)
.empty)
(.node [(3,3),(0,1),(2,3),(0,3),(0,2)] [[(0,1),(2,3),(0,3),(0,2)]]
(.node [(3,3),(0,1),(2,3),(0,3),(0,1)] [[(0,1),(2,3),(0,3),(0,1)]]
.empty
.empty)
.empty))
(.node [(3,3),(0,3),(0,2)] [[(0,3),(0,2)]]
(.node [(3,3),(0,3),(0,1)] [[(0,3),(0,1)]]
(.node [(3,3),(0,2)] [[(0,2)]]
.empty
.empty)
.empty)
(.node [(3,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,1)]]
(.node [(3,3),(0,3),(0,3)] [[(0,3),(0,3)]]
.empty
.empty)
.empty)))
(.node [(4,3),(0,2)] [[(0,2)]]
(.node [(4,3),(0,1),(2,3),(0,3),(0,1)] [[(0,1),(2,3),(0,3),(0,1)]]
(.node [(3,3),(0,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,3),(0,1)],[(0,3),(0,3),(0,3),(0,1),(0,1)]]
(.node [(3,3),(0,3),(0,3),(0,3)] [[(0,3),(0,3),(0,3)]]
.empty
.empty)
.empty)
(.node [(4,3),(0,1),(2,3),(0,3),(0,3)] [[(0,1),(2,3),(0,3),(0,3)],[(0,1),(2,3),(0,3),(0,3),(0,1)],[(0,1),(2,3),(0,3),(0,3),(0,2)],[(0,1),(2,3),(0,3),(0,3),(0,3)]]
(.node [(4,3),(0,1),(2,3),(0,3),(0,2)] [[(0,1),(2,3),(0,3),(0,2)]]
.empty
.empty)
.empty))
(.node [(4,3),(0,3),(0,3)] [[(0,3),(0,3)]]
(.node [(4,3),(0,3),(0,2)] [[(0,3),(0,2)]]
(.node [(4,3),(0,3),(0,1)] [[(0,3),(0,1)]]
.empty
.empty)
.empty)
(.node [(4,3),(0,3),(0,3),(0,2)] [[(0,3),(0,3),(0,2)]]
(.node [(4,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,1)]]
.empty
.empty)
.empty))))
(.node [(6,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,1)]]
(.node [(5,3),(0,3),(0,3),(0,2)] [[(0,3),(0,3),(0,2)]]
(.node [(5,3),(0,3),(0,2)] [[(0,3),(0,2)]]
(.node [(5,3),(0,3),(0,1)] [[(0,3),(0,1)]]
(.node [(4,3),(0,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,3),(0,1)],[(0,3),(0,3),(0,3),(0,1),(0,1)]]
.empty
.empty)
.empty)
(.node [(5,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,1)]]
(.node [(5,3),(0,3),(0,3)] [[(0,3),(0,3)]]
.empty
.empty)
.empty))
(.node [(6,3),(0,3),(0,1)] [[(0,3),(0,1)]]
(.node [(5,3),(0,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,3),(0,1)],[(0,3),(0,3),(0,3),(0,1),(0,1)]]
(.node [(5,3),(0,3),(0,3),(0,3)] [[(0,3),(0,3),(0,3)]]
.empty
.empty)
.empty)
(.node [(6,3),(0,3),(0,3)] [[(0,3),(0,3)]]
(.node [(6,3),(0,3),(0,2)] [[(0,3),(0,2)]]
.empty
.empty)
.empty)))
(.node [(7,3),(0,3),(0,3)] [[(0,3),(0,3)]]
(.node [(6,3),(0,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,3),(0,1)],[(0,3),(0,3),(0,3),(0,1),(0,1)]]
(.node [(6,3),(0,3),(0,3),(0,3)] [[(0,3),(0,3),(0,3)]]
(.node [(6,3),(0,3),(0,3),(0,2)] [[(0,3),(0,3),(0,2)]]
.empty
.empty)
.empty)
(.node [(7,3),(0,3),(0,2)] [[(0,3),(0,2)]]
(.node [(7,3),(0,3),(0,1)] [[(0,3),(0,1)]]
.empty
.empty)
.empty))
(.node [(7,3),(0,3),(0,3),(0,3)] [[(0,3),(0,3),(0,3)]]
(.node [(7,3),(0,3),(0,3),(0,2)] [[(0,3),(0,3),(0,2)]]
(.node [(7,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,1)]]
.empty
.empty)
.empty)
(.node [(7,3),(0,3),(0,3),(0,3),(0,1)] [[(0,3),(0,3),(0,3),(0,1)],[(0,3),(0,3),(0,3),(0,1),(0,1)]]
.empty
.empty)))))))
  plans := (.node (3,[5],[(0,2),(2,3),(0,3),(0,1)]) ⟨7,2,4,[4],[(1,2),(2,3),(0,3),(0,1)],1⟩
(.node (1,[1,1],[(2,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,1],[(3,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[2,1],[(1,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[3,1],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[0,4],[(0,2),(2,3),(0,3),(0,2)]) ⟨3,2,4,[1,4],[(0,1),(2,3),(0,3),(0,2)],1⟩
(.node (0,[0,0],[(1,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[1,0],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (0,[],[(6,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[1],[(5,3),(0,3),(0,3),(0,3)],1⟩
(.node (0,[],[(4,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[1],[(3,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[],[(4,3),(0,2)]) ⟨2,2,4,[1],[(3,3),(0,2)],1⟩
(.node (0,[],[(2,3),(0,1),(1,3),(0,3)]) ⟨2,2,4,[1],[(1,3),(0,1),(1,3),(0,3)],1⟩
(.node (0,[],[(2,3),(0,1)]) ⟨2,2,4,[1],[(1,3),(0,1)],1⟩
(.node (0,[],[]) ⟨2,2,4,[1],[],1⟩
.empty
.empty)
.empty)
(.node (0,[],[(4,3),(0,1),(2,3),(0,3)]) ⟨2,2,4,[1],[(3,3),(0,1),(2,3),(0,3)],1⟩
.empty
.empty))
(.node (0,[],[(4,3),(0,3),(0,2)]) ⟨2,2,4,[1],[(3,3),(0,3),(0,2)],1⟩
(.node (0,[],[(4,3),(0,3),(0,1)]) ⟨2,2,4,[1],[(3,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[],[(4,3),(0,3),(0,3)]) ⟨2,2,4,[1],[(3,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (0,[],[(6,3),(0,3),(0,2)]) ⟨2,2,4,[1],[(5,3),(0,3),(0,2)],1⟩
(.node (0,[],[(4,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[1],[(3,3),(0,3),(0,3),(0,3)],1⟩
(.node (0,[],[(4,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[1],[(3,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[],[(6,3),(0,3),(0,1)]) ⟨2,2,4,[1],[(5,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[],[(6,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[1],[(5,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[],[(6,3),(0,3),(0,3)]) ⟨2,2,4,[1],[(5,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[],[(6,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[1],[(5,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (0,[0,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨3,2,4,[1,0],[(0,3),(0,3),(0,3)],1⟩
(.node (0,[0,0],[(0,3),(0,3)]) ⟨3,2,4,[1,0],[(0,3),(0,2)],1⟩
(.node (0,[0,0],[(0,3),(0,1)]) ⟨3,2,4,[1,0],[(0,3)],1⟩
(.node (0,[0,0],[(0,3)]) ⟨3,2,4,[1,0],[(0,2)],1⟩
(.node (0,[0,0],[(0,2)]) ⟨3,2,4,[1,0],[(0,1)],1⟩
.empty
.empty)
.empty)
(.node (0,[0,0],[(0,3),(0,2)]) ⟨3,2,4,[1,0],[(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[0,0],[(0,3),(0,3),(0,2)]) ⟨3,2,4,[1,0],[(0,3),(0,3),(0,1)],1⟩
(.node (0,[0,0],[(0,3),(0,3),(0,1)]) ⟨3,2,4,[1,0],[(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[0,0],[(0,3),(0,3),(0,3)]) ⟨3,2,4,[1,0],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (0,[0,0],[(1,3),(0,3),(0,2)]) ⟨2,2,4,[1,0],[(0,3),(0,3),(0,2)],1⟩
(.node (0,[0,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨3,2,4,[1,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[0,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨3,2,4,[1,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[0,0],[(1,3),(0,3),(0,1)]) ⟨2,2,4,[1,0],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[0,0],[(1,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[1,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[0,0],[(1,3),(0,3),(0,3)]) ⟨2,2,4,[1,0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[0,0],[(1,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[1,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))))
(.node (0,[0,2],[(0,2),(1,3),(0,3),(0,1)]) ⟨3,2,4,[1,2],[(0,1),(1,3),(0,3),(0,1)],1⟩
(.node (0,[0,1],[(0,3),(0,3),(0,3),(0,3)]) ⟨3,2,4,[1,1],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[0,1],[(0,3),(0,3),(0,2)]) ⟨3,2,4,[1,1],[(0,3),(0,3),(0,1)],1⟩
(.node (0,[0,1],[(0,3),(0,3)]) ⟨3,2,4,[1,1],[(0,3),(0,2)],1⟩
(.node (0,[0,1],[(0,3),(0,2)]) ⟨3,2,4,[1,1],[(0,3),(0,1)],1⟩
(.node (0,[0,1],[(0,3)]) ⟨3,2,4,[1,1],[(0,2)],1⟩
.empty
.empty)
.empty)
(.node (0,[0,1],[(0,3),(0,3),(0,1)]) ⟨3,2,4,[1,1],[(0,3),(0,3)],1⟩
.empty
.empty))
(.node (0,[0,1],[(0,3),(0,3),(0,3),(0,1)]) ⟨3,2,4,[1,1],[(0,3),(0,3),(0,3)],1⟩
(.node (0,[0,1],[(0,3),(0,3),(0,3)]) ⟨3,2,4,[1,1],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[0,1],[(0,3),(0,3),(0,3),(0,2)]) ⟨3,2,4,[1,1],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (0,[0,1],[(2,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[1,1],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[0,1],[(2,3),(0,3),(0,2)]) ⟨2,2,4,[1,1],[(1,3),(0,3),(0,2)],1⟩
(.node (0,[0,1],[(2,3),(0,3),(0,1)]) ⟨2,2,4,[1,1],[(1,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[0,1],[(2,3),(0,3),(0,3)]) ⟨2,2,4,[1,1],[(1,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (0,[0,1],[(2,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[1,1],[(1,3),(0,3),(0,3),(0,3)],1⟩
(.node (0,[0,1],[(2,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[1,1],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[0,2],[(0,2)]) ⟨3,2,4,[1,2],[(0,1)],1⟩
.empty
.empty))))
(.node (0,[0,2],[(1,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[1,2],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (0,[0,2],[(1,3),(0,3),(0,2)]) ⟨2,2,4,[1,2],[(0,3),(0,3),(0,2)],1⟩
(.node (0,[0,2],[(0,2),(1,3),(0,3),(0,3)]) ⟨3,2,4,[1,2],[(0,1),(1,3),(0,3),(0,3)],1⟩
(.node (0,[0,2],[(0,2),(1,3),(0,3),(0,2)]) ⟨3,2,4,[1,2],[(0,1),(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[0,2],[(1,3),(0,3),(0,1)]) ⟨2,2,4,[1,2],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[0,2],[(1,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[1,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[0,2],[(1,3),(0,3),(0,3)]) ⟨2,2,4,[1,2],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[0,2],[(1,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[1,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (0,[0,3],[(1,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[1,3],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[0,3],[(1,3),(0,3),(0,2)]) ⟨2,2,4,[1,3],[(0,3),(0,3),(0,2)],1⟩
(.node (0,[0,3],[(1,3),(0,3),(0,1)]) ⟨2,2,4,[1,3],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[0,3],[(1,3),(0,3),(0,3)]) ⟨2,2,4,[1,3],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (0,[0,3],[(1,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[1,3],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (0,[0,3],[(1,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[1,3],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[0,4],[(0,2),(2,3),(0,3),(0,1)]) ⟨3,2,4,[1,4],[(0,1),(2,3),(0,3),(0,1)],1⟩
.empty
.empty))))))
(.node (0,[1,5],[(0,3),(0,3),(0,1)]) ⟨3,2,4,[2,5],[(0,3),(0,3)],1⟩
(.node (0,[1,2],[(4,3),(0,1),(2,3),(0,3)]) ⟨2,2,4,[2,2],[(3,3),(0,1),(2,3),(0,3)],1⟩
(.node (0,[1,2],[(0,3),(0,1)]) ⟨3,2,4,[2,2],[(0,3)],1⟩
(.node (0,[1,0],[(0,3),(0,3),(0,3)]) ⟨3,2,4,[2,0],[(0,3),(0,3),(0,2)],1⟩
(.node (0,[1,0],[(0,3),(0,3),(0,1)]) ⟨3,2,4,[2,0],[(0,3),(0,3)],1⟩
(.node (0,[1,0],[(0,3),(0,3)]) ⟨3,2,4,[2,0],[(0,3),(0,2)],1⟩
(.node (0,[0,4],[(0,2),(2,3),(0,3),(0,3)]) ⟨3,2,4,[1,4],[(0,1),(2,3),(0,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (0,[1,0],[(0,3),(0,3),(0,2)]) ⟨3,2,4,[2,0],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[1,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨3,2,4,[2,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[1,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨3,2,4,[2,0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[1,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨3,2,4,[2,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (0,[1,2],[(0,3),(0,3),(0,3)]) ⟨3,2,4,[2,2],[(0,3),(0,3),(0,2)],1⟩
(.node (0,[1,2],[(0,3),(0,3),(0,1)]) ⟨3,2,4,[2,2],[(0,3),(0,3)],1⟩
(.node (0,[1,2],[(0,3),(0,3)]) ⟨3,2,4,[2,2],[(0,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[1,2],[(0,3),(0,3),(0,2)]) ⟨3,2,4,[2,2],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[1,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨3,2,4,[2,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[1,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨3,2,4,[2,2],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[1,2],[(0,3),(0,3),(0,3),(0,3)]) ⟨3,2,4,[2,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (0,[1,4],[(0,3),(0,3)]) ⟨3,2,4,[2,4],[(0,3),(0,2)],1⟩
(.node (0,[1,2],[(4,3),(0,3),(0,3)]) ⟨2,2,4,[2,2],[(3,3),(0,3),(0,3)],1⟩
(.node (0,[1,2],[(4,3),(0,3),(0,1)]) ⟨2,2,4,[2,2],[(3,3),(0,3),(0,1)],1⟩
(.node (0,[1,2],[(4,3),(0,2)]) ⟨2,2,4,[2,2],[(3,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[1,2],[(4,3),(0,3),(0,2)]) ⟨2,2,4,[2,2],[(3,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (0,[1,2],[(4,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[2,2],[(3,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[1,2],[(4,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[2,2],[(3,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[1,2],[(4,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[2,2],[(3,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (0,[1,4],[(0,3),(0,3),(0,3),(0,1)]) ⟨3,2,4,[2,4],[(0,3),(0,3),(0,3)],1⟩
(.node (0,[1,4],[(0,3),(0,3),(0,2)]) ⟨3,2,4,[2,4],[(0,3),(0,3),(0,1)],1⟩
(.node (0,[1,4],[(0,3),(0,3),(0,1)]) ⟨3,2,4,[2,4],[(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[1,4],[(0,3),(0,3),(0,3)]) ⟨3,2,4,[2,4],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (0,[1,4],[(0,3),(0,3),(0,3),(0,3)]) ⟨3,2,4,[2,4],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[1,4],[(0,3),(0,3),(0,3),(0,2)]) ⟨3,2,4,[2,4],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[1,5],[(0,3),(0,3)]) ⟨3,2,4,[2,5],[(0,3),(0,2)],1⟩
.empty
.empty)))))
(.node (0,[2],[(2,3),(0,3),(0,1)]) ⟨2,2,4,[3],[(1,3),(0,3),(0,1)],1⟩
(.node (0,[2],[(0,3),(1,3),(0,3),(0,3)]) ⟨3,2,4,[3],[(0,2),(1,3),(0,3),(0,3)],1⟩
(.node (0,[1,5],[(0,3),(0,3),(0,3),(0,3)]) ⟨3,2,4,[2,5],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[1,5],[(0,3),(0,3),(0,3),(0,1)]) ⟨3,2,4,[2,5],[(0,3),(0,3),(0,3)],1⟩
(.node (0,[1,5],[(0,3),(0,3),(0,3)]) ⟨3,2,4,[2,5],[(0,3),(0,3),(0,2)],1⟩
(.node (0,[1,5],[(0,3),(0,3),(0,2)]) ⟨3,2,4,[2,5],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (0,[1,5],[(0,3),(0,3),(0,3),(0,2)]) ⟨3,2,4,[2,5],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[2],[(0,3),(1,3),(0,3),(0,1)]) ⟨3,2,4,[3],[(0,2),(1,3),(0,3),(0,1)],1⟩
(.node (0,[2],[(0,3)]) ⟨3,2,4,[3],[(0,2)],1⟩
.empty
.empty)
(.node (0,[2],[(0,3),(1,3),(0,3),(0,2)]) ⟨3,2,4,[3],[(0,2),(1,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (0,[2],[(1,3),(0,3),(0,3)]) ⟨2,2,4,[3],[(0,3),(0,3),(0,3)],1⟩
(.node (0,[2],[(1,3),(0,3),(0,1)]) ⟨2,2,4,[3],[(0,3),(0,3),(0,1)],1⟩
(.node (0,[2],[(1,3),(0,2)]) ⟨2,2,4,[3],[(0,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[2],[(1,3),(0,3),(0,2)]) ⟨2,2,4,[3],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (0,[2],[(1,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[3],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[2],[(1,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[3],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[2],[(1,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[3],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))))
(.node (0,[2],[(7,3),(0,3),(0,3)]) ⟨2,2,4,[3],[(6,3),(0,3),(0,3)],1⟩
(.node (0,[2],[(2,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[3],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[2],[(2,3),(0,3),(0,3)]) ⟨2,2,4,[3],[(1,3),(0,3),(0,3)],1⟩
(.node (0,[2],[(2,3),(0,3),(0,2)]) ⟨2,2,4,[3],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[2],[(2,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[3],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[2],[(7,3),(0,3),(0,1)]) ⟨2,2,4,[3],[(6,3),(0,3),(0,1)],1⟩
(.node (0,[2],[(2,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[3],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[2],[(7,3),(0,3),(0,2)]) ⟨2,2,4,[3],[(6,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (0,[2,1],[(1,3),(0,2)]) ⟨2,2,4,[3,1],[(0,3),(0,2)],1⟩
(.node (0,[2],[(7,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[3],[(6,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[2],[(7,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[3],[(6,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[2],[(7,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[3],[(6,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (0,[2,1],[(1,3),(0,3),(0,2)]) ⟨2,2,4,[3,1],[(0,3),(0,3),(0,2)],1⟩
(.node (0,[2,1],[(1,3),(0,3),(0,1)]) ⟨2,2,4,[3,1],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[2,1],[(1,3),(0,3),(0,3)]) ⟨2,2,4,[3,1],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))))))
(.node (1,[0,1],[(3,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[1],[(4,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[],[(1,3),(0,1),(1,3),(0,3)]) ⟨0,2,4,[],[(2,3),(0,1),(1,3),(0,3)],1⟩
(.node (0,[4],[(0,3),(2,3),(0,3),(0,3)]) ⟨3,2,4,[5],[(0,2),(2,3),(0,3),(0,3)],1⟩
(.node (0,[3,2],[(2,3),(0,3),(0,1)]) ⟨2,2,4,[4,2],[(1,3),(0,3),(0,1)],1⟩
(.node (0,[2,1],[(7,3),(0,3),(0,3)]) ⟨2,2,4,[3,1],[(6,3),(0,3),(0,3)],1⟩
(.node (0,[2,1],[(7,3),(0,3),(0,1)]) ⟨2,2,4,[3,1],[(6,3),(0,3),(0,1)],1⟩
(.node (0,[2,1],[(1,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[3,1],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (0,[2,1],[(1,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[3,1],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (0,[2,1],[(7,3),(0,3),(0,2)]) ⟨2,2,4,[3,1],[(6,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (0,[2,1],[(7,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[3,1],[(6,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[2,1],[(7,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[3,1],[(6,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[2,1],[(7,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[3,1],[(6,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (0,[3,2],[(2,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[4,2],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[3,2],[(2,3),(0,3),(0,3)]) ⟨2,2,4,[4,2],[(1,3),(0,3),(0,3)],1⟩
(.node (0,[3,2],[(2,3),(0,3),(0,2)]) ⟨2,2,4,[4,2],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (0,[3,2],[(2,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[4,2],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[4],[(0,3),(2,3),(0,3),(0,1)]) ⟨3,2,4,[5],[(0,2),(2,3),(0,3),(0,1)],1⟩
(.node (0,[3,2],[(2,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[4,2],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[4],[(0,3),(2,3),(0,3),(0,2)]) ⟨3,2,4,[5],[(0,2),(2,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (0,[4,1],[(0,3),(2,3),(0,3),(0,3)]) ⟨3,2,4,[5,1],[(0,2),(2,3),(0,3),(0,3)],1⟩
(.node (0,[4],[(1,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[5],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (0,[4],[(1,3),(0,3),(0,3)]) ⟨2,2,4,[5],[(0,3),(0,3),(0,3)],1⟩
(.node (0,[4],[(1,3),(0,3),(0,2)]) ⟨2,2,4,[5],[(0,3),(0,3),(0,2)],1⟩
(.node (0,[4],[(1,3),(0,3),(0,1)]) ⟨2,2,4,[5],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (0,[4],[(1,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[5],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (0,[4,1],[(0,3),(2,3),(0,3),(0,1)]) ⟨3,2,4,[5,1],[(0,2),(2,3),(0,3),(0,1)],1⟩
(.node (0,[4],[(1,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[5],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (0,[4,1],[(0,3),(2,3),(0,3),(0,2)]) ⟨3,2,4,[5,1],[(0,2),(2,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (0,[5,2],[(1,3),(0,3),(0,3),(0,1)]) ⟨2,2,4,[6,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (0,[5,2],[(1,3),(0,3),(0,2)]) ⟨2,2,4,[6,2],[(0,3),(0,3),(0,2)],1⟩
(.node (0,[5,2],[(1,3),(0,3),(0,1)]) ⟨2,2,4,[6,2],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (0,[5,2],[(1,3),(0,3),(0,3)]) ⟨2,2,4,[6,2],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (0,[5,2],[(1,3),(0,3),(0,3),(0,3)]) ⟨2,2,4,[6,2],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (0,[5,2],[(1,3),(0,3),(0,3),(0,2)]) ⟨2,2,4,[6,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[],[(1,3),(0,1)]) ⟨0,2,4,[],[(2,3),(0,1)],1⟩
.empty
.empty)))))
(.node (1,[0,0],[(0,3),(0,3),(0,3)]) ⟨0,2,4,[0],[(1,3),(0,3),(0,3)],1⟩
(.node (1,[],[(5,3),(0,3),(0,1)]) ⟨0,2,4,[],[(6,3),(0,3),(0,1)],1⟩
(.node (1,[],[(3,3),(0,3),(0,3)]) ⟨0,2,4,[],[(4,3),(0,3),(0,3)],1⟩
(.node (1,[],[(3,3),(0,3),(0,1)]) ⟨0,2,4,[],[(4,3),(0,3),(0,1)],1⟩
(.node (1,[],[(3,3),(0,2)]) ⟨0,2,4,[],[(4,3),(0,2)],1⟩
(.node (1,[],[(3,3),(0,1),(2,3),(0,3)]) ⟨0,2,4,[],[(4,3),(0,1),(2,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (1,[],[(3,3),(0,3),(0,2)]) ⟨0,2,4,[],[(4,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (1,[],[(3,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[],[(4,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[],[(3,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[],[(4,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[],[(3,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[],[(4,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (1,[],[(5,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[],[(6,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[],[(5,3),(0,3),(0,3)]) ⟨0,2,4,[],[(6,3),(0,3),(0,3)],1⟩
(.node (1,[],[(5,3),(0,3),(0,2)]) ⟨0,2,4,[],[(6,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[],[(5,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[],[(6,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (1,[0,0],[(0,3),(0,3),(0,1)]) ⟨0,2,4,[0],[(1,3),(0,3),(0,1)],1⟩
(.node (1,[],[(5,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[],[(6,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[0,0],[(0,3),(0,3),(0,2)]) ⟨0,2,4,[0],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (1,[0,0],[(1,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[0],[(2,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[0,0],[(1,3),(0,3),(0,1)]) ⟨0,2,4,[0],[(2,3),(0,3),(0,1)],1⟩
(.node (1,[0,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[0],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[0,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[0],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[0,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[0],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (1,[0,0],[(1,3),(0,3),(0,3)]) ⟨0,2,4,[0],[(2,3),(0,3),(0,3)],1⟩
(.node (1,[0,0],[(1,3),(0,3),(0,2)]) ⟨0,2,4,[0],[(2,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[0,0],[(1,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[0],[(2,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (1,[0,1],[(3,3),(0,3),(0,1)]) ⟨0,2,4,[1],[(4,3),(0,3),(0,1)],1⟩
(.node (1,[0,1],[(3,3),(0,1),(2,3),(0,3)]) ⟨0,2,4,[1],[(4,3),(0,1),(2,3),(0,3)],1⟩
(.node (1,[0,0],[(1,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[0],[(2,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[0,1],[(3,3),(0,2)]) ⟨0,2,4,[1],[(4,3),(0,2)],1⟩
.empty
.empty))
(.node (1,[0,1],[(3,3),(0,3),(0,3)]) ⟨0,2,4,[1],[(4,3),(0,3),(0,3)],1⟩
(.node (1,[0,1],[(3,3),(0,3),(0,2)]) ⟨0,2,4,[1],[(4,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[0,1],[(3,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[1],[(4,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))))))
(.node (1,[0,5],[(0,3),(0,3),(0,1)]) ⟨0,2,4,[5],[(1,3),(0,3),(0,1)],1⟩
(.node (1,[0,2],[(6,3),(0,3),(0,3)]) ⟨0,2,4,[2],[(7,3),(0,3),(0,3)],1⟩
(.node (1,[0,2],[(1,3),(0,3),(0,1)]) ⟨0,2,4,[2],[(2,3),(0,3),(0,1)],1⟩
(.node (1,[0,2],[(0,3),(0,3),(0,3)]) ⟨0,2,4,[2],[(1,3),(0,3),(0,3)],1⟩
(.node (1,[0,2],[(0,3),(0,3),(0,1)]) ⟨0,2,4,[2],[(1,3),(0,3),(0,1)],1⟩
(.node (1,[0,2],[(0,3),(0,2)]) ⟨0,2,4,[2],[(1,3),(0,2)],1⟩
(.node (1,[0,1],[(3,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[1],[(4,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (1,[0,2],[(0,3),(0,3),(0,2)]) ⟨0,2,4,[2],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (1,[0,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[2],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[0,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[2],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[0,2],[(0,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[2],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (1,[0,2],[(1,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[2],[(2,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[0,2],[(1,3),(0,3),(0,3)]) ⟨0,2,4,[2],[(2,3),(0,3),(0,3)],1⟩
(.node (1,[0,2],[(1,3),(0,3),(0,2)]) ⟨0,2,4,[2],[(2,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[0,2],[(1,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[2],[(2,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (1,[0,2],[(6,3),(0,3),(0,1)]) ⟨0,2,4,[2],[(7,3),(0,3),(0,1)],1⟩
(.node (1,[0,2],[(1,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[2],[(2,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[0,2],[(6,3),(0,3),(0,2)]) ⟨0,2,4,[2],[(7,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (1,[0,3],[(1,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[3],[(2,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[0,3],[(1,3),(0,3),(0,1)]) ⟨0,2,4,[3],[(2,3),(0,3),(0,1)],1⟩
(.node (1,[0,2],[(6,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[2],[(7,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[0,2],[(6,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[2],[(7,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[0,2],[(6,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[2],[(7,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (1,[0,3],[(1,3),(0,3),(0,3)]) ⟨0,2,4,[3],[(2,3),(0,3),(0,3)],1⟩
(.node (1,[0,3],[(1,3),(0,3),(0,2)]) ⟨0,2,4,[3],[(2,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[0,3],[(1,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[3],[(2,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (1,[0,4],[(0,3),(0,3),(0,3)]) ⟨0,2,4,[4],[(1,3),(0,3),(0,3)],1⟩
(.node (1,[0,4],[(0,3),(0,3),(0,1)]) ⟨0,2,4,[4],[(1,3),(0,3),(0,1)],1⟩
(.node (1,[0,3],[(1,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[3],[(2,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[0,4],[(0,3),(0,3),(0,2)]) ⟨0,2,4,[4],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (1,[0,4],[(0,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[4],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[0,4],[(0,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[4],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[0,4],[(0,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[4],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))))
(.node (1,[1],[(4,3),(0,3),(0,2)]) ⟨1,2,4,[],[(5,3),(0,3),(0,2)],1⟩
(.node (1,[1],[(2,3),(0,2)]) ⟨1,2,4,[],[(3,3),(0,2)],1⟩
(.node (1,[0,5],[(0,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[5],[(1,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[0,5],[(0,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[5],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[0,5],[(0,3),(0,3),(0,3)]) ⟨0,2,4,[5],[(1,3),(0,3),(0,3)],1⟩
(.node (1,[0,5],[(0,3),(0,3),(0,2)]) ⟨0,2,4,[5],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (1,[0,5],[(0,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[5],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (1,[1],[(0,3),(0,1),(1,3),(0,3)]) ⟨1,2,4,[],[(1,3),(0,1),(1,3),(0,3)],1⟩
(.node (1,[1],[(0,3),(0,1)]) ⟨1,2,4,[],[(1,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[1],[(2,3),(0,1),(2,3),(0,3)]) ⟨1,2,4,[],[(3,3),(0,1),(2,3),(0,3)],1⟩
.empty
.empty)))
(.node (1,[1],[(2,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[],[(3,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[1],[(2,3),(0,3),(0,2)]) ⟨1,2,4,[],[(3,3),(0,3),(0,2)],1⟩
(.node (1,[1],[(2,3),(0,3),(0,1)]) ⟨1,2,4,[],[(3,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[1],[(2,3),(0,3),(0,3)]) ⟨1,2,4,[],[(3,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (1,[1],[(2,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[],[(3,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[1],[(2,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[],[(3,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[1],[(4,3),(0,3),(0,1)]) ⟨1,2,4,[],[(5,3),(0,3),(0,1)],1⟩
.empty
.empty))))
(.node (1,[1,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,0],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[1],[(4,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[],[(5,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[1],[(4,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[],[(5,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[1],[(4,3),(0,3),(0,3)]) ⟨1,2,4,[],[(5,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[1],[(4,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[],[(5,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (1,[1,0],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,0],[(1,3),(0,3),(0,2)],1⟩
(.node (1,[1,0],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,0],[(1,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[1,0],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,0],[(1,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (1,[1,1],[(2,3),(0,2)]) ⟨1,2,4,[0,1],[(3,3),(0,2)],1⟩
(.node (1,[1,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,0],[(1,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[1,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,0],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[1,1],[(2,3),(0,1),(2,3),(0,3)]) ⟨1,2,4,[0,1],[(3,3),(0,1),(2,3),(0,3)],1⟩
.empty
.empty))
(.node (1,[1,1],[(2,3),(0,3),(0,2)]) ⟨1,2,4,[0,1],[(3,3),(0,3),(0,2)],1⟩
(.node (1,[1,1],[(2,3),(0,3),(0,1)]) ⟨1,2,4,[0,1],[(3,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[1,1],[(2,3),(0,3),(0,3)]) ⟨1,2,4,[0,1],[(3,3),(0,3),(0,3)],1⟩
.empty
.empty))))))))
(.node (2,[1,1],[(1,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[2,1],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[3,1],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[2,1],[(1,3),(0,3),(0,3)],1⟩
(.node (1,[2],[(3,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[1],[(4,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[1,3],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,3],[(1,3),(0,3),(0,3)],1⟩
(.node (1,[1,2],[(5,3),(0,3),(0,1)]) ⟨1,2,4,[0,2],[(6,3),(0,3),(0,1)],1⟩
(.node (1,[1,2],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,2],[(1,3),(0,3),(0,3)],1⟩
(.node (1,[1,2],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,2],[(1,3),(0,3),(0,1)],1⟩
(.node (1,[1,1],[(2,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,1],[(3,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[1,1],[(2,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,1],[(3,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (1,[1,2],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,2],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (1,[1,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,2],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[1,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,2],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[1,2],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,2],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (1,[1,2],[(5,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,2],[(6,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[1,2],[(5,3),(0,3),(0,3)]) ⟨1,2,4,[0,2],[(6,3),(0,3),(0,3)],1⟩
(.node (1,[1,2],[(5,3),(0,3),(0,2)]) ⟨1,2,4,[0,2],[(6,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[1,2],[(5,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,2],[(6,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (1,[1,3],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,3],[(1,3),(0,3),(0,1)],1⟩
(.node (1,[1,2],[(5,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,2],[(6,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[1,3],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,3],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (1,[2],[(1,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[1],[(2,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[2],[(1,3),(0,2)]) ⟨1,2,4,[1],[(2,3),(0,2)],1⟩
(.node (1,[1,3],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,3],[(1,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[1,3],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,3],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[1,3],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,3],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (1,[2],[(1,3),(0,1),(2,3),(0,3)]) ⟨1,2,4,[1],[(2,3),(0,1),(2,3),(0,3)],1⟩
.empty
.empty))
(.node (1,[2],[(1,3),(0,3),(0,2)]) ⟨1,2,4,[1],[(2,3),(0,3),(0,2)],1⟩
(.node (1,[2],[(1,3),(0,3),(0,1)]) ⟨1,2,4,[1],[(2,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[2],[(1,3),(0,3),(0,3)]) ⟨1,2,4,[1],[(2,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (1,[2],[(3,3),(0,3),(0,2)]) ⟨1,2,4,[1],[(4,3),(0,3),(0,2)],1⟩
(.node (1,[2],[(1,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[1],[(2,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[2],[(1,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[1],[(2,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[2],[(3,3),(0,3),(0,1)]) ⟨1,2,4,[1],[(4,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (1,[2],[(3,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[1],[(4,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[2],[(3,3),(0,3),(0,3)]) ⟨1,2,4,[1],[(4,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[2],[(3,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[1],[(4,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))))
(.node (1,[3],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[2],[(1,3),(0,3),(0,1)],1⟩
(.node (1,[2,2],[(4,3),(0,3),(0,1)]) ⟨1,2,4,[1,2],[(5,3),(0,3),(0,1)],1⟩
(.node (1,[2,1],[(1,3),(0,3),(0,3)]) ⟨1,2,4,[1,1],[(2,3),(0,3),(0,3)],1⟩
(.node (1,[2,1],[(1,3),(0,3),(0,1)]) ⟨1,2,4,[1,1],[(2,3),(0,3),(0,1)],1⟩
(.node (1,[2,1],[(1,3),(0,2)]) ⟨1,2,4,[1,1],[(2,3),(0,2)],1⟩
(.node (1,[2,1],[(1,3),(0,1),(2,3),(0,3)]) ⟨1,2,4,[1,1],[(2,3),(0,1),(2,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (1,[2,1],[(1,3),(0,3),(0,2)]) ⟨1,2,4,[1,1],[(2,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (1,[2,1],[(1,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[1,1],[(2,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[2,1],[(1,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[1,1],[(2,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[2,1],[(1,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[1,1],[(2,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (1,[2,2],[(4,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[1,2],[(5,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[2,2],[(4,3),(0,3),(0,3)]) ⟨1,2,4,[1,2],[(5,3),(0,3),(0,3)],1⟩
(.node (1,[2,2],[(4,3),(0,3),(0,2)]) ⟨1,2,4,[1,2],[(5,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[2,2],[(4,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[1,2],[(5,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (1,[3],[(0,3),(0,1),(2,3),(0,3)]) ⟨1,2,4,[2],[(1,3),(0,1),(2,3),(0,3)],1⟩
(.node (1,[2,2],[(4,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[1,2],[(5,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[3],[(0,3),(0,2)]) ⟨1,2,4,[2],[(1,3),(0,2)],1⟩
.empty
.empty))))
(.node (1,[3],[(2,3),(0,3),(0,3)]) ⟨1,2,4,[2],[(3,3),(0,3),(0,3)],1⟩
(.node (1,[3],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[2],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[3],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[2],[(1,3),(0,3),(0,3)],1⟩
(.node (1,[3],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[2],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[3],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[2],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (1,[3],[(2,3),(0,3),(0,1)]) ⟨1,2,4,[2],[(3,3),(0,3),(0,1)],1⟩
(.node (1,[3],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[2],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[3],[(2,3),(0,3),(0,2)]) ⟨1,2,4,[2],[(3,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (1,[3,1],[(0,3),(0,1),(2,3),(0,3)]) ⟨1,2,4,[2,1],[(1,3),(0,1),(2,3),(0,3)],1⟩
(.node (1,[3],[(2,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[2],[(3,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[3],[(2,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[2],[(3,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[3],[(2,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[2],[(3,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (1,[3,1],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[2,1],[(1,3),(0,3),(0,1)],1⟩
(.node (1,[3,1],[(0,3),(0,2)]) ⟨1,2,4,[2,1],[(1,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[3,1],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[2,1],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty))))))
(.node (1,[5,2],[(1,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[4,2],[(2,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[4,2],[(2,3),(0,3),(0,2)]) ⟨1,2,4,[3,2],[(3,3),(0,3),(0,2)],1⟩
(.node (1,[3,2],[(3,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[2,2],[(4,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[3,2],[(3,3),(0,3),(0,2)]) ⟨1,2,4,[2,2],[(4,3),(0,3),(0,2)],1⟩
(.node (1,[3,1],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[2,1],[(1,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[3,1],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[2,1],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[3,1],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[2,1],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (1,[3,2],[(3,3),(0,3),(0,1)]) ⟨1,2,4,[2,2],[(4,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (1,[3,2],[(3,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[2,2],[(4,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[3,2],[(3,3),(0,3),(0,3)]) ⟨1,2,4,[2,2],[(4,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[3,2],[(3,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[2,2],[(4,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (1,[4],[(1,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[3],[(2,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[4],[(1,3),(0,3),(0,2)]) ⟨1,2,4,[3],[(2,3),(0,3),(0,2)],1⟩
(.node (1,[4],[(1,3),(0,3),(0,1)]) ⟨1,2,4,[3],[(2,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[4],[(1,3),(0,3),(0,3)]) ⟨1,2,4,[3],[(2,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (1,[4],[(1,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[3],[(2,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[4],[(1,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[3],[(2,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[4,2],[(2,3),(0,3),(0,1)]) ⟨1,2,4,[3,2],[(3,3),(0,3),(0,1)],1⟩
.empty
.empty))))
(.node (1,[5],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[4],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[4,2],[(2,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[3,2],[(3,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[4,2],[(2,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[3,2],[(3,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[4,2],[(2,3),(0,3),(0,3)]) ⟨1,2,4,[3,2],[(3,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[4,2],[(2,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[3,2],[(3,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (1,[5],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[4],[(1,3),(0,3),(0,2)],1⟩
(.node (1,[5],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[4],[(1,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (1,[5],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[4],[(1,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (1,[5,2],[(1,3),(0,3),(0,2)]) ⟨1,2,4,[4,2],[(2,3),(0,3),(0,2)],1⟩
(.node (1,[5],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[4],[(1,3),(0,3),(0,3),(0,3)],1⟩
(.node (1,[5],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[4],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (1,[5,2],[(1,3),(0,3),(0,1)]) ⟨1,2,4,[4,2],[(2,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (1,[5,2],[(1,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[4,2],[(2,3),(0,3),(0,3),(0,1)],1⟩
(.node (1,[5,2],[(1,3),(0,3),(0,3)]) ⟨1,2,4,[4,2],[(2,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (1,[5,2],[(1,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[4,2],[(2,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))))
(.node (2,[1],[(3,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[2],[(2,3),(0,3),(0,3),(0,3)],1⟩
(.node (2,[1],[(1,3),(0,1),(1,3),(0,3)]) ⟨4,2,4,[2],[(0,3),(0,1),(1,3),(0,3)],1⟩
(.node (1,[6,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[5,2],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (1,[6,2],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[5,2],[(1,3),(0,3),(0,3)],1⟩
(.node (1,[6,2],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[5,2],[(1,3),(0,3),(0,2)],1⟩
(.node (1,[6,2],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[5,2],[(1,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (1,[6,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[5,2],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (2,[1],[]) ⟨4,2,4,[2],[],1⟩
(.node (1,[6,2],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[5,2],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (2,[1],[(1,3),(0,1)]) ⟨4,2,4,[2],[(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (2,[1],[(3,3),(0,3),(0,2)]) ⟨4,2,4,[2],[(2,3),(0,3),(0,2)],1⟩
(.node (2,[1],[(3,3),(0,2)]) ⟨4,2,4,[2],[(2,3),(0,2)],1⟩
(.node (2,[1],[(3,3),(0,1),(2,3),(0,3)]) ⟨4,2,4,[2],[(2,3),(0,1),(2,3),(0,3)],1⟩
.empty
.empty)
(.node (2,[1],[(3,3),(0,3),(0,1)]) ⟨4,2,4,[2],[(2,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (2,[1],[(3,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[2],[(2,3),(0,3),(0,3),(0,1)],1⟩
(.node (2,[1],[(3,3),(0,3),(0,3)]) ⟨4,2,4,[2],[(2,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (2,[1],[(3,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[2],[(2,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (2,[1,0],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[2,0],[(0,3),(0,3),(0,1)],1⟩
(.node (2,[1],[(5,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[2],[(4,3),(0,3),(0,3),(0,1)],1⟩
(.node (2,[1],[(5,3),(0,3),(0,2)]) ⟨4,2,4,[2],[(4,3),(0,3),(0,2)],1⟩
(.node (2,[1],[(5,3),(0,3),(0,1)]) ⟨4,2,4,[2],[(4,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (2,[1],[(5,3),(0,3),(0,3)]) ⟨4,2,4,[2],[(4,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (2,[1],[(5,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[2],[(4,3),(0,3),(0,3),(0,3)],1⟩
(.node (2,[1],[(5,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[2],[(4,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (2,[1,0],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[2,0],[(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (2,[1,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[2,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (2,[1,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[2,0],[(0,3),(0,3),(0,3)],1⟩
(.node (2,[1,0],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[2,0],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (2,[1,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[2,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (2,[1,1],[(1,3),(0,3),(0,2)]) ⟨4,2,4,[2,1],[(0,3),(0,3),(0,2)],1⟩
(.node (2,[1,1],[(1,3),(0,3),(0,1)]) ⟨4,2,4,[2,1],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (2,[1,1],[(1,3),(0,3),(0,3)]) ⟨4,2,4,[2,1],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))))))
(.node (2,[6,2],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[7,2],[(0,3),(0,3)],1⟩
(.node (2,[3],[(1,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[4],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (2,[2,2],[(3,3),(0,3),(0,1)]) ⟨4,2,4,[3,2],[(2,3),(0,3),(0,1)],1⟩
(.node (2,[1,3],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[2,3],[(0,3),(0,3)],1⟩
(.node (2,[1,2],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[2,2],[(0,3),(0,3),(0,2)],1⟩
(.node (2,[1,2],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[2,2],[(0,3),(0,3)],1⟩
(.node (2,[1,1],[(1,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[2,1],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (2,[1,1],[(1,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[2,1],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (2,[1,2],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[2,2],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (2,[1,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[2,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (2,[1,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[2,2],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (2,[1,2],[(0,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[2,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (2,[1,3],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[2,3],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (2,[1,3],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[2,3],[(0,3),(0,3),(0,2)],1⟩
(.node (2,[1,3],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[2,3],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (2,[1,3],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[2,3],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (2,[2,2],[(3,3),(0,1),(2,3),(0,3)]) ⟨4,2,4,[3,2],[(2,3),(0,1),(2,3),(0,3)],1⟩
(.node (2,[1,3],[(0,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[2,3],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (2,[2,2],[(3,3),(0,2)]) ⟨4,2,4,[3,2],[(2,3),(0,2)],1⟩
.empty
.empty))))
(.node (2,[3],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[4],[(0,3),(0,3),(0,2)],1⟩
(.node (2,[2,2],[(3,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[3,2],[(2,3),(0,3),(0,3),(0,3)],1⟩
(.node (2,[2,2],[(3,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[3,2],[(2,3),(0,3),(0,3),(0,1)],1⟩
(.node (2,[2,2],[(3,3),(0,3),(0,3)]) ⟨4,2,4,[3,2],[(2,3),(0,3),(0,3)],1⟩
(.node (2,[2,2],[(3,3),(0,3),(0,2)]) ⟨4,2,4,[3,2],[(2,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (2,[2,2],[(3,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[3,2],[(2,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (2,[3],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[4],[(0,3),(0,3)],1⟩
(.node (2,[3],[(0,3),(0,2)]) ⟨5,2,4,[4],[(0,3),(0,1)],1⟩
.empty
.empty)
(.node (2,[3],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[4],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (2,[3],[(1,3),(0,3),(0,1)]) ⟨4,2,4,[4],[(0,3),(0,3),(0,1)],1⟩
(.node (2,[3],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[4],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (2,[3],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[4],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (2,[3],[(0,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[4],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (2,[3],[(1,3),(0,3),(0,3)]) ⟨4,2,4,[4],[(0,3),(0,3),(0,3)],1⟩
(.node (2,[3],[(1,3),(0,3),(0,2)]) ⟨4,2,4,[4],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (2,[3],[(1,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[4],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))))
(.node (2,[3,1],[(6,3),(0,3),(0,3)]) ⟨4,2,4,[4,1],[(5,3),(0,3),(0,3)],1⟩
(.node (2,[3,1],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[4,1],[(0,3),(0,3)],1⟩
(.node (2,[3],[(6,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[4],[(5,3),(0,3),(0,3),(0,1)],1⟩
(.node (2,[3],[(6,3),(0,3),(0,2)]) ⟨4,2,4,[4],[(5,3),(0,3),(0,2)],1⟩
(.node (2,[3],[(6,3),(0,3),(0,1)]) ⟨4,2,4,[4],[(5,3),(0,3),(0,1)],1⟩
(.node (2,[3],[(1,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[4],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (2,[3],[(6,3),(0,3),(0,3)]) ⟨4,2,4,[4],[(5,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (2,[3],[(6,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[4],[(5,3),(0,3),(0,3),(0,3)],1⟩
(.node (2,[3],[(6,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[4],[(5,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (2,[3,1],[(0,3),(0,2)]) ⟨5,2,4,[4,1],[(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (2,[3,1],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[4,1],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (2,[3,1],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[4,1],[(0,3),(0,3),(0,2)],1⟩
(.node (2,[3,1],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[4,1],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (2,[3,1],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[4,1],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (2,[3,1],[(6,3),(0,3),(0,1)]) ⟨4,2,4,[4,1],[(5,3),(0,3),(0,1)],1⟩
(.node (2,[3,1],[(0,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[4,1],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (2,[3,1],[(6,3),(0,3),(0,2)]) ⟨4,2,4,[4,1],[(5,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (2,[4,2],[(1,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[5,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (2,[4,2],[(1,3),(0,3),(0,1)]) ⟨4,2,4,[5,2],[(0,3),(0,3),(0,1)],1⟩
(.node (2,[3,1],[(6,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[4,1],[(5,3),(0,3),(0,3),(0,2)],1⟩
(.node (2,[3,1],[(6,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[4,1],[(5,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (2,[3,1],[(6,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[4,1],[(5,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (2,[4,2],[(1,3),(0,3),(0,3)]) ⟨4,2,4,[5,2],[(0,3),(0,3),(0,3)],1⟩
(.node (2,[4,2],[(1,3),(0,3),(0,2)]) ⟨4,2,4,[5,2],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (2,[4,2],[(1,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[5,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (2,[5],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[6],[(0,3),(0,3),(0,2)],1⟩
(.node (2,[5],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[6],[(0,3),(0,3)],1⟩
(.node (2,[4,2],[(1,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[5,2],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (2,[5],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[6],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (2,[5],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[6],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (2,[5],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[6],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (2,[5],[(0,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[6],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))))))
(.node (3,[2,0],[(0,3),(0,2)]) ⟨7,2,4,[1,0],[(1,3),(0,2)],1⟩
(.node (3,[1,1],[(0,2)]) ⟨7,2,4,[0,1],[(1,2)],1⟩
(.node (3,[1,0],[(0,3),(0,1)]) ⟨7,2,4,[0,0],[(1,3),(0,1)],1⟩
(.node (2,[6,2],[(0,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[7,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (2,[6,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[7,2],[(0,3),(0,3),(0,3)],1⟩
(.node (2,[6,2],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[7,2],[(0,3),(0,3),(0,2)],1⟩
(.node (2,[6,2],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[7,2],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (2,[6,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[7,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (3,[1,0],[(0,2)]) ⟨7,2,4,[0,0],[(1,2)],1⟩
(.node (3,[1,0],[(0,1)]) ⟨7,2,4,[0,0],[(1,1)],1⟩
.empty
.empty)
(.node (3,[1,0],[(0,3)]) ⟨7,2,4,[0,0],[(1,3)],1⟩
.empty
.empty)))
(.node (3,[1,0],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,0],[(1,3),(0,3),(0,2)],1⟩
(.node (3,[1,0],[(0,3),(0,3)]) ⟨7,2,4,[0,0],[(1,3),(0,3)],1⟩
(.node (3,[1,0],[(0,3),(0,2)]) ⟨7,2,4,[0,0],[(1,3),(0,2)],1⟩
.empty
.empty)
(.node (3,[1,0],[(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,0],[(1,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (3,[1,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,0],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (3,[1,0],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,0],[(1,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (3,[1,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,0],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (3,[1,1],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,1],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (3,[1,1],[(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,1],[(1,3),(0,3),(0,1)],1⟩
(.node (3,[1,1],[(0,3),(0,2)]) ⟨7,2,4,[0,1],[(1,3),(0,2)],1⟩
(.node (3,[1,1],[(0,3),(0,1)]) ⟨7,2,4,[0,1],[(1,3),(0,1)],1⟩
.empty
.empty)
(.node (3,[1,1],[(0,3),(0,3)]) ⟨7,2,4,[0,1],[(1,3),(0,3)],1⟩
.empty
.empty))
(.node (3,[1,1],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,1],[(1,3),(0,3),(0,3)],1⟩
(.node (3,[1,1],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,1],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (3,[1,1],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,1],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (3,[1,2],[(0,1),(1,3),(0,3),(0,3)]) ⟨7,2,4,[0,2],[(1,1),(1,3),(0,3),(0,3)],1⟩
(.node (3,[1,2],[(0,1),(1,3),(0,3),(0,1)]) ⟨7,2,4,[0,2],[(1,1),(1,3),(0,3),(0,1)],1⟩
(.node (3,[1,2],[(0,1)]) ⟨7,2,4,[0,2],[(1,1)],1⟩
.empty
.empty)
(.node (3,[1,2],[(0,1),(1,3),(0,3),(0,2)]) ⟨7,2,4,[0,2],[(1,1),(1,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (3,[1,4],[(0,1),(2,3),(0,3),(0,2)]) ⟨7,2,4,[0,4],[(1,1),(2,3),(0,3),(0,2)],1⟩
(.node (3,[1,4],[(0,1),(2,3),(0,3),(0,1)]) ⟨7,2,4,[0,4],[(1,1),(2,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (3,[1,4],[(0,1),(2,3),(0,3),(0,3)]) ⟨7,2,4,[0,4],[(1,1),(2,3),(0,3),(0,3)],1⟩
.empty
.empty)))))
(.node (3,[2,4],[(0,3),(0,3),(0,1)]) ⟨7,2,4,[1,4],[(1,3),(0,3),(0,1)],1⟩
(.node (3,[2,2],[(0,3),(0,3)]) ⟨7,2,4,[1,2],[(1,3),(0,3)],1⟩
(.node (3,[2,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[1,0],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (3,[2,0],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[1,0],[(1,3),(0,3),(0,2)],1⟩
(.node (3,[2,0],[(0,3),(0,3),(0,1)]) ⟨7,2,4,[1,0],[(1,3),(0,3),(0,1)],1⟩
(.node (3,[2,0],[(0,3),(0,3)]) ⟨7,2,4,[1,0],[(1,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (3,[2,0],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[1,0],[(1,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (3,[2,2],[(0,3)]) ⟨7,2,4,[1,2],[(1,3)],1⟩
(.node (3,[2,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[1,0],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (3,[2,2],[(0,3),(0,2)]) ⟨7,2,4,[1,2],[(1,3),(0,2)],1⟩
.empty
.empty)))
(.node (3,[2,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[1,2],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (3,[2,2],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[1,2],[(1,3),(0,3),(0,2)],1⟩
(.node (3,[2,2],[(0,3),(0,3),(0,1)]) ⟨7,2,4,[1,2],[(1,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (3,[2,2],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[1,2],[(1,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (3,[2,4],[(0,3),(0,2)]) ⟨7,2,4,[1,4],[(1,3),(0,2)],1⟩
(.node (3,[2,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[1,2],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (3,[2,4],[(0,3),(0,3)]) ⟨7,2,4,[1,4],[(1,3),(0,3)],1⟩
.empty
.empty))))
(.node (3,[2,5],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[1,5],[(1,3),(0,3),(0,2)],1⟩
(.node (3,[2,4],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[1,4],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (3,[2,4],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[1,4],[(1,3),(0,3),(0,3)],1⟩
(.node (3,[2,4],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[1,4],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (3,[2,4],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[1,4],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (3,[2,5],[(0,3),(0,3)]) ⟨7,2,4,[1,5],[(1,3),(0,3)],1⟩
(.node (3,[2,5],[(0,3),(0,2)]) ⟨7,2,4,[1,5],[(1,3),(0,2)],1⟩
.empty
.empty)
(.node (3,[2,5],[(0,3),(0,3),(0,1)]) ⟨7,2,4,[1,5],[(1,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (3,[3],[(0,2)]) ⟨7,2,4,[2],[(1,2)],1⟩
(.node (3,[2,5],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[1,5],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (3,[2,5],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[1,5],[(1,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (3,[2,5],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[1,5],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (3,[3],[(0,2),(1,3),(0,3),(0,2)]) ⟨7,2,4,[2],[(1,2),(1,3),(0,3),(0,2)],1⟩
(.node (3,[3],[(0,2),(1,3),(0,3),(0,1)]) ⟨7,2,4,[2],[(1,2),(1,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (3,[3],[(0,2),(1,3),(0,3),(0,3)]) ⟨7,2,4,[2],[(1,2),(1,3),(0,3),(0,3)],1⟩
.empty
.empty)))))))))
(.node (7,[0,0],[(3,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[1,0],[(2,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[1,2],[(0,3),(0,3)]) ⟨1,2,4,[0,2],[(0,3),(0,3),(0,1)],1⟩
(.node (4,[4],[(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,4],[(0,3),(0,3)],1⟩
(.node (4,[0,4],[(0,1),(3,3),(0,3),(0,2)]) ⟨7,2,4,[0,0,4],[(3,3),(0,3),(0,2)],1⟩
(.node (4,[0,2],[(0,1),(2,3),(0,3),(0,2)]) ⟨7,2,4,[0,0,2],[(2,3),(0,3),(0,2)],1⟩
(.node (4,[0,0],[(0,1),(1,3),(0,3),(0,3)]) ⟨7,2,4,[0,0,0],[(1,3),(0,3),(0,3)],1⟩
(.node (3,[5,1],[(0,2),(2,3),(0,3),(0,3)]) ⟨7,2,4,[4,1],[(1,2),(2,3),(0,3),(0,3)],1⟩
(.node (3,[5,1],[(0,2),(2,3),(0,3),(0,1)]) ⟨7,2,4,[4,1],[(1,2),(2,3),(0,3),(0,1)],1⟩
(.node (3,[5],[(0,2),(2,3),(0,3),(0,3)]) ⟨7,2,4,[4],[(1,2),(2,3),(0,3),(0,3)],1⟩
(.node (3,[5],[(0,2),(2,3),(0,3),(0,2)]) ⟨7,2,4,[4],[(1,2),(2,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (3,[5,1],[(0,2),(2,3),(0,3),(0,2)]) ⟨7,2,4,[4,1],[(1,2),(2,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (4,[0,0],[(0,1),(1,3),(0,3),(0,1)]) ⟨7,2,4,[0,0,0],[(1,3),(0,3),(0,1)],1⟩
(.node (4,[0,0],[(0,1)]) ⟨7,2,4,[0,0,0],[],1⟩
.empty
.empty)
(.node (4,[0,0],[(0,1),(1,3),(0,3),(0,2)]) ⟨7,2,4,[0,0,0],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (4,[0,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,0,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (4,[0,0],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,0,0],[(0,3),(0,3),(0,2)],1⟩
(.node (4,[0,0],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,0,0],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (4,[0,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,0,0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (4,[0,2],[(0,1)]) ⟨7,2,4,[0,0,2],[],1⟩
(.node (4,[0,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,0,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (4,[0,2],[(0,1),(2,3),(0,3),(0,1)]) ⟨7,2,4,[0,0,2],[(2,3),(0,3),(0,1)],1⟩
.empty
.empty))))
(.node (4,[0,3],[(0,3),(0,2),(2,3),(0,3)]) ⟨7,2,4,[0,0,3],[(0,3),(0,1),(2,3),(0,3)],1⟩
(.node (4,[0,2],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,0,2],[(0,3),(0,3),(0,2)],1⟩
(.node (4,[0,2],[(0,3),(0,3)]) ⟨7,2,4,[0,0,2],[(0,3),(0,2)],1⟩
(.node (4,[0,2],[(0,3),(0,2),(2,3),(0,3)]) ⟨7,2,4,[0,0,2],[(0,3),(0,1),(2,3),(0,3)],1⟩
(.node (4,[0,2],[(0,1),(2,3),(0,3),(0,3)]) ⟨7,2,4,[0,0,2],[(2,3),(0,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (4,[0,2],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,0,2],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (4,[0,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,0,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (4,[0,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,0,2],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (4,[0,2],[(0,3),(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,0,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (4,[0,3],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,0,3],[(0,3),(0,3),(0,3)],1⟩
(.node (4,[0,3],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,0,3],[(0,3),(0,3),(0,1)],1⟩
(.node (4,[0,3],[(0,3),(0,3)]) ⟨7,2,4,[0,0,3],[(0,3),(0,2)],1⟩
.empty
.empty)
(.node (4,[0,3],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,0,3],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (4,[0,3],[(0,3),(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,0,3],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (4,[0,3],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,0,3],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (4,[0,4],[(0,1),(3,3),(0,3),(0,1)]) ⟨7,2,4,[0,0,4],[(3,3),(0,3),(0,1)],1⟩
.empty
.empty)))))
(.node (4,[2],[(4,3),(0,3),(0,3),(0,2)]) ⟨6,2,4,[0,2],[(3,3),(0,3),(0,3),(0,2)],1⟩
(.node (4,[2],[(2,3),(0,3),(0,3)]) ⟨6,2,4,[0,2],[(1,3),(0,3),(0,3)],1⟩
(.node (4,[2],[(2,3),(0,1),(2,3),(0,3)]) ⟨6,2,4,[0,2],[(1,3),(0,1),(2,3),(0,3)],1⟩
(.node (4,[2],[(0,3),(0,1)]) ⟨7,2,4,[0,2],[(0,3)],1⟩
(.node (4,[2],[]) ⟨6,2,4,[0,2],[],1⟩
(.node (4,[0,4],[(0,1),(3,3),(0,3),(0,3)]) ⟨7,2,4,[0,0,4],[(3,3),(0,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (4,[2],[(0,3),(0,1),(1,3),(0,3)]) ⟨7,2,4,[0,2],[(0,3),(1,3),(0,3)],1⟩
.empty
.empty))
(.node (4,[2],[(2,3),(0,3),(0,1)]) ⟨6,2,4,[0,2],[(1,3),(0,3),(0,1)],1⟩
(.node (4,[2],[(2,3),(0,2)]) ⟨6,2,4,[0,2],[(1,3),(0,2)],1⟩
.empty
.empty)
(.node (4,[2],[(2,3),(0,3),(0,2)]) ⟨6,2,4,[0,2],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (4,[2],[(4,3),(0,3),(0,1)]) ⟨6,2,4,[0,2],[(3,3),(0,3),(0,1)],1⟩
(.node (4,[2],[(2,3),(0,3),(0,3),(0,2)]) ⟨6,2,4,[0,2],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (4,[2],[(2,3),(0,3),(0,3),(0,1)]) ⟨6,2,4,[0,2],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (4,[2],[(2,3),(0,3),(0,3),(0,3)]) ⟨6,2,4,[0,2],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (4,[2],[(4,3),(0,3),(0,3)]) ⟨6,2,4,[0,2],[(3,3),(0,3),(0,3)],1⟩
(.node (4,[2],[(4,3),(0,3),(0,2)]) ⟨6,2,4,[0,2],[(3,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (4,[2],[(4,3),(0,3),(0,3),(0,1)]) ⟨6,2,4,[0,2],[(3,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))))
(.node (4,[3,2],[(2,3),(0,1),(2,3),(0,3)]) ⟨6,2,4,[0,3,2],[(1,3),(0,1),(2,3),(0,3)],1⟩
(.node (4,[2,1],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,2,1],[(0,3),(0,3),(0,2)],1⟩
(.node (4,[2,1],[(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,2,1],[(0,3),(0,3)],1⟩
(.node (4,[2],[(4,3),(0,3),(0,3),(0,3)]) ⟨6,2,4,[0,2],[(3,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (4,[2,1],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,2,1],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (4,[2,1],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,2,1],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (4,[2,1],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,2,1],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (4,[2,1],[(0,3),(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,2,1],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (4,[3,2],[(2,3),(0,3),(0,3)]) ⟨6,2,4,[0,3,2],[(1,3),(0,3),(0,3)],1⟩
(.node (4,[3,2],[(2,3),(0,3),(0,1)]) ⟨6,2,4,[0,3,2],[(1,3),(0,3),(0,1)],1⟩
(.node (4,[3,2],[(2,3),(0,2)]) ⟨6,2,4,[0,3,2],[(1,3),(0,2)],1⟩
.empty
.empty)
(.node (4,[3,2],[(2,3),(0,3),(0,2)]) ⟨6,2,4,[0,3,2],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (4,[3,2],[(2,3),(0,3),(0,3),(0,2)]) ⟨6,2,4,[0,3,2],[(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (4,[3,2],[(2,3),(0,3),(0,3),(0,1)]) ⟨6,2,4,[0,3,2],[(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (4,[3,2],[(2,3),(0,3),(0,3),(0,3)]) ⟨6,2,4,[0,3,2],[(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))))))
(.node (5,[0,0],[(0,3),(0,1)]) ⟨0,2,4,[0],[(0,3),(0,2)],1⟩
(.node (4,[4,1],[(5,3),(0,3),(0,3),(0,3)]) ⟨6,2,4,[0,4,1],[(4,3),(0,3),(0,3),(0,3)],1⟩
(.node (4,[4],[(5,3),(0,3),(0,3),(0,1)]) ⟨6,2,4,[0,4],[(4,3),(0,3),(0,3),(0,1)],1⟩
(.node (4,[4],[(0,3),(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,4],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (4,[4],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,4],[(0,3),(0,3),(0,3)],1⟩
(.node (4,[4],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,4],[(0,3),(0,3),(0,2)],1⟩
(.node (4,[4],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,4],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (4,[4],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,4],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (4,[4],[(5,3),(0,3),(0,2)]) ⟨6,2,4,[0,4],[(4,3),(0,3),(0,2)],1⟩
(.node (4,[4],[(5,3),(0,3),(0,1)]) ⟨6,2,4,[0,4],[(4,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (4,[4],[(5,3),(0,3),(0,3)]) ⟨6,2,4,[0,4],[(4,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (4,[4,1],[(5,3),(0,3),(0,2)]) ⟨6,2,4,[0,4,1],[(4,3),(0,3),(0,2)],1⟩
(.node (4,[4],[(5,3),(0,3),(0,3),(0,3)]) ⟨6,2,4,[0,4],[(4,3),(0,3),(0,3),(0,3)],1⟩
(.node (4,[4],[(5,3),(0,3),(0,3),(0,2)]) ⟨6,2,4,[0,4],[(4,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (4,[4,1],[(5,3),(0,3),(0,1)]) ⟨6,2,4,[0,4,1],[(4,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (4,[4,1],[(5,3),(0,3),(0,3),(0,1)]) ⟨6,2,4,[0,4,1],[(4,3),(0,3),(0,3),(0,1)],1⟩
(.node (4,[4,1],[(5,3),(0,3),(0,3)]) ⟨6,2,4,[0,4,1],[(4,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (4,[4,1],[(5,3),(0,3),(0,3),(0,2)]) ⟨6,2,4,[0,4,1],[(4,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (5,[0,0],[(0,1),(1,3),(0,3),(0,1)]) ⟨0,2,4,[0],[(0,2),(1,3),(0,3),(0,1)],1⟩
(.node (4,[5,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,5,2],[(0,3),(0,3),(0,3)],1⟩
(.node (4,[5,2],[(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,5,2],[(0,3),(0,3),(0,1)],1⟩
(.node (4,[5,2],[(0,3),(0,3),(0,1)]) ⟨7,2,4,[0,5,2],[(0,3),(0,3)],1⟩
.empty
.empty)
(.node (4,[5,2],[(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,5,2],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (4,[5,2],[(0,3),(0,3),(0,3),(0,3)]) ⟨7,2,4,[0,5,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (4,[5,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨7,2,4,[0,5,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[0,0],[(0,1)]) ⟨0,2,4,[0],[(0,2)],1⟩
.empty
.empty)))
(.node (5,[0,0],[(0,1),(2,3),(0,3),(0,2)]) ⟨0,2,4,[0],[(0,2),(2,3),(0,3),(0,2)],1⟩
(.node (5,[0,0],[(0,1),(1,3),(0,3),(0,3)]) ⟨0,2,4,[0],[(0,2),(1,3),(0,3),(0,3)],1⟩
(.node (5,[0,0],[(0,1),(1,3),(0,3),(0,2)]) ⟨0,2,4,[0],[(0,2),(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (5,[0,0],[(0,1),(2,3),(0,3),(0,1)]) ⟨0,2,4,[0],[(0,2),(2,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (5,[0,0],[(0,2)]) ⟨0,2,4,[0],[(0,3)],1⟩
(.node (5,[0,0],[(0,1),(2,3),(0,3),(0,3)]) ⟨0,2,4,[0],[(0,2),(2,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (5,[0,0],[(0,3)]) ⟨0,2,4,[0],[(0,3),(0,1)],1⟩
.empty
.empty)))))
(.node (5,[0,1],[(0,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[1],[(0,3),(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[0,1],[(0,3)]) ⟨0,2,4,[1],[(0,3),(0,1)],1⟩
(.node (5,[0,0],[(0,3),(0,3),(0,3)]) ⟨0,2,4,[0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[0,0],[(0,3),(0,3),(0,1)]) ⟨0,2,4,[0],[(0,3),(0,3),(0,2)],1⟩
(.node (5,[0,0],[(0,3),(0,3)]) ⟨0,2,4,[0],[(0,3),(0,3),(0,1)],1⟩
(.node (5,[0,0],[(0,3),(0,2)]) ⟨0,2,4,[0],[(0,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (5,[0,0],[(0,3),(0,3),(0,2)]) ⟨0,2,4,[0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (5,[0,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[0],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (5,[0,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[0],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (5,[0,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨0,2,4,[0],[(0,3),(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (5,[0,1],[(0,3),(0,3),(0,2)]) ⟨0,2,4,[1],[(0,3),(0,3),(0,3)],1⟩
(.node (5,[0,1],[(0,3),(0,3)]) ⟨0,2,4,[1],[(0,3),(0,3),(0,1)],1⟩
(.node (5,[0,1],[(0,3),(0,2)]) ⟨0,2,4,[1],[(0,3),(0,3)],1⟩
.empty
.empty)
(.node (5,[0,1],[(0,3),(0,3),(0,1)]) ⟨0,2,4,[1],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (5,[0,1],[(0,3),(0,3),(0,3),(0,1)]) ⟨0,2,4,[1],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (5,[0,1],[(0,3),(0,3),(0,3)]) ⟨0,2,4,[1],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[0,1],[(0,3),(0,3),(0,3),(0,2)]) ⟨0,2,4,[1],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))))
(.node (5,[1,0],[(0,3),(0,3)]) ⟨1,2,4,[0,0],[(0,3),(0,3),(0,1)],1⟩
(.node (5,[0,2],[(0,2),(1,3),(0,3),(0,3)]) ⟨0,2,4,[2],[(0,3),(1,3),(0,3),(0,3)],1⟩
(.node (5,[0,2],[(0,2),(1,3),(0,3),(0,1)]) ⟨0,2,4,[2],[(0,3),(1,3),(0,3),(0,1)],1⟩
(.node (5,[0,2],[(0,2)]) ⟨0,2,4,[2],[(0,3)],1⟩
.empty
.empty)
(.node (5,[0,2],[(0,2),(1,3),(0,3),(0,2)]) ⟨0,2,4,[2],[(0,3),(1,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (5,[0,4],[(0,2),(2,3),(0,3),(0,2)]) ⟨0,2,4,[4],[(0,3),(2,3),(0,3),(0,2)],1⟩
(.node (5,[0,4],[(0,2),(2,3),(0,3),(0,1)]) ⟨0,2,4,[4],[(0,3),(2,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[0,4],[(0,2),(2,3),(0,3),(0,3)]) ⟨0,2,4,[4],[(0,3),(2,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (5,[1,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (5,[1,0],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,0],[(0,3),(0,3),(0,3)],1⟩
(.node (5,[1,0],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,0],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (5,[1,0],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (5,[1,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[1,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,0],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (5,[1,2],[(0,3),(0,1)]) ⟨1,2,4,[0,2],[(0,3),(0,2)],1⟩
.empty
.empty)))))))
(.node (5,[6],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[5],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (5,[2,2],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[1,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[1,5],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,5],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[1,4],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,4],[(0,3),(0,3),(0,3)],1⟩
(.node (5,[1,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,2],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (5,[1,2],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[1,2],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,2],[(0,3),(0,3),(0,3)],1⟩
(.node (5,[1,2],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,2],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (5,[1,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (5,[1,4],[(0,3),(0,3)]) ⟨1,2,4,[0,4],[(0,3),(0,3),(0,1)],1⟩
(.node (5,[1,2],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,2],[(0,3),(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[1,4],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,4],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (5,[1,4],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,4],[(0,3),(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[1,4],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,4],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (5,[1,4],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,4],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[1,4],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,4],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (5,[1,5],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,5],[(0,3),(0,3),(0,2)],1⟩
(.node (5,[1,5],[(0,3),(0,3)]) ⟨1,2,4,[0,5],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[1,5],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,5],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))))
(.node (5,[2,0],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[1,0],[(0,3),(0,3),(0,2)],1⟩
(.node (5,[2],[(0,3),(1,3),(0,3),(0,1)]) ⟨1,2,4,[1],[(0,3),(0,1),(1,3),(0,3),(0,1)],1⟩
(.node (5,[1,5],[(0,3),(0,3),(0,3),(0,3)]) ⟨1,2,4,[0,5],[(0,3),(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[1,5],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[0,5],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (5,[1,5],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[0,5],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (5,[2],[(0,3)]) ⟨1,2,4,[1],[(0,3),(0,1)],1⟩
.empty
.empty))
(.node (5,[2],[(0,3),(1,3),(0,3),(0,3)]) ⟨1,2,4,[1],[(0,3),(0,1),(1,3),(0,3),(0,3)],1⟩
(.node (5,[2],[(0,3),(1,3),(0,3),(0,2)]) ⟨1,2,4,[1],[(0,3),(0,1),(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (5,[2,0],[(0,3),(0,3)]) ⟨1,2,4,[1,0],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (5,[2,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[1,0],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (5,[2,0],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[1,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[2,0],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[1,0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (5,[2,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[1,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (5,[2,2],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[1,2],[(0,3),(0,3),(0,2)],1⟩
(.node (5,[2,2],[(0,3),(0,3)]) ⟨1,2,4,[1,2],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[2,2],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[1,2],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))))
(.node (5,[4],[(0,3),(2,3),(0,3),(0,2)]) ⟨1,2,4,[3],[(0,3),(0,1),(2,3),(0,3),(0,2)],1⟩
(.node (5,[4],[(0,3),(0,1)]) ⟨1,2,4,[3],[(0,3),(0,2)],1⟩
(.node (5,[2,3],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[1,3],[(0,3),(0,3),(0,3)],1⟩
(.node (5,[2,3],[(0,3),(0,3)]) ⟨1,2,4,[1,3],[(0,3),(0,3),(0,1)],1⟩
(.node (5,[2,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[1,2],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (5,[2,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[1,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (5,[2,3],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[1,3],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (5,[2,3],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[1,3],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (5,[2,3],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[1,3],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[2,3],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[1,3],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (5,[4],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[3],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[4],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[3],[(0,3),(0,3),(0,2)],1⟩
(.node (5,[4],[(0,3),(0,3)]) ⟨1,2,4,[3],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[4],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[3],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (5,[4],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[3],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (5,[4],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[3],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (5,[4],[(0,3),(2,3),(0,3),(0,1)]) ⟨1,2,4,[3],[(0,3),(0,1),(2,3),(0,3),(0,1)],1⟩
.empty
.empty))))
(.node (5,[4,1],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[3,1],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (5,[4,1],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[3,1],[(0,3),(0,3),(0,2)],1⟩
(.node (5,[4,1],[(0,3),(0,1)]) ⟨1,2,4,[3,1],[(0,3),(0,2)],1⟩
(.node (5,[4],[(0,3),(2,3),(0,3),(0,3)]) ⟨1,2,4,[3],[(0,3),(0,1),(2,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (5,[4,1],[(0,3),(0,3)]) ⟨1,2,4,[3,1],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (5,[4,1],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[3,1],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[4,1],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[3,1],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (5,[4,1],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[3,1],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (5,[6],[(0,3),(0,3)]) ⟨1,2,4,[5],[(0,3),(0,3),(0,1)],1⟩
(.node (5,[4,1],[(0,3),(2,3),(0,3),(0,2)]) ⟨1,2,4,[3,1],[(0,3),(0,1),(2,3),(0,3),(0,2)],1⟩
(.node (5,[4,1],[(0,3),(2,3),(0,3),(0,1)]) ⟨1,2,4,[3,1],[(0,3),(0,1),(2,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (5,[4,1],[(0,3),(2,3),(0,3),(0,3)]) ⟨1,2,4,[3,1],[(0,3),(0,1),(2,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (5,[6],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[5],[(0,3),(0,3),(0,3)],1⟩
(.node (5,[6],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[5],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (5,[6],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[5],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))))))
(.node (6,[0,4],[(4,3),(0,3),(0,3)]) ⟨8,2,4,[0,0,4],[(3,3),(0,3),(0,3)],1⟩
(.node (6,[0,2],[(3,3),(0,3),(0,1)]) ⟨8,2,4,[0,0,2],[(2,3),(0,3),(0,1)],1⟩
(.node (6,[0,2],[(1,3),(0,1),(2,3),(0,3)]) ⟨8,2,4,[0,0,2],[(0,3),(0,1),(2,3),(0,3)],1⟩
(.node (5,[7,2],[(0,3),(0,3),(0,3)]) ⟨1,2,4,[6,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (5,[7,2],[(0,3),(0,3),(0,1)]) ⟨1,2,4,[6,2],[(0,3),(0,3),(0,2)],1⟩
(.node (5,[7,2],[(0,3),(0,3)]) ⟨1,2,4,[6,2],[(0,3),(0,3),(0,1)],1⟩
(.node (5,[6],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[5],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (5,[7,2],[(0,3),(0,3),(0,2)]) ⟨1,2,4,[6,2],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (5,[7,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨1,2,4,[6,2],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (5,[7,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨1,2,4,[6,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (6,[0,2],[]) ⟨8,2,4,[0,0,2],[],1⟩
.empty
.empty)))
(.node (6,[0,2],[(1,3),(0,3),(0,3)]) ⟨8,2,4,[0,0,2],[(0,3),(0,3),(0,3)],1⟩
(.node (6,[0,2],[(1,3),(0,3),(0,1)]) ⟨8,2,4,[0,0,2],[(0,3),(0,3),(0,1)],1⟩
(.node (6,[0,2],[(1,3),(0,2)]) ⟨8,2,4,[0,0,2],[(0,3),(0,2)],1⟩
.empty
.empty)
(.node (6,[0,2],[(1,3),(0,3),(0,2)]) ⟨8,2,4,[0,0,2],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (6,[0,2],[(1,3),(0,3),(0,3),(0,2)]) ⟨8,2,4,[0,0,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (6,[0,2],[(1,3),(0,3),(0,3),(0,1)]) ⟨8,2,4,[0,0,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (6,[0,2],[(1,3),(0,3),(0,3),(0,3)]) ⟨8,2,4,[0,0,2],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))))
(.node (6,[0,3],[(1,3),(0,3),(0,1)]) ⟨8,2,4,[0,0,3],[(0,3),(0,3),(0,1)],1⟩
(.node (6,[0,2],[(3,3),(0,3),(0,3),(0,2)]) ⟨8,2,4,[0,0,2],[(2,3),(0,3),(0,3),(0,2)],1⟩
(.node (6,[0,2],[(3,3),(0,3),(0,3)]) ⟨8,2,4,[0,0,2],[(2,3),(0,3),(0,3)],1⟩
(.node (6,[0,2],[(3,3),(0,3),(0,2)]) ⟨8,2,4,[0,0,2],[(2,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (6,[0,2],[(3,3),(0,3),(0,3),(0,1)]) ⟨8,2,4,[0,0,2],[(2,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (6,[0,3],[(1,3),(0,1),(2,3),(0,3)]) ⟨8,2,4,[0,0,3],[(0,3),(0,1),(2,3),(0,3)],1⟩
(.node (6,[0,2],[(3,3),(0,3),(0,3),(0,3)]) ⟨8,2,4,[0,0,2],[(2,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (6,[0,3],[(1,3),(0,2)]) ⟨8,2,4,[0,0,3],[(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (6,[0,3],[(1,3),(0,3),(0,3),(0,2)]) ⟨8,2,4,[0,0,3],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (6,[0,3],[(1,3),(0,3),(0,3)]) ⟨8,2,4,[0,0,3],[(0,3),(0,3),(0,3)],1⟩
(.node (6,[0,3],[(1,3),(0,3),(0,2)]) ⟨8,2,4,[0,0,3],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (6,[0,3],[(1,3),(0,3),(0,3),(0,1)]) ⟨8,2,4,[0,0,3],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (6,[0,4],[(4,3),(0,3),(0,1)]) ⟨8,2,4,[0,0,4],[(3,3),(0,3),(0,1)],1⟩
(.node (6,[0,3],[(1,3),(0,3),(0,3),(0,3)]) ⟨8,2,4,[0,0,3],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (6,[0,4],[(4,3),(0,3),(0,2)]) ⟨8,2,4,[0,0,4],[(3,3),(0,3),(0,2)],1⟩
.empty
.empty)))))
(.node (7,[0,0],[(1,3),(0,3)]) ⟨10,2,4,[1,0],[(0,3),(0,3)],1⟩
(.node (7,[0,0],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[1,0],[(0,3),(0,3),(0,2)],1⟩
(.node (7,[0,0],[(0,3),(0,1),(2,3),(0,3)]) ⟨11,2,4,[1,0],[(0,3),(2,3),(0,3)],1⟩
(.node (6,[0,4],[(4,3),(0,3),(0,3),(0,3)]) ⟨8,2,4,[0,0,4],[(3,3),(0,3),(0,3),(0,3)],1⟩
(.node (6,[0,4],[(4,3),(0,3),(0,3),(0,2)]) ⟨8,2,4,[0,0,4],[(3,3),(0,3),(0,3),(0,2)],1⟩
(.node (6,[0,4],[(4,3),(0,3),(0,3),(0,1)]) ⟨8,2,4,[0,0,4],[(3,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (7,[0,0],[]) ⟨10,2,4,[1,0],[],1⟩
.empty
.empty))
(.node (7,[0,0],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[1,0],[(0,3),(0,3)],1⟩
(.node (7,[0,0],[(0,3),(0,2)]) ⟨11,2,4,[1,0],[(0,3),(0,1)],1⟩
.empty
.empty)
(.node (7,[0,0],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[1,0],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (7,[0,0],[(1,2)]) ⟨10,2,4,[1,0],[(0,2)],1⟩
(.node (7,[0,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨11,2,4,[1,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (7,[0,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[1,0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (7,[0,0],[(1,1)]) ⟨10,2,4,[1,0],[(0,1)],1⟩
.empty
.empty))
(.node (7,[0,0],[(1,3),(0,1)]) ⟨10,2,4,[1,0],[(0,3),(0,1)],1⟩
(.node (7,[0,0],[(1,3)]) ⟨10,2,4,[1,0],[(0,3)],1⟩
.empty
.empty)
(.node (7,[0,0],[(1,3),(0,2)]) ⟨10,2,4,[1,0],[(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (7,[0,0],[(2,3),(0,3),(0,2)]) ⟨10,2,4,[1,0],[(1,3),(0,3),(0,2)],1⟩
(.node (7,[0,0],[(1,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[1,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (7,[0,0],[(1,3),(0,3),(0,2)]) ⟨10,2,4,[1,0],[(0,3),(0,3),(0,2)],1⟩
(.node (7,[0,0],[(1,3),(0,3),(0,1)]) ⟨10,2,4,[1,0],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (7,[0,0],[(1,3),(0,3),(0,3)]) ⟨10,2,4,[1,0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (7,[0,0],[(1,3),(0,3),(0,3),(0,3)]) ⟨10,2,4,[1,0],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (7,[0,0],[(1,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[1,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (7,[0,0],[(2,3),(0,3),(0,1)]) ⟨10,2,4,[1,0],[(1,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (7,[0,0],[(2,3),(0,3),(0,3),(0,3)]) ⟨10,2,4,[1,0],[(1,3),(0,3),(0,3),(0,3)],1⟩
(.node (7,[0,0],[(2,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[1,0],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (7,[0,0],[(2,3),(0,3),(0,3)]) ⟨10,2,4,[1,0],[(1,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (7,[0,0],[(2,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[1,0],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (7,[0,0],[(3,3),(0,3),(0,2)]) ⟨10,2,4,[1,0],[(2,3),(0,3),(0,2)],1⟩
(.node (7,[0,0],[(3,3),(0,3),(0,1)]) ⟨10,2,4,[1,0],[(2,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (7,[0,0],[(3,3),(0,3),(0,3)]) ⟨10,2,4,[1,0],[(2,3),(0,3),(0,3)],1⟩
.empty
.empty))))))))
(.node (10,[1,0],[(2,3),(0,3),(0,1)]) ⟨5,2,4,[0,0],[(0,1),(2,3),(0,3),(0,1)],1⟩
(.node (7,[1,5],[(1,3),(0,3),(0,3)]) ⟨10,2,4,[2,5],[(0,3),(0,3),(0,3)],1⟩
(.node (7,[0,4],[(1,1),(2,3),(0,3),(0,3)]) ⟨10,2,4,[1,4],[(0,1),(2,3),(0,3),(0,3)],1⟩
(.node (7,[0,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[1,2],[(0,3),(0,3),(0,3)],1⟩
(.node (7,[0,1],[(1,3),(0,3),(0,3)]) ⟨10,2,4,[1,1],[(0,3),(0,3),(0,3)],1⟩
(.node (7,[0,1],[(1,3),(0,2)]) ⟨10,2,4,[1,1],[(0,3),(0,2)],1⟩
(.node (7,[0,1],[(1,2)]) ⟨10,2,4,[1,1],[(0,2)],1⟩
(.node (7,[0,0],[(3,3),(0,3),(0,3),(0,3)]) ⟨10,2,4,[1,0],[(2,3),(0,3),(0,3),(0,3)],1⟩
(.node (7,[0,0],[(3,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[1,0],[(2,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (7,[0,1],[(1,3),(0,1)]) ⟨10,2,4,[1,1],[(0,3),(0,1)],1⟩
.empty
.empty))
(.node (7,[0,1],[(1,3),(0,3),(0,1)]) ⟨10,2,4,[1,1],[(0,3),(0,3),(0,1)],1⟩
(.node (7,[0,1],[(1,3),(0,3)]) ⟨10,2,4,[1,1],[(0,3),(0,3)],1⟩
.empty
.empty)
(.node (7,[0,1],[(1,3),(0,3),(0,2)]) ⟨10,2,4,[1,1],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (7,[0,2],[(0,3),(0,3)]) ⟨11,2,4,[1,2],[(0,3),(0,2)],1⟩
(.node (7,[0,1],[(1,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[1,1],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (7,[0,1],[(1,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[1,1],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (7,[0,2],[(0,3)]) ⟨11,2,4,[1,2],[(0,2)],1⟩
.empty
.empty))
(.node (7,[0,2],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[1,2],[(0,3),(0,3),(0,1)],1⟩
(.node (7,[0,2],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[1,2],[(0,3),(0,3)],1⟩
.empty
.empty)
(.node (7,[0,2],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[1,2],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (7,[0,4],[(0,3),(0,3)]) ⟨11,2,4,[1,4],[(0,3),(0,2)],1⟩
(.node (7,[0,2],[(1,1)]) ⟨10,2,4,[1,2],[(0,1)],1⟩
(.node (7,[0,2],[(0,3),(1,3),(0,3),(0,2)]) ⟨11,2,4,[1,2],[(0,2),(1,3),(0,3),(0,2)],1⟩
(.node (7,[0,2],[(0,3),(1,3),(0,3),(0,1)]) ⟨11,2,4,[1,2],[(0,2),(1,3),(0,3),(0,1)],1⟩
(.node (7,[0,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨11,2,4,[1,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (7,[0,2],[(0,3),(1,3),(0,3),(0,3)]) ⟨11,2,4,[1,2],[(0,2),(1,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (7,[0,2],[(1,1),(1,3),(0,3),(0,2)]) ⟨10,2,4,[1,2],[(0,1),(1,3),(0,3),(0,2)],1⟩
(.node (7,[0,2],[(1,1),(1,3),(0,3),(0,1)]) ⟨10,2,4,[1,2],[(0,1),(1,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (7,[0,2],[(1,1),(1,3),(0,3),(0,3)]) ⟨10,2,4,[1,2],[(0,1),(1,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (7,[0,4],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[1,4],[(0,3),(0,3),(0,3)],1⟩
(.node (7,[0,4],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[1,4],[(0,3),(0,3),(0,1)],1⟩
(.node (7,[0,4],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[1,4],[(0,3),(0,3)],1⟩
.empty
.empty)
(.node (7,[0,4],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[1,4],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (7,[0,4],[(1,1),(2,3),(0,3),(0,1)]) ⟨10,2,4,[1,4],[(0,1),(2,3),(0,3),(0,1)],1⟩
(.node (7,[0,4],[(0,3),(0,3),(0,3),(0,2)]) ⟨11,2,4,[1,4],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (7,[0,4],[(1,1),(2,3),(0,3),(0,2)]) ⟨10,2,4,[1,4],[(0,1),(2,3),(0,3),(0,2)],1⟩
.empty
.empty)))))
(.node (7,[1,2],[(1,3),(0,3),(0,1)]) ⟨10,2,4,[2,2],[(0,3),(0,3),(0,1)],1⟩
(.node (7,[1,0],[(1,3),(0,3),(0,1)]) ⟨10,2,4,[2,0],[(0,3),(0,3),(0,1)],1⟩
(.node (7,[0,5],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[1,5],[(0,3),(0,3),(0,3)],1⟩
(.node (7,[0,5],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[1,5],[(0,3),(0,3),(0,1)],1⟩
(.node (7,[0,5],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[1,5],[(0,3),(0,3)],1⟩
(.node (7,[0,5],[(0,3),(0,3)]) ⟨11,2,4,[1,5],[(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (7,[0,5],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[1,5],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (7,[1,0],[(1,3),(0,2)]) ⟨10,2,4,[2,0],[(0,3),(0,2)],1⟩
(.node (7,[0,5],[(0,3),(0,3),(0,3),(0,2)]) ⟨11,2,4,[1,5],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (7,[1,0],[(1,3),(0,3)]) ⟨10,2,4,[2,0],[(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (7,[1,0],[(1,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[2,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (7,[1,0],[(1,3),(0,3),(0,3)]) ⟨10,2,4,[2,0],[(0,3),(0,3),(0,3)],1⟩
(.node (7,[1,0],[(1,3),(0,3),(0,2)]) ⟨10,2,4,[2,0],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (7,[1,0],[(1,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[2,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (7,[1,2],[(1,3),(0,2)]) ⟨10,2,4,[2,2],[(0,3),(0,2)],1⟩
(.node (7,[1,2],[(1,3)]) ⟨10,2,4,[2,2],[(0,3)],1⟩
.empty
.empty)
(.node (7,[1,2],[(1,3),(0,3)]) ⟨10,2,4,[2,2],[(0,3),(0,3)],1⟩
.empty
.empty))))
(.node (7,[1,4],[(1,3),(0,3),(0,2)]) ⟨10,2,4,[2,4],[(0,3),(0,3),(0,2)],1⟩
(.node (7,[1,2],[(1,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[2,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (7,[1,2],[(1,3),(0,3),(0,3)]) ⟨10,2,4,[2,2],[(0,3),(0,3),(0,3)],1⟩
(.node (7,[1,2],[(1,3),(0,3),(0,2)]) ⟨10,2,4,[2,2],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (7,[1,2],[(1,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[2,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (7,[1,4],[(1,3),(0,3)]) ⟨10,2,4,[2,4],[(0,3),(0,3)],1⟩
(.node (7,[1,4],[(1,3),(0,2)]) ⟨10,2,4,[2,4],[(0,3),(0,2)],1⟩
.empty
.empty)
(.node (7,[1,4],[(1,3),(0,3),(0,1)]) ⟨10,2,4,[2,4],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (7,[1,5],[(1,3),(0,2)]) ⟨10,2,4,[2,5],[(0,3),(0,2)],1⟩
(.node (7,[1,4],[(1,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[2,4],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (7,[1,4],[(1,3),(0,3),(0,3)]) ⟨10,2,4,[2,4],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (7,[1,4],[(1,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[2,4],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (7,[1,5],[(1,3),(0,3),(0,1)]) ⟨10,2,4,[2,5],[(0,3),(0,3),(0,1)],1⟩
(.node (7,[1,5],[(1,3),(0,3)]) ⟨10,2,4,[2,5],[(0,3),(0,3)],1⟩
.empty
.empty)
(.node (7,[1,5],[(1,3),(0,3),(0,2)]) ⟨10,2,4,[2,5],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))))))
(.node (8,[0,0],[(3,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,1),(3,3),(0,3),(0,3),(0,3)],1⟩
(.node (8,[0,0],[(0,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3)],1⟩
(.node (7,[4],[(1,2),(2,3),(0,3),(0,3)]) ⟨10,2,4,[5],[(0,2),(2,3),(0,3),(0,3)],1⟩
(.node (7,[2],[(1,2),(1,3),(0,3),(0,2)]) ⟨10,2,4,[3],[(0,2),(1,3),(0,3),(0,2)],1⟩
(.node (7,[2],[(1,2)]) ⟨10,2,4,[3],[(0,2)],1⟩
(.node (7,[1,5],[(1,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[2,5],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (7,[1,5],[(1,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[2,5],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
.empty)
(.node (7,[2],[(1,2),(1,3),(0,3),(0,1)]) ⟨10,2,4,[3],[(0,2),(1,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (7,[4],[(1,2),(2,3),(0,3),(0,1)]) ⟨10,2,4,[5],[(0,2),(2,3),(0,3),(0,1)],1⟩
(.node (7,[2],[(1,2),(1,3),(0,3),(0,3)]) ⟨10,2,4,[3],[(0,2),(1,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (7,[4],[(1,2),(2,3),(0,3),(0,2)]) ⟨10,2,4,[5],[(0,2),(2,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (8,[0,0],[]) ⟨4,2,4,[0],[(0,1)],1⟩
(.node (7,[4,1],[(1,2),(2,3),(0,3),(0,2)]) ⟨10,2,4,[5,1],[(0,2),(2,3),(0,3),(0,2)],1⟩
(.node (7,[4,1],[(1,2),(2,3),(0,3),(0,1)]) ⟨10,2,4,[5,1],[(0,2),(2,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (7,[4,1],[(1,2),(2,3),(0,3),(0,3)]) ⟨10,2,4,[5,1],[(0,2),(2,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (8,[0,0],[(0,3),(0,2)]) ⟨4,2,4,[0],[(0,3),(0,3)],1⟩
(.node (8,[0,0],[(0,3),(0,1),(2,3),(0,3)]) ⟨4,2,4,[0],[(0,3),(0,2),(2,3),(0,3)],1⟩
.empty
.empty)
(.node (8,[0,0],[(0,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (8,[0,0],[(2,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,1),(2,3),(0,3),(0,3),(0,1)],1⟩
(.node (8,[0,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (8,[0,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (8,[0,0],[(0,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (8,[0,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (8,[0,0],[(2,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,1),(2,3),(0,3),(0,2)],1⟩
(.node (8,[0,0],[(2,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,1),(2,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (8,[0,0],[(2,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,1),(2,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (8,[0,0],[(3,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,1),(3,3),(0,3),(0,2)],1⟩
(.node (8,[0,0],[(2,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,1),(2,3),(0,3),(0,3),(0,3)],1⟩
(.node (8,[0,0],[(2,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,1),(2,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (8,[0,0],[(3,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,1),(3,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (8,[0,0],[(3,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,1),(3,3),(0,3),(0,3),(0,1)],1⟩
(.node (8,[0,0],[(3,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,1),(3,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (8,[0,0],[(3,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,1),(3,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))))
(.node (10,[1,0],[(0,3)]) ⟨5,2,4,[0,0],[(0,3),(0,1)],1⟩
(.node (10,[0,0],[(1,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,1),(1,3),(0,3),(0,2)],1⟩
(.node (10,[0,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (10,[0,0],[(0,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3)],1⟩
(.node (10,[0,0],[(0,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,2)],1⟩
(.node (10,[0,0],[]) ⟨4,2,4,[0],[(0,1)],1⟩
.empty
.empty)
.empty)
(.node (10,[0,0],[(0,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (10,[0,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (10,[0,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (10,[0,0],[(1,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,1),(1,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (10,[0,0],[(1,3),(0,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,1),(1,3),(0,3),(0,3),(0,3)],1⟩
(.node (10,[0,0],[(1,3),(0,3),(0,3),(0,1)]) ⟨4,2,4,[0],[(0,1),(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (10,[0,0],[(1,3),(0,3),(0,3)]) ⟨4,2,4,[0],[(0,1),(1,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (10,[0,0],[(1,3),(0,3),(0,3),(0,2)]) ⟨4,2,4,[0],[(0,1),(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (10,[1,0],[(0,1)]) ⟨5,2,4,[0,0],[(0,2)],1⟩
(.node (10,[1,0],[]) ⟨5,2,4,[0,0],[(0,1)],1⟩
.empty
.empty)
(.node (10,[1,0],[(0,2)]) ⟨5,2,4,[0,0],[(0,3)],1⟩
.empty
.empty))))
(.node (10,[1,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[0,0],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (10,[1,0],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[0,0],[(0,3),(0,3),(0,2)],1⟩
(.node (10,[1,0],[(0,3),(0,2)]) ⟨5,2,4,[0,0],[(0,3),(0,3)],1⟩
(.node (10,[1,0],[(0,3),(0,1)]) ⟨5,2,4,[0,0],[(0,3),(0,2)],1⟩
.empty
.empty)
(.node (10,[1,0],[(0,3),(0,3)]) ⟨5,2,4,[0,0],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (10,[1,0],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[0,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (10,[1,0],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[0,0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (10,[1,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[0,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (10,[1,0],[(1,3),(0,3),(0,3)]) ⟨5,2,4,[0,0],[(0,1),(1,3),(0,3),(0,3)],1⟩
(.node (10,[1,0],[(1,3),(0,3),(0,1)]) ⟨5,2,4,[0,0],[(0,1),(1,3),(0,3),(0,1)],1⟩
(.node (10,[1,0],[(0,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (10,[1,0],[(1,3),(0,3),(0,2)]) ⟨5,2,4,[0,0],[(0,1),(1,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (10,[1,0],[(1,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[0,0],[(0,1),(1,3),(0,3),(0,3),(0,2)],1⟩
(.node (10,[1,0],[(1,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[0,0],[(0,1),(1,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (10,[1,0],[(1,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[0,0],[(0,1),(1,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))))))
(.node (11,[0,0],[(0,3)]) ⟨11,2,4,[0,0,0],[(0,2)],1⟩
(.node (10,[2,2],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[1,2],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (10,[1,2],[(0,1),(1,3),(0,3),(0,2)]) ⟨5,2,4,[0,2],[(0,2),(1,3),(0,3),(0,2)],1⟩
(.node (10,[1,1],[(0,3),(0,3)]) ⟨5,2,4,[0,1],[(0,3),(0,3),(0,1)],1⟩
(.node (10,[1,0],[(2,3),(0,3),(0,3),(0,3)]) ⟨5,2,4,[0,0],[(0,1),(2,3),(0,3),(0,3),(0,3)],1⟩
(.node (10,[1,0],[(2,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[0,0],[(0,1),(2,3),(0,3),(0,3),(0,1)],1⟩
(.node (10,[1,0],[(2,3),(0,3),(0,3)]) ⟨5,2,4,[0,0],[(0,1),(2,3),(0,3),(0,3)],1⟩
(.node (10,[1,0],[(2,3),(0,3),(0,2)]) ⟨5,2,4,[0,0],[(0,1),(2,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (10,[1,0],[(2,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[0,0],[(0,1),(2,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (10,[1,1],[(0,3),(0,1)]) ⟨5,2,4,[0,1],[(0,3),(0,2)],1⟩
(.node (10,[1,1],[(0,2)]) ⟨5,2,4,[0,1],[(0,3)],1⟩
.empty
.empty)
(.node (10,[1,1],[(0,3),(0,2)]) ⟨5,2,4,[0,1],[(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (10,[1,1],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[0,1],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (10,[1,1],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[0,1],[(0,3),(0,3),(0,3)],1⟩
(.node (10,[1,1],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[0,1],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (10,[1,1],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[0,1],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (10,[1,2],[(0,1)]) ⟨5,2,4,[0,2],[(0,2)],1⟩
(.node (10,[1,1],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[0,1],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (10,[1,2],[(0,1),(1,3),(0,3),(0,1)]) ⟨5,2,4,[0,2],[(0,2),(1,3),(0,3),(0,1)],1⟩
.empty
.empty))))
(.node (10,[2,0],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[1,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (10,[2,0],[(0,3),(0,2)]) ⟨5,2,4,[1,0],[(0,3),(0,3)],1⟩
(.node (10,[1,4],[(0,1),(2,3),(0,3),(0,2)]) ⟨5,2,4,[0,4],[(0,2),(2,3),(0,3),(0,2)],1⟩
(.node (10,[1,4],[(0,1),(2,3),(0,3),(0,1)]) ⟨5,2,4,[0,4],[(0,2),(2,3),(0,3),(0,1)],1⟩
(.node (10,[1,2],[(0,1),(1,3),(0,3),(0,3)]) ⟨5,2,4,[0,2],[(0,2),(1,3),(0,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (10,[1,4],[(0,1),(2,3),(0,3),(0,3)]) ⟨5,2,4,[0,4],[(0,2),(2,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (10,[2,0],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[1,0],[(0,3),(0,3),(0,2)],1⟩
(.node (10,[2,0],[(0,3),(0,3)]) ⟨5,2,4,[1,0],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (10,[2,0],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[1,0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))
(.node (10,[2,2],[(0,3),(0,2)]) ⟨5,2,4,[1,2],[(0,3),(0,3)],1⟩
(.node (10,[2,0],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[1,0],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (10,[2,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[1,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (10,[2,2],[(0,3)]) ⟨5,2,4,[1,2],[(0,3),(0,1)],1⟩
.empty
.empty))
(.node (10,[2,2],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[1,2],[(0,3),(0,3),(0,2)],1⟩
(.node (10,[2,2],[(0,3),(0,3)]) ⟨5,2,4,[1,2],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (10,[2,2],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[1,2],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)))))
(.node (10,[3],[(0,2)]) ⟨5,2,4,[2],[(0,3)],1⟩
(.node (10,[2,4],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[1,4],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (10,[2,4],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[1,4],[(0,3),(0,3),(0,2)],1⟩
(.node (10,[2,4],[(0,3),(0,2)]) ⟨5,2,4,[1,4],[(0,3),(0,3)],1⟩
(.node (10,[2,2],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[1,2],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (10,[2,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[1,2],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
.empty)
(.node (10,[2,4],[(0,3),(0,3)]) ⟨5,2,4,[1,4],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (10,[2,4],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[1,4],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (10,[2,4],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[1,4],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (10,[2,4],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[1,4],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)))
(.node (10,[2,5],[(0,3),(0,3),(0,2)]) ⟨5,2,4,[1,5],[(0,3),(0,3),(0,3)],1⟩
(.node (10,[2,5],[(0,3),(0,3)]) ⟨5,2,4,[1,5],[(0,3),(0,3),(0,1)],1⟩
(.node (10,[2,5],[(0,3),(0,2)]) ⟨5,2,4,[1,5],[(0,3),(0,3)],1⟩
.empty
.empty)
(.node (10,[2,5],[(0,3),(0,3),(0,1)]) ⟨5,2,4,[1,5],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (10,[2,5],[(0,3),(0,3),(0,3),(0,1)]) ⟨5,2,4,[1,5],[(0,3),(0,3),(0,3),(0,2)],1⟩
(.node (10,[2,5],[(0,3),(0,3),(0,3)]) ⟨5,2,4,[1,5],[(0,3),(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (10,[2,5],[(0,3),(0,3),(0,3),(0,2)]) ⟨5,2,4,[1,5],[(0,3),(0,3),(0,3),(0,3)],1⟩
.empty
.empty))))
(.node (10,[5,1],[(0,2),(2,3),(0,3),(0,2)]) ⟨5,2,4,[4,1],[(0,3),(2,3),(0,3),(0,2)],1⟩
(.node (10,[5],[(0,2),(2,3),(0,3),(0,1)]) ⟨5,2,4,[4],[(0,3),(2,3),(0,3),(0,1)],1⟩
(.node (10,[3],[(0,2),(1,3),(0,3),(0,2)]) ⟨5,2,4,[2],[(0,3),(1,3),(0,3),(0,2)],1⟩
(.node (10,[3],[(0,2),(1,3),(0,3),(0,1)]) ⟨5,2,4,[2],[(0,3),(1,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (10,[3],[(0,2),(1,3),(0,3),(0,3)]) ⟨5,2,4,[2],[(0,3),(1,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (10,[5],[(0,2),(2,3),(0,3),(0,3)]) ⟨5,2,4,[4],[(0,3),(2,3),(0,3),(0,3)],1⟩
(.node (10,[5],[(0,2),(2,3),(0,3),(0,2)]) ⟨5,2,4,[4],[(0,3),(2,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (10,[5,1],[(0,2),(2,3),(0,3),(0,1)]) ⟨5,2,4,[4,1],[(0,3),(2,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (11,[0,0],[(0,1),(2,3),(0,3),(0,1)]) ⟨11,2,4,[0,0,0],[(2,3),(0,3),(0,1)],1⟩
(.node (11,[0,0],[]) ⟨10,2,4,[0,0,0],[],1⟩
(.node (10,[5,1],[(0,2),(2,3),(0,3),(0,3)]) ⟨5,2,4,[4,1],[(0,3),(2,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (11,[0,0],[(0,1)]) ⟨11,2,4,[0,0,0],[],1⟩
.empty
.empty))
(.node (11,[0,0],[(0,1),(2,3),(0,3),(0,3)]) ⟨11,2,4,[0,0,0],[(2,3),(0,3),(0,3)],1⟩
(.node (11,[0,0],[(0,1),(2,3),(0,3),(0,2)]) ⟨11,2,4,[0,0,0],[(2,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (11,[0,0],[(0,2)]) ⟨11,2,4,[0,0,0],[(0,1)],1⟩
.empty
.empty))))))
(.node (11,[0,1],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[0,0,1],[(0,3),(0,3),(0,2)],1⟩
(.node (11,[0,0],[(2,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[0,0,0],[(1,3),(0,3),(0,3),(0,1)],1⟩
(.node (11,[0,0],[(1,3),(0,3),(0,2)]) ⟨10,2,4,[0,0,0],[(0,3),(0,3),(0,2)],1⟩
(.node (11,[0,0],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[0,0,0],[(0,3),(0,3),(0,1)],1⟩
(.node (11,[0,0],[(0,3),(0,3)]) ⟨11,2,4,[0,0,0],[(0,3),(0,2)],1⟩
(.node (11,[0,0],[(0,3),(0,2)]) ⟨11,2,4,[0,0,0],[(0,3),(0,1)],1⟩
(.node (11,[0,0],[(0,3),(0,1)]) ⟨11,2,4,[0,0,0],[(0,3)],1⟩
.empty
.empty)
.empty)
(.node (11,[0,0],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,0,0],[(0,3),(0,3)],1⟩
.empty
.empty))
(.node (11,[0,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,0,0],[(0,3),(0,3),(0,3)],1⟩
(.node (11,[0,0],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[0,0,0],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (11,[0,0],[(1,3),(0,3),(0,1)]) ⟨10,2,4,[0,0,0],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (11,[0,0],[(1,3),(0,3),(0,3),(0,3)]) ⟨10,2,4,[0,0,0],[(0,3),(0,3),(0,3),(0,3)],1⟩
(.node (11,[0,0],[(1,3),(0,3),(0,3),(0,1)]) ⟨10,2,4,[0,0,0],[(0,3),(0,3),(0,3),(0,1)],1⟩
(.node (11,[0,0],[(1,3),(0,3),(0,3)]) ⟨10,2,4,[0,0,0],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (11,[0,0],[(1,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[0,0,0],[(0,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty))
(.node (11,[0,0],[(2,3),(0,3),(0,2)]) ⟨10,2,4,[0,0,0],[(1,3),(0,3),(0,2)],1⟩
(.node (11,[0,0],[(2,3),(0,3),(0,1)]) ⟨10,2,4,[0,0,0],[(1,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (11,[0,0],[(2,3),(0,3),(0,3)]) ⟨10,2,4,[0,0,0],[(1,3),(0,3),(0,3)],1⟩
.empty
.empty))))
(.node (11,[0,1],[(0,2),(2,3),(0,3),(0,2)]) ⟨11,2,4,[0,0,1],[(0,1),(2,3),(0,3),(0,2)],1⟩
(.node (11,[0,1],[(0,1),(1,3),(0,3),(0,1)]) ⟨11,2,4,[0,0,1],[(1,3),(0,3),(0,1)],1⟩
(.node (11,[0,0],[(2,3),(0,3),(0,3),(0,3)]) ⟨10,2,4,[0,0,0],[(1,3),(0,3),(0,3),(0,3)],1⟩
(.node (11,[0,0],[(2,3),(0,3),(0,3),(0,2)]) ⟨10,2,4,[0,0,0],[(1,3),(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (11,[0,1],[(0,1)]) ⟨11,2,4,[0,0,1],[],1⟩
.empty
.empty))
(.node (11,[0,1],[(0,1),(1,3),(0,3),(0,3)]) ⟨11,2,4,[0,0,1],[(1,3),(0,3),(0,3)],1⟩
(.node (11,[0,1],[(0,1),(1,3),(0,3),(0,2)]) ⟨11,2,4,[0,0,1],[(1,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (11,[0,1],[(0,2),(2,3),(0,3),(0,1)]) ⟨11,2,4,[0,0,1],[(0,1),(2,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (11,[0,1],[(0,3),(0,2)]) ⟨11,2,4,[0,0,1],[(0,3),(0,1)],1⟩
(.node (11,[0,1],[(0,3)]) ⟨11,2,4,[0,0,1],[(0,2)],1⟩
(.node (11,[0,1],[(0,2),(2,3),(0,3),(0,3)]) ⟨11,2,4,[0,0,1],[(0,1),(2,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (11,[0,1],[(0,3),(0,1)]) ⟨11,2,4,[0,0,1],[(0,3)],1⟩
.empty
.empty))
(.node (11,[0,1],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,0,1],[(0,3),(0,3)],1⟩
(.node (11,[0,1],[(0,3),(0,3)]) ⟨11,2,4,[0,0,1],[(0,3),(0,2)],1⟩
.empty
.empty)
(.node (11,[0,1],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[0,0,1],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))))
(.node (11,[1,2],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,2],[(0,3),(0,3)],1⟩
(.node (11,[1,0],[(0,3),(2,3),(0,3),(0,2)]) ⟨11,2,4,[0,1,0],[(0,2),(2,3),(0,3),(0,2)],1⟩
(.node (11,[1,0],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[0,1,0],[(0,3),(0,3),(0,1)],1⟩
(.node (11,[1,0],[(0,3),(0,3)]) ⟨11,2,4,[0,1,0],[(0,3),(0,2)],1⟩
(.node (11,[1,0],[(0,3),(0,1)]) ⟨11,2,4,[0,1,0],[(0,3)],1⟩
(.node (11,[0,1],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,0,1],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
.empty)
(.node (11,[1,0],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,0],[(0,3),(0,3)],1⟩
.empty
.empty))
(.node (11,[1,0],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,0],[(0,3),(0,3),(0,3)],1⟩
(.node (11,[1,0],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[0,1,0],[(0,3),(0,3),(0,2)],1⟩
.empty
.empty)
(.node (11,[1,0],[(0,3),(2,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,0],[(0,2),(2,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (11,[1,2],[(0,2),(1,3),(0,3),(0,2)]) ⟨11,2,4,[0,1,2],[(0,1),(1,3),(0,3),(0,2)],1⟩
(.node (11,[1,2],[(0,2)]) ⟨11,2,4,[0,1,2],[(0,1)],1⟩
(.node (11,[1,0],[(0,3),(2,3),(0,3),(0,3)]) ⟨11,2,4,[0,1,0],[(0,2),(2,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (11,[1,2],[(0,2),(1,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,2],[(0,1),(1,3),(0,3),(0,1)],1⟩
.empty
.empty))
(.node (11,[1,2],[(0,3),(0,2)]) ⟨11,2,4,[0,1,2],[(0,3),(0,1)],1⟩
(.node (11,[1,2],[(0,2),(1,3),(0,3),(0,3)]) ⟨11,2,4,[0,1,2],[(0,1),(1,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (11,[1,2],[(0,3),(0,3)]) ⟨11,2,4,[0,1,2],[(0,3),(0,2)],1⟩
.empty
.empty))))
(.node (11,[1,4],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[0,1,4],[(0,3),(0,3),(0,2)],1⟩
(.node (11,[1,4],[(0,3),(0,2)]) ⟨11,2,4,[0,1,4],[(0,3),(0,1)],1⟩
(.node (11,[1,2],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[0,1,2],[(0,3),(0,3),(0,2)],1⟩
(.node (11,[1,2],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[0,1,2],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (11,[1,2],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,2],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))
(.node (11,[1,4],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,4],[(0,3),(0,3)],1⟩
(.node (11,[1,4],[(0,3),(0,3)]) ⟨11,2,4,[0,1,4],[(0,3),(0,2)],1⟩
.empty
.empty)
(.node (11,[1,4],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[0,1,4],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)))
(.node (11,[1,5],[(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,5],[(0,3),(0,3)],1⟩
(.node (11,[1,5],[(0,3),(0,2)]) ⟨11,2,4,[0,1,5],[(0,3),(0,1)],1⟩
(.node (11,[1,4],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,4],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty)
(.node (11,[1,5],[(0,3),(0,3)]) ⟨11,2,4,[0,1,5],[(0,3),(0,2)],1⟩
.empty
.empty))
(.node (11,[1,5],[(0,3),(0,3),(0,3)]) ⟨11,2,4,[0,1,5],[(0,3),(0,3),(0,2)],1⟩
(.node (11,[1,5],[(0,3),(0,3),(0,2)]) ⟨11,2,4,[0,1,5],[(0,3),(0,3),(0,1)],1⟩
.empty
.empty)
(.node (11,[1,5],[(0,3),(0,3),(0,3),(0,1)]) ⟨11,2,4,[0,1,5],[(0,3),(0,3),(0,3)],1⟩
.empty
.empty))))))))))
}
theorem part9_checked : part9.all (fun s _ => checkState cert s) = true := by decide
theorem part10_checked : part10.all (fun s _ => checkState cert s) = true := by decide
theorem part8_key : checkState cert (0,[],[(4,3),(0,1),(2,3),(0,3),(0,2)]) = true := by decide
theorem part8_checked : part8.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[],[(4,3),(0,1),(2,3),(0,3),(0,2)]) () part9 part10 part8_key part9_checked part10_checked
theorem part12_checked : part12.all (fun s _ => checkState cert s) = true := by decide
theorem part13_checked : part13.all (fun s _ => checkState cert s) = true := by decide
theorem part11_key : checkState cert (0,[],[(6,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part11_checked : part11.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[],[(6,3),(0,3),(0,3),(0,2)]) () part12 part13 part11_key part12_checked part13_checked
theorem part7_key : checkState cert (0,[],[(4,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part7_checked : part7.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[],[(4,3),(0,3),(0,3),(0,2)]) () part8 part11 part7_key part8_checked part11_checked
theorem part16_checked : part16.all (fun s _ => checkState cert s) = true := by decide
theorem part17_checked : part17.all (fun s _ => checkState cert s) = true := by decide
theorem part15_key : checkState cert (0,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part15_checked : part15.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part16 part17 part15_key part16_checked part17_checked
theorem part19_checked : part19.all (fun s _ => checkState cert s) = true := by decide
theorem part20_checked : part20.all (fun s _ => checkState cert s) = true := by decide
theorem part18_key : checkState cert (0,[0,0,0,1,0],[(0,3),(0,1)]) = true := by decide
theorem part18_checked : part18.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,1,0],[(0,3),(0,1)]) () part19 part20 part18_key part19_checked part20_checked
theorem part14_key : checkState cert (0,[0,0,0,0,1],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part14_checked : part14.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,0,1],[(0,3),(0,3),(0,2)]) () part15 part18 part14_key part15_checked part18_checked
theorem part6_key : checkState cert (0,[0,0,0,0,0],[(0,3),(0,3)]) = true := by decide
theorem part6_checked : part6.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,0,0],[(0,3),(0,3)]) () part7 part14 part6_key part7_checked part14_checked
theorem part24_checked : part24.all (fun s _ => checkState cert s) = true := by decide
theorem part25_checked : part25.all (fun s _ => checkState cert s) = true := by decide
theorem part23_key : checkState cert (0,[0,0,0,1,2],[(0,3),(0,3)]) = true := by decide
theorem part23_checked : part23.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,1,2],[(0,3),(0,3)]) () part24 part25 part23_key part24_checked part25_checked
theorem part27_checked : part27.all (fun s _ => checkState cert s) = true := by decide
theorem part28_checked : part28.all (fun s _ => checkState cert s) = true := by decide
theorem part26_key : checkState cert (0,[0,0,0,1,4],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part26_checked : part26.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,1,4],[(0,3),(0,3),(0,3)]) () part27 part28 part26_key part27_checked part28_checked
theorem part22_key : checkState cert (0,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part22_checked : part22.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part23 part26 part22_key part23_checked part26_checked
theorem part31_checked : part31.all (fun s _ => checkState cert s) = true := by decide
theorem part32_checked : part32.all (fun s _ => checkState cert s) = true := by decide
theorem part30_key : checkState cert (0,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part30_checked : part30.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,3)]) () part31 part32 part30_key part31_checked part32_checked
theorem part34_checked : part34.all (fun s _ => checkState cert s) = true := by decide
theorem part35_checked : part35.all (fun s _ => checkState cert s) = true := by decide
theorem part33_key : checkState cert (0,[0,0,1,0,2],[(0,3),(0,3)]) = true := by decide
theorem part33_checked : part33.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,0,2],[(0,3),(0,3)]) () part34 part35 part33_key part34_checked part35_checked
theorem part29_key : checkState cert (0,[0,0,1,0,0],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part29_checked : part29.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,0,0],[(0,3),(0,3),(0,3)]) () part30 part33 part29_key part30_checked part33_checked
theorem part21_key : checkState cert (0,[0,0,0,1,5],[(0,3),(0,2)]) = true := by decide
theorem part21_checked : part21.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,1,5],[(0,3),(0,2)]) () part22 part29 part21_key part22_checked part29_checked
theorem part5_key : checkState cert (0,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part5_checked : part5.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) () part6 part21 part5_key part6_checked part21_checked
theorem part40_checked : part40.all (fun s _ => checkState cert s) = true := by decide
theorem part41_checked : part41.all (fun s _ => checkState cert s) = true := by decide
theorem part39_key : checkState cert (0,[0,0,1,0,3],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part39_checked : part39.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,0,3],[(0,3),(0,3),(0,3)]) () part40 part41 part39_key part40_checked part41_checked
theorem part43_checked : part43.all (fun s _ => checkState cert s) = true := by decide
theorem part44_checked : part44.all (fun s _ => checkState cert s) = true := by decide
theorem part42_key : checkState cert (0,[0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part42_checked : part42.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part43 part44 part42_key part43_checked part44_checked
theorem part38_key : checkState cert (0,[0,0,1,2],[(0,3),(0,2)]) = true := by decide
theorem part38_checked : part38.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,2],[(0,3),(0,2)]) () part39 part42 part38_key part39_checked part42_checked
theorem part47_checked : part47.all (fun s _ => checkState cert s) = true := by decide
theorem part48_checked : part48.all (fun s _ => checkState cert s) = true := by decide
theorem part46_key : checkState cert (0,[0,0,1,2,1],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part46_checked : part46.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,2,1],[(0,3),(0,3),(0,2)]) () part47 part48 part46_key part47_checked part48_checked
theorem part50_checked : part50.all (fun s _ => checkState cert s) = true := by decide
theorem part51_checked : part51.all (fun s _ => checkState cert s) = true := by decide
theorem part49_key : checkState cert (0,[0,0,1,4],[(0,3),(0,2)]) = true := by decide
theorem part49_checked : part49.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,4],[(0,3),(0,2)]) () part50 part51 part49_key part50_checked part51_checked
theorem part45_key : checkState cert (0,[0,0,1,2,1],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part45_checked : part45.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,2,1],[(1,3),(0,3),(0,2)]) () part46 part49 part45_key part46_checked part49_checked
theorem part37_key : checkState cert (0,[0,0,1,2],[(1,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part37_checked : part37.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,2],[(1,3),(0,3),(0,3),(0,3)]) () part38 part45 part37_key part38_checked part45_checked
theorem part55_checked : part55.all (fun s _ => checkState cert s) = true := by decide
theorem part56_checked : part56.all (fun s _ => checkState cert s) = true := by decide
theorem part54_key : checkState cert (0,[0,0,1,5,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part54_checked : part54.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,5,2],[(0,3),(0,3),(0,2)]) () part55 part56 part54_key part55_checked part56_checked
theorem part58_checked : part58.all (fun s _ => checkState cert s) = true := by decide
theorem part59_checked : part59.all (fun s _ => checkState cert s) = true := by decide
theorem part57_key : checkState cert (0,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part57_checked : part57.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part58 part59 part57_key part58_checked part59_checked
theorem part53_key : checkState cert (0,[0,1,0,0,1],[(0,3),(0,3)]) = true := by decide
theorem part53_checked : part53.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,0,0,1],[(0,3),(0,3)]) () part54 part57 part53_key part54_checked part57_checked
theorem part62_checked : part62.all (fun s _ => checkState cert s) = true := by decide
theorem part63_checked : part63.all (fun s _ => checkState cert s) = true := by decide
theorem part61_key : checkState cert (0,[0,1,0,3,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part61_checked : part61.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,0,3,2],[(0,3),(0,3),(0,3)]) () part62 part63 part61_key part62_checked part63_checked
theorem part65_checked : part65.all (fun s _ => checkState cert s) = true := by decide
theorem part66_checked : part66.all (fun s _ => checkState cert s) = true := by decide
theorem part64_key : checkState cert (0,[0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part64_checked : part64.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part65 part66 part64_key part65_checked part66_checked
theorem part60_key : checkState cert (0,[0,1,2],[(0,3),(0,3)]) = true := by decide
theorem part60_checked : part60.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,2],[(0,3),(0,3)]) () part61 part64 part60_key part61_checked part64_checked
theorem part52_key : checkState cert (0,[0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part52_checked : part52.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) () part53 part60 part52_key part53_checked part60_checked
theorem part36_key : checkState cert (0,[0,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part36_checked : part36.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,4],[(0,3),(0,3),(0,3),(0,2)]) () part37 part52 part36_key part37_checked part52_checked
theorem part4_key : checkState cert (0,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part4_checked : part4.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,3)]) () part5 part36 part4_key part5_checked part36_checked
theorem part72_checked : part72.all (fun s _ => checkState cert s) = true := by decide
theorem part73_checked : part73.all (fun s _ => checkState cert s) = true := by decide
theorem part71_key : checkState cert (0,[0,1,2,1,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part71_checked : part71.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,2,1,2],[(0,3),(0,3),(0,3)]) () part72 part73 part71_key part72_checked part73_checked
theorem part75_checked : part75.all (fun s _ => checkState cert s) = true := by decide
theorem part76_checked : part76.all (fun s _ => checkState cert s) = true := by decide
theorem part74_key : checkState cert (0,[0,1,4],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part74_checked : part74.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,4],[(0,3),(0,3),(0,1)]) () part75 part76 part74_key part75_checked part76_checked
theorem part70_key : checkState cert (0,[0,1,2,1,2],[(2,3),(0,3),(0,3)]) = true := by decide
theorem part70_checked : part70.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,2,1,2],[(2,3),(0,3),(0,3)]) () part71 part74 part70_key part71_checked part74_checked
theorem part79_checked : part79.all (fun s _ => checkState cert s) = true := by decide
theorem part80_checked : part80.all (fun s _ => checkState cert s) = true := by decide
theorem part78_key : checkState cert (0,[0,1,5,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part78_checked : part78.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,5,2],[(0,3),(0,3),(0,3),(0,3)]) () part79 part80 part78_key part79_checked part80_checked
theorem part82_checked : part82.all (fun s _ => checkState cert s) = true := by decide
theorem part83_checked : part83.all (fun s _ => checkState cert s) = true := by decide
theorem part81_key : checkState cert (0,[0,2],[(0,2),(1,3),(0,3),(0,3)]) = true := by decide
theorem part81_checked : part81.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2],[(0,2),(1,3),(0,3),(0,3)]) () part82 part83 part81_key part82_checked part83_checked
theorem part77_key : checkState cert (0,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part77_checked : part77.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1)]) () part78 part81 part77_key part78_checked part81_checked
theorem part69_key : checkState cert (0,[0,1,5,2],[(0,3),(0,2)]) = true := by decide
theorem part69_checked : part69.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,5,2],[(0,3),(0,2)]) () part70 part77 part69_key part70_checked part77_checked
theorem part87_checked : part87.all (fun s _ => checkState cert s) = true := by decide
theorem part88_checked : part88.all (fun s _ => checkState cert s) = true := by decide
theorem part86_key : checkState cert (0,[0,3,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part86_checked : part86.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,3,2],[(1,3),(0,3),(0,3)]) () part87 part88 part86_key part87_checked part88_checked
theorem part90_checked : part90.all (fun s _ => checkState cert s) = true := by decide
theorem part91_checked : part91.all (fun s _ => checkState cert s) = true := by decide
theorem part89_key : checkState cert (0,[0,4],[(0,2),(2,3),(0,3),(0,3)]) = true := by decide
theorem part89_checked : part89.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,4],[(0,2),(2,3),(0,3),(0,3)]) () part90 part91 part89_key part90_checked part91_checked
theorem part85_key : checkState cert (0,[0,3,2,1,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part85_checked : part85.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,3,2,1,2],[(1,3),(0,3),(0,3)]) () part86 part89 part85_key part86_checked part89_checked
theorem part94_checked : part94.all (fun s _ => checkState cert s) = true := by decide
theorem part95_checked : part95.all (fun s _ => checkState cert s) = true := by decide
theorem part93_key : checkState cert (0,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part93_checked : part93.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part94 part95 part93_key part94_checked part95_checked
theorem part97_checked : part97.all (fun s _ => checkState cert s) = true := by decide
theorem part98_checked : part98.all (fun s _ => checkState cert s) = true := by decide
theorem part96_key : checkState cert (0,[1,0,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part96_checked : part96.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,0,2],[(0,3),(0,3),(0,3),(0,1)]) () part97 part98 part96_key part97_checked part98_checked
theorem part92_key : checkState cert (0,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part92_checked : part92.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part93 part96 part92_key part93_checked part96_checked
theorem part84_key : checkState cert (0,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part84_checked : part84.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) () part85 part92 part84_key part85_checked part92_checked
theorem part68_key : checkState cert (0,[0,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part68_checked : part68.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2],[(1,3),(0,3),(0,3)]) () part69 part84 part68_key part69_checked part84_checked
theorem part103_checked : part103.all (fun s _ => checkState cert s) = true := by decide
theorem part104_checked : part104.all (fun s _ => checkState cert s) = true := by decide
theorem part102_key : checkState cert (0,[1,0,3,2,1],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part102_checked : part102.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,0,3,2,1],[(0,3),(0,3),(0,1)]) () part103 part104 part102_key part103_checked part104_checked
theorem part106_checked : part106.all (fun s _ => checkState cert s) = true := by decide
theorem part107_checked : part107.all (fun s _ => checkState cert s) = true := by decide
theorem part105_key : checkState cert (0,[1,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part105_checked : part105.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2],[(0,3),(0,3),(0,3),(0,3)]) () part106 part107 part105_key part106_checked part107_checked
theorem part101_key : checkState cert (0,[1,2],[(0,3),(0,1)]) = true := by decide
theorem part101_checked : part101.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2],[(0,3),(0,1)]) () part102 part105 part101_key part102_checked part105_checked
theorem part110_checked : part110.all (fun s _ => checkState cert s) = true := by decide
theorem part111_checked : part111.all (fun s _ => checkState cert s) = true := by decide
theorem part109_key : checkState cert (0,[1,2,1,2],[(0,3),(0,3)]) = true := by decide
theorem part109_checked : part109.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2,1,2],[(0,3),(0,3)]) () part110 part111 part109_key part110_checked part111_checked
theorem part113_checked : part113.all (fun s _ => checkState cert s) = true := by decide
theorem part114_checked : part114.all (fun s _ => checkState cert s) = true := by decide
theorem part112_key : checkState cert (0,[1,2,1,2],[(4,3),(0,3),(0,3)]) = true := by decide
theorem part112_checked : part112.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2,1,2],[(4,3),(0,3),(0,3)]) () part113 part114 part112_key part113_checked part114_checked
theorem part108_key : checkState cert (0,[1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part108_checked : part108.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part109 part112 part108_key part109_checked part112_checked
theorem part100_key : checkState cert (0,[1,2],[(4,3),(0,3),(0,2)]) = true := by decide
theorem part100_checked : part100.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2],[(4,3),(0,3),(0,2)]) () part101 part108 part100_key part101_checked part108_checked
theorem part118_checked : part118.all (fun s _ => checkState cert s) = true := by decide
theorem part119_checked : part119.all (fun s _ => checkState cert s) = true := by decide
theorem part117_key : checkState cert (0,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part117_checked : part117.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part118 part119 part117_key part118_checked part119_checked
theorem part121_checked : part121.all (fun s _ => checkState cert s) = true := by decide
theorem part122_checked : part122.all (fun s _ => checkState cert s) = true := by decide
theorem part120_key : checkState cert (0,[1,4],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part120_checked : part120.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,4],[(0,3),(0,3),(0,2)]) () part121 part122 part120_key part121_checked part122_checked
theorem part116_key : checkState cert (0,[1,2,1,2,1],[(4,3),(0,3),(0,3)]) = true := by decide
theorem part116_checked : part116.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2,1,2,1],[(4,3),(0,3),(0,3)]) () part117 part120 part116_key part117_checked part120_checked
theorem part125_checked : part125.all (fun s _ => checkState cert s) = true := by decide
theorem part126_checked : part126.all (fun s _ => checkState cert s) = true := by decide
theorem part124_key : checkState cert (0,[1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part124_checked : part124.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part125 part126 part124_key part125_checked part126_checked
theorem part128_checked : part128.all (fun s _ => checkState cert s) = true := by decide
theorem part129_checked : part129.all (fun s _ => checkState cert s) = true := by decide
theorem part127_key : checkState cert (0,[2],[(0,3),(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part127_checked : part127.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2],[(0,3),(1,3),(0,3),(0,3),(0,2)]) () part128 part129 part127_key part128_checked part129_checked
theorem part123_key : checkState cert (0,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part123_checked : part123.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part124 part127 part123_key part124_checked part127_checked
theorem part115_key : checkState cert (0,[1,5,2],[(0,3),(0,3)]) = true := by decide
theorem part115_checked : part115.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,5,2],[(0,3),(0,3)]) () part116 part123 part115_key part116_checked part123_checked
theorem part99_key : checkState cert (0,[1,2,1,2,1],[(0,3),(0,3)]) = true := by decide
theorem part99_checked : part99.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,2,1,2,1],[(0,3),(0,3)]) () part100 part115 part99_key part100_checked part115_checked
theorem part67_key : checkState cert (0,[1,0,3,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part67_checked : part67.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[1,0,3,2],[(0,3),(0,3),(0,2)]) () part68 part99 part67_key part68_checked part99_checked
theorem part3_key : checkState cert (0,[0,1,2],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part3_checked : part3.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,1,2],[(2,3),(0,3),(0,3),(0,3)]) () part4 part67 part3_key part4_checked part67_checked
theorem part136_checked : part136.all (fun s _ => checkState cert s) = true := by decide
theorem part137_checked : part137.all (fun s _ => checkState cert s) = true := by decide
theorem part135_key : checkState cert (0,[2],[(2,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part135_checked : part135.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2],[(2,3),(0,3),(0,3),(0,1)]) () part136 part137 part135_key part136_checked part137_checked
theorem part139_checked : part139.all (fun s _ => checkState cert s) = true := by decide
theorem part140_checked : part140.all (fun s _ => checkState cert s) = true := by decide
theorem part138_key : checkState cert (0,[2,1,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part138_checked : part138.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,1,2],[(1,3),(0,3),(0,3)]) () part139 part140 part138_key part139_checked part140_checked
theorem part134_key : checkState cert (0,[2],[(7,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part134_checked : part134.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2],[(7,3),(0,3),(0,3),(0,1)]) () part135 part138 part134_key part135_checked part138_checked
theorem part143_checked : part143.all (fun s _ => checkState cert s) = true := by decide
theorem part144_checked : part144.all (fun s _ => checkState cert s) = true := by decide
theorem part142_key : checkState cert (0,[2,1,2,1,2],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part142_checked : part142.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,1,2,1,2],[(1,3),(0,3),(0,2)]) () part143 part144 part142_key part143_checked part144_checked
theorem part146_checked : part146.all (fun s _ => checkState cert s) = true := by decide
theorem part147_checked : part147.all (fun s _ => checkState cert s) = true := by decide
theorem part145_key : checkState cert (0,[3,2],[(2,3),(0,3),(0,2)]) = true := by decide
theorem part145_checked : part145.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[3,2],[(2,3),(0,3),(0,2)]) () part146 part147 part145_key part146_checked part147_checked
theorem part141_key : checkState cert (0,[2,1,2,1,2],[(7,3),(0,3),(0,2)]) = true := by decide
theorem part141_checked : part141.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,1,2,1,2],[(7,3),(0,3),(0,2)]) () part142 part145 part141_key part142_checked part145_checked
theorem part133_key : checkState cert (0,[2,1,2],[(7,3),(0,3),(0,3)]) = true := by decide
theorem part133_checked : part133.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,1,2],[(7,3),(0,3),(0,3)]) () part134 part141 part133_key part134_checked part141_checked
theorem part151_checked : part151.all (fun s _ => checkState cert s) = true := by decide
theorem part152_checked : part152.all (fun s _ => checkState cert s) = true := by decide
theorem part150_key : checkState cert (0,[3,2,1,2,1],[(2,3),(0,3),(0,1)]) = true := by decide
theorem part150_checked : part150.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[3,2,1,2,1],[(2,3),(0,3),(0,1)]) () part151 part152 part150_key part151_checked part152_checked
theorem part154_checked : part154.all (fun s _ => checkState cert s) = true := by decide
theorem part155_checked : part155.all (fun s _ => checkState cert s) = true := by decide
theorem part153_key : checkState cert (0,[4],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part153_checked : part153.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4],[(1,3),(0,3),(0,2)]) () part154 part155 part153_key part154_checked part155_checked
theorem part149_key : checkState cert (0,[4],[(0,3),(2,3),(0,3),(0,1)]) = true := by decide
theorem part149_checked : part149.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4],[(0,3),(2,3),(0,3),(0,1)]) () part150 part153 part149_key part150_checked part153_checked
theorem part158_checked : part158.all (fun s _ => checkState cert s) = true := by decide
theorem part159_checked : part159.all (fun s _ => checkState cert s) = true := by decide
theorem part157_key : checkState cert (0,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3)]) = true := by decide
theorem part157_checked : part157.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,3)]) () part158 part159 part157_key part158_checked part159_checked
theorem part161_checked : part161.all (fun s _ => checkState cert s) = true := by decide
theorem part162_checked : part162.all (fun s _ => checkState cert s) = true := by decide
theorem part160_key : checkState cert (0,[5,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part160_checked : part160.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[5,2,1,2],[(1,3),(0,3),(0,3),(0,1)]) () part161 part162 part160_key part161_checked part162_checked
theorem part156_key : checkState cert (0,[5,2],[(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part156_checked : part156.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[5,2],[(1,3),(0,3),(0,3),(0,1)]) () part157 part160 part156_key part157_checked part160_checked
theorem part148_key : checkState cert (0,[4,1,2],[(0,3),(2,3),(0,3),(0,2)]) = true := by decide
theorem part148_checked : part148.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,1,2],[(0,3),(2,3),(0,3),(0,2)]) () part149 part156 part148_key part149_checked part156_checked
theorem part132_key : checkState cert (0,[3,2,1,2],[(2,3),(0,3),(0,1)]) = true := by decide
theorem part132_checked : part132.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[3,2,1,2],[(2,3),(0,3),(0,1)]) () part133 part148 part132_key part133_checked part148_checked
theorem part167_checked : part167.all (fun s _ => checkState cert s) = true := by decide
theorem part168_checked : part168.all (fun s _ => checkState cert s) = true := by decide
theorem part166_key : checkState cert (1,[],[(1,3),(0,1),(1,3),(0,3),(0,2)]) = true := by decide
theorem part166_checked : part166.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[],[(1,3),(0,1),(1,3),(0,3),(0,2)]) () part167 part168 part166_key part167_checked part168_checked
theorem part170_checked : part170.all (fun s _ => checkState cert s) = true := by decide
theorem part171_checked : part171.all (fun s _ => checkState cert s) = true := by decide
theorem part169_key : checkState cert (1,[],[(5,3),(0,3),(0,2)]) = true := by decide
theorem part169_checked : part169.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[],[(5,3),(0,3),(0,2)]) () part170 part171 part169_key part170_checked part171_checked
theorem part165_key : checkState cert (1,[],[(3,3),(0,3),(0,2)]) = true := by decide
theorem part165_checked : part165.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[],[(3,3),(0,3),(0,2)]) () part166 part169 part165_key part166_checked part169_checked
theorem part174_checked : part174.all (fun s _ => checkState cert s) = true := by decide
theorem part175_checked : part175.all (fun s _ => checkState cert s) = true := by decide
theorem part173_key : checkState cert (1,[0,0,1,2],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part173_checked : part173.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,0,1,2],[(1,3),(0,3),(0,2)]) () part174 part175 part173_key part174_checked part175_checked
theorem part177_checked : part177.all (fun s _ => checkState cert s) = true := by decide
theorem part178_checked : part178.all (fun s _ => checkState cert s) = true := by decide
theorem part176_key : checkState cert (1,[0,0,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part176_checked : part176.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,0,2],[(0,3),(0,3),(0,2)]) () part177 part178 part176_key part177_checked part178_checked
theorem part172_key : checkState cert (1,[0,0,1,2,1],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part172_checked : part172.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,0,1,2,1],[(1,3),(0,3),(0,2)]) () part173 part176 part172_key part173_checked part176_checked
theorem part164_key : checkState cert (1,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part164_checked : part164.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) () part165 part172 part164_key part165_checked part172_checked
theorem part182_checked : part182.all (fun s _ => checkState cert s) = true := by decide
theorem part183_checked : part183.all (fun s _ => checkState cert s) = true := by decide
theorem part181_key : checkState cert (1,[0,0,3,2,1],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part181_checked : part181.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,0,3,2,1],[(0,3),(0,3),(0,1)]) () part182 part183 part181_key part182_checked part183_checked
theorem part185_checked : part185.all (fun s _ => checkState cert s) = true := by decide
theorem part186_checked : part186.all (fun s _ => checkState cert s) = true := by decide
theorem part184_key : checkState cert (1,[0,1,2],[(3,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part184_checked : part184.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,1,2],[(3,3),(0,3),(0,3),(0,1)]) () part185 part186 part184_key part185_checked part186_checked
theorem part180_key : checkState cert (1,[0,1,2],[(3,3),(0,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part180_checked : part180.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,1,2],[(3,3),(0,1),(2,3),(0,3),(0,1)]) () part181 part184 part180_key part181_checked part184_checked
theorem part189_checked : part189.all (fun s _ => checkState cert s) = true := by decide
theorem part190_checked : part190.all (fun s _ => checkState cert s) = true := by decide
theorem part188_key : checkState cert (1,[0,1,2,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part188_checked : part188.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,1,2,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) () part189 part190 part188_key part189_checked part190_checked
theorem part192_checked : part192.all (fun s _ => checkState cert s) = true := by decide
theorem part193_checked : part193.all (fun s _ => checkState cert s) = true := by decide
theorem part191_key : checkState cert (1,[0,2],[(1,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part191_checked : part191.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,2],[(1,3),(0,3),(0,3),(0,3)]) () part192 part193 part191_key part192_checked part193_checked
theorem part187_key : checkState cert (1,[0,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part187_checked : part187.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,2],[(0,3),(0,3),(0,3),(0,3)]) () part188 part191 part187_key part188_checked part191_checked
theorem part179_key : checkState cert (1,[0,1,2,1,2],[(3,3),(0,2)]) = true := by decide
theorem part179_checked : part179.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,1,2,1,2],[(3,3),(0,2)]) () part180 part187 part179_key part180_checked part187_checked
theorem part163_key : checkState cert (1,[0,0,3,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part163_checked : part163.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,0,3,2],[(0,3),(0,3),(0,1)]) () part164 part179 part163_key part164_checked part179_checked
theorem part131_key : checkState cert (0,[5,2,1,2,1],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part131_checked : part131.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[5,2,1,2,1],[(1,3),(0,3),(0,3)]) () part132 part163 part131_key part132_checked part163_checked
theorem part199_checked : part199.all (fun s _ => checkState cert s) = true := by decide
theorem part200_checked : part200.all (fun s _ => checkState cert s) = true := by decide
theorem part198_key : checkState cert (1,[0,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part198_checked : part198.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part199 part200 part198_key part199_checked part200_checked
theorem part202_checked : part202.all (fun s _ => checkState cert s) = true := by decide
theorem part203_checked : part203.all (fun s _ => checkState cert s) = true := by decide
theorem part201_key : checkState cert (1,[0,2,1,2,1],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part201_checked : part201.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,2,1,2,1],[(0,3),(0,3),(0,3)]) () part202 part203 part201_key part202_checked part203_checked
theorem part197_key : checkState cert (1,[0,2,1,2],[(6,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part197_checked : part197.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,2,1,2],[(6,3),(0,3),(0,3),(0,1)]) () part198 part201 part197_key part198_checked part201_checked
theorem part206_checked : part206.all (fun s _ => checkState cert s) = true := by decide
theorem part207_checked : part207.all (fun s _ => checkState cert s) = true := by decide
theorem part205_key : checkState cert (1,[0,3,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part205_checked : part205.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,3,2],[(1,3),(0,3),(0,3)]) () part206 part207 part205_key part206_checked part207_checked
theorem part209_checked : part209.all (fun s _ => checkState cert s) = true := by decide
theorem part210_checked : part210.all (fun s _ => checkState cert s) = true := by decide
theorem part208_key : checkState cert (1,[0,4],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part208_checked : part208.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,4],[(0,3),(0,3),(0,3)]) () part209 part210 part208_key part209_checked part210_checked
theorem part204_key : checkState cert (1,[0,3,2,1,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part204_checked : part204.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,3,2,1,2],[(1,3),(0,3),(0,3)]) () part205 part208 part204_key part205_checked part208_checked
theorem part196_key : checkState cert (1,[0,2,1,2,1],[(6,3),(0,3),(0,3)]) = true := by decide
theorem part196_checked : part196.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,2,1,2,1],[(6,3),(0,3),(0,3)]) () part197 part204 part196_key part197_checked part204_checked
theorem part214_checked : part214.all (fun s _ => checkState cert s) = true := by decide
theorem part215_checked : part215.all (fun s _ => checkState cert s) = true := by decide
theorem part213_key : checkState cert (1,[0,5,2,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part213_checked : part213.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,5,2,1,2],[(0,3),(0,3),(0,2)]) () part214 part215 part213_key part214_checked part215_checked
theorem part217_checked : part217.all (fun s _ => checkState cert s) = true := by decide
theorem part218_checked : part218.all (fun s _ => checkState cert s) = true := by decide
theorem part216_key : checkState cert (1,[1],[(2,3),(0,3),(0,1)]) = true := by decide
theorem part216_checked : part216.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1],[(2,3),(0,3),(0,1)]) () part217 part218 part216_key part217_checked part218_checked
theorem part212_key : checkState cert (1,[1],[(0,3),(0,1),(1,3),(0,3),(0,1)]) = true := by decide
theorem part212_checked : part212.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1],[(0,3),(0,1),(1,3),(0,3),(0,1)]) () part213 part216 part212_key part213_checked part216_checked
theorem part221_checked : part221.all (fun s _ => checkState cert s) = true := by decide
theorem part222_checked : part222.all (fun s _ => checkState cert s) = true := by decide
theorem part220_key : checkState cert (1,[1,0,1,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part220_checked : part220.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,0,1,2],[(0,3),(0,3),(0,1)]) () part221 part222 part220_key part221_checked part222_checked
theorem part224_checked : part224.all (fun s _ => checkState cert s) = true := by decide
theorem part225_checked : part225.all (fun s _ => checkState cert s) = true := by decide
theorem part223_key : checkState cert (1,[1,1,2],[(2,3),(0,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part223_checked : part223.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,1,2],[(2,3),(0,1),(2,3),(0,3),(0,1)]) () part224 part225 part223_key part224_checked part225_checked
theorem part219_key : checkState cert (1,[1,0,1,2,1],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part219_checked : part219.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,0,1,2,1],[(0,3),(0,3),(0,1)]) () part220 part223 part219_key part220_checked part223_checked
theorem part211_key : checkState cert (1,[1],[(4,3),(0,3),(0,1)]) = true := by decide
theorem part211_checked : part211.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1],[(4,3),(0,3),(0,1)]) () part212 part219 part211_key part212_checked part219_checked
theorem part195_key : checkState cert (1,[0,5,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part195_checked : part195.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,5,2],[(0,3),(0,3),(0,2)]) () part196 part211 part195_key part196_checked part211_checked
theorem part230_checked : part230.all (fun s _ => checkState cert s) = true := by decide
theorem part231_checked : part231.all (fun s _ => checkState cert s) = true := by decide
theorem part229_key : checkState cert (1,[1,1,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,3)]) = true := by decide
theorem part229_checked : part229.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,1,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,3)]) () part230 part231 part229_key part230_checked part231_checked
theorem part233_checked : part233.all (fun s _ => checkState cert s) = true := by decide
theorem part234_checked : part234.all (fun s _ => checkState cert s) = true := by decide
theorem part232_key : checkState cert (1,[1,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part232_checked : part232.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,2],[(0,3),(0,3),(0,3),(0,3)]) () part233 part234 part232_key part233_checked part234_checked
theorem part228_key : checkState cert (1,[1,1,2,1,2],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part228_checked : part228.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,1,2,1,2],[(2,3),(0,3),(0,3),(0,3)]) () part229 part232 part228_key part229_checked part232_checked
theorem part237_checked : part237.all (fun s _ => checkState cert s) = true := by decide
theorem part238_checked : part238.all (fun s _ => checkState cert s) = true := by decide
theorem part236_key : checkState cert (1,[1,2,1,2],[(5,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part236_checked : part236.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,2,1,2],[(5,3),(0,3),(0,3),(0,3)]) () part237 part238 part236_key part237_checked part238_checked
theorem part240_checked : part240.all (fun s _ => checkState cert s) = true := by decide
theorem part241_checked : part241.all (fun s _ => checkState cert s) = true := by decide
theorem part239_key : checkState cert (1,[1,3,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part239_checked : part239.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,3,2],[(0,3),(0,3),(0,3),(0,3)]) () part240 part241 part239_key part240_checked part241_checked
theorem part235_key : checkState cert (1,[1,2,1,2,1],[(5,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part235_checked : part235.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,2,1,2,1],[(5,3),(0,3),(0,3),(0,3)]) () part236 part239 part235_key part236_checked part239_checked
theorem part227_key : checkState cert (1,[1,2],[(5,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part227_checked : part227.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,2],[(5,3),(0,3),(0,3),(0,3)]) () part228 part235 part227_key part228_checked part235_checked
theorem part245_checked : part245.all (fun s _ => checkState cert s) = true := by decide
theorem part246_checked : part246.all (fun s _ => checkState cert s) = true := by decide
theorem part244_key : checkState cert (1,[2],[(1,3),(0,3),(0,1)]) = true := by decide
theorem part244_checked : part244.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2],[(1,3),(0,3),(0,1)]) () part245 part246 part244_key part245_checked part246_checked
theorem part248_checked : part248.all (fun s _ => checkState cert s) = true := by decide
theorem part249_checked : part249.all (fun s _ => checkState cert s) = true := by decide
theorem part247_key : checkState cert (1,[2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part247_checked : part247.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) () part248 part249 part247_key part248_checked part249_checked
theorem part243_key : checkState cert (1,[2],[(3,3),(0,3),(0,1)]) = true := by decide
theorem part243_checked : part243.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2],[(3,3),(0,3),(0,1)]) () part244 part247 part243_key part244_checked part247_checked
theorem part252_checked : part252.all (fun s _ => checkState cert s) = true := by decide
theorem part253_checked : part253.all (fun s _ => checkState cert s) = true := by decide
theorem part251_key : checkState cert (1,[2,1,2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,3)]) = true := by decide
theorem part251_checked : part251.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2,1,2,1,2],[(1,3),(0,1),(2,3),(0,3),(0,3)]) () part252 part253 part251_key part252_checked part253_checked
theorem part255_checked : part255.all (fun s _ => checkState cert s) = true := by decide
theorem part256_checked : part256.all (fun s _ => checkState cert s) = true := by decide
theorem part254_key : checkState cert (1,[2,2],[(4,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part254_checked : part254.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2,2],[(4,3),(0,3),(0,3),(0,3)]) () part255 part256 part254_key part255_checked part256_checked
theorem part250_key : checkState cert (1,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part250_checked : part250.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2,1,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) () part251 part254 part250_key part251_checked part254_checked
theorem part242_key : checkState cert (1,[2,1,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part242_checked : part242.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2,1,2],[(1,3),(0,3),(0,3)]) () part243 part250 part242_key part243_checked part250_checked
theorem part226_key : checkState cert (1,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part226_checked : part226.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,3,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part227 part242 part226_key part227_checked part242_checked
theorem part194_key : checkState cert (1,[1,1,2],[(2,3),(0,3),(0,3)]) = true := by decide
theorem part194_checked : part194.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[1,1,2],[(2,3),(0,3),(0,3)]) () part195 part226 part194_key part195_checked part226_checked
theorem part130_key : checkState cert (1,[0,2],[(6,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part130_checked : part130.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[0,2],[(6,3),(0,3),(0,3),(0,2)]) () part131 part194 part130_key part131_checked part194_checked
theorem part2_key : checkState cert (0,[2],[(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part2_checked : part2.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2],[(1,3),(0,3),(0,3),(0,1)]) () part3 part130 part2_key part3_checked part130_checked
theorem part264_checked : part264.all (fun s _ => checkState cert s) = true := by decide
theorem part265_checked : part265.all (fun s _ => checkState cert s) = true := by decide
theorem part263_key : checkState cert (1,[2,2,1,2,1],[(4,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part263_checked : part263.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2,2,1,2,1],[(4,3),(0,3),(0,3),(0,2)]) () part264 part265 part263_key part264_checked part265_checked
theorem part267_checked : part267.all (fun s _ => checkState cert s) = true := by decide
theorem part268_checked : part268.all (fun s _ => checkState cert s) = true := by decide
theorem part266_key : checkState cert (1,[3],[(2,3),(0,3),(0,1)]) = true := by decide
theorem part266_checked : part266.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[3],[(2,3),(0,3),(0,1)]) () part267 part268 part266_key part267_checked part268_checked
theorem part262_key : checkState cert (1,[3],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part262_checked : part262.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[3],[(0,3),(0,3),(0,1)]) () part263 part266 part262_key part263_checked part266_checked
theorem part271_checked : part271.all (fun s _ => checkState cert s) = true := by decide
theorem part272_checked : part272.all (fun s _ => checkState cert s) = true := by decide
theorem part270_key : checkState cert (1,[3,1,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part270_checked : part270.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[3,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part271 part272 part270_key part271_checked part272_checked
theorem part274_checked : part274.all (fun s _ => checkState cert s) = true := by decide
theorem part275_checked : part275.all (fun s _ => checkState cert s) = true := by decide
theorem part273_key : checkState cert (1,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part273_checked : part273.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part274 part275 part273_key part274_checked part275_checked
theorem part269_key : checkState cert (1,[3,1,2,1,2],[(0,3),(0,2)]) = true := by decide
theorem part269_checked : part269.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[3,1,2,1,2],[(0,3),(0,2)]) () part270 part273 part269_key part270_checked part273_checked
theorem part261_key : checkState cert (1,[3,1,2],[(0,3),(0,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part261_checked : part261.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[3,1,2],[(0,3),(0,1),(2,3),(0,3),(0,1)]) () part262 part269 part261_key part262_checked part269_checked
theorem part279_checked : part279.all (fun s _ => checkState cert s) = true := by decide
theorem part280_checked : part280.all (fun s _ => checkState cert s) = true := by decide
theorem part278_key : checkState cert (1,[3,2,1,2],[(3,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part278_checked : part278.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[3,2,1,2],[(3,3),(0,3),(0,3),(0,3)]) () part279 part280 part278_key part279_checked part280_checked
theorem part282_checked : part282.all (fun s _ => checkState cert s) = true := by decide
theorem part283_checked : part283.all (fun s _ => checkState cert s) = true := by decide
theorem part281_key : checkState cert (1,[4],[(1,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part281_checked : part281.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[4],[(1,3),(0,3),(0,3),(0,3)]) () part282 part283 part281_key part282_checked part283_checked
theorem part277_key : checkState cert (1,[3,2,1,2,1],[(3,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part277_checked : part277.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[3,2,1,2,1],[(3,3),(0,3),(0,3),(0,3)]) () part278 part281 part277_key part278_checked part281_checked
theorem part286_checked : part286.all (fun s _ => checkState cert s) = true := by decide
theorem part287_checked : part287.all (fun s _ => checkState cert s) = true := by decide
theorem part285_key : checkState cert (1,[4,2,1,2],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part285_checked : part285.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[4,2,1,2],[(2,3),(0,3),(0,3),(0,3)]) () part286 part287 part285_key part286_checked part287_checked
theorem part289_checked : part289.all (fun s _ => checkState cert s) = true := by decide
theorem part290_checked : part290.all (fun s _ => checkState cert s) = true := by decide
theorem part288_key : checkState cert (1,[5],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part288_checked : part288.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[5],[(0,3),(0,3),(0,3),(0,3)]) () part289 part290 part288_key part289_checked part290_checked
theorem part284_key : checkState cert (1,[4,2,1,2,1],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part284_checked : part284.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[4,2,1,2,1],[(2,3),(0,3),(0,3),(0,3)]) () part285 part288 part284_key part285_checked part288_checked
theorem part276_key : checkState cert (1,[4,2],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part276_checked : part276.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[4,2],[(2,3),(0,3),(0,3),(0,3)]) () part277 part284 part276_key part277_checked part284_checked
theorem part260_key : checkState cert (1,[3,2],[(3,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part260_checked : part260.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[3,2],[(3,3),(0,3),(0,3),(0,3)]) () part261 part276 part260_key part261_checked part276_checked
theorem part295_checked : part295.all (fun s _ => checkState cert s) = true := by decide
theorem part296_checked : part296.all (fun s _ => checkState cert s) = true := by decide
theorem part294_key : checkState cert (1,[5,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part294_checked : part294.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[5,2,1,2],[(1,3),(0,3),(0,3),(0,2)]) () part295 part296 part294_key part295_checked part296_checked
theorem part298_checked : part298.all (fun s _ => checkState cert s) = true := by decide
theorem part299_checked : part299.all (fun s _ => checkState cert s) = true := by decide
theorem part297_key : checkState cert (1,[6,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part297_checked : part297.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[6,2],[(0,3),(0,3),(0,3),(0,2)]) () part298 part299 part297_key part298_checked part299_checked
theorem part293_key : checkState cert (1,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part293_checked : part293.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[5,2,1,2,1],[(1,3),(0,3),(0,3),(0,2)]) () part294 part297 part293_key part294_checked part297_checked
theorem part302_checked : part302.all (fun s _ => checkState cert s) = true := by decide
theorem part303_checked : part303.all (fun s _ => checkState cert s) = true := by decide
theorem part301_key : checkState cert (1,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part301_checked : part301.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) () part302 part303 part301_key part302_checked part303_checked
theorem part305_checked : part305.all (fun s _ => checkState cert s) = true := by decide
theorem part306_checked : part306.all (fun s _ => checkState cert s) = true := by decide
theorem part304_key : checkState cert (2,[1],[(3,3),(0,3),(0,3)]) = true := by decide
theorem part304_checked : part304.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1],[(3,3),(0,3),(0,3)]) () part305 part306 part304_key part305_checked part306_checked
theorem part300_key : checkState cert (2,[1],[(1,3),(0,1),(1,3),(0,3),(0,3)]) = true := by decide
theorem part300_checked : part300.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1],[(1,3),(0,1),(1,3),(0,3),(0,3)]) () part301 part304 part300_key part301_checked part304_checked
theorem part292_key : checkState cert (1,[6,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part292_checked : part292.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[6,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part293 part300 part292_key part293_checked part300_checked
theorem part310_checked : part310.all (fun s _ => checkState cert s) = true := by decide
theorem part311_checked : part311.all (fun s _ => checkState cert s) = true := by decide
theorem part309_key : checkState cert (2,[1,0,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part309_checked : part309.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1,0,1,2],[(0,3),(0,3),(0,2)]) () part310 part311 part309_key part310_checked part311_checked
theorem part313_checked : part313.all (fun s _ => checkState cert s) = true := by decide
theorem part314_checked : part314.all (fun s _ => checkState cert s) = true := by decide
theorem part312_key : checkState cert (2,[1,1,2],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part312_checked : part312.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1,1,2],[(1,3),(0,3),(0,2)]) () part313 part314 part312_key part313_checked part314_checked
theorem part308_key : checkState cert (2,[1,0,1,2,1],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part308_checked : part308.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1,0,1,2,1],[(0,3),(0,3),(0,2)]) () part309 part312 part308_key part309_checked part312_checked
theorem part317_checked : part317.all (fun s _ => checkState cert s) = true := by decide
theorem part318_checked : part318.all (fun s _ => checkState cert s) = true := by decide
theorem part316_key : checkState cert (2,[1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part316_checked : part316.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1,2],[(0,3),(0,3),(0,2)]) () part317 part318 part316_key part317_checked part318_checked
theorem part320_checked : part320.all (fun s _ => checkState cert s) = true := by decide
theorem part321_checked : part321.all (fun s _ => checkState cert s) = true := by decide
theorem part319_key : checkState cert (2,[1,3,2,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part319_checked : part319.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1,3,2,1,2],[(0,3),(0,3),(0,2)]) () part320 part321 part319_key part320_checked part321_checked
theorem part315_key : checkState cert (2,[1,3,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part315_checked : part315.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1,3,2],[(0,3),(0,3),(0,2)]) () part316 part319 part315_key part316_checked part319_checked
theorem part307_key : checkState cert (2,[1,1,2,1,2],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part307_checked : part307.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1,1,2,1,2],[(1,3),(0,3),(0,2)]) () part308 part315 part307_key part308_checked part315_checked
theorem part291_key : checkState cert (2,[1],[(5,3),(0,3),(0,2)]) = true := by decide
theorem part291_checked : part291.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[1],[(5,3),(0,3),(0,2)]) () part292 part307 part291_key part292_checked part307_checked
theorem part259_key : checkState cert (1,[5,2],[(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part259_checked : part259.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[5,2],[(1,3),(0,3),(0,3),(0,2)]) () part260 part291 part259_key part260_checked part291_checked
theorem part327_checked : part327.all (fun s _ => checkState cert s) = true := by decide
theorem part328_checked : part328.all (fun s _ => checkState cert s) = true := by decide
theorem part326_key : checkState cert (2,[2,2],[(3,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part326_checked : part326.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[2,2],[(3,3),(0,3),(0,3),(0,1)]) () part327 part328 part326_key part327_checked part328_checked
theorem part330_checked : part330.all (fun s _ => checkState cert s) = true := by decide
theorem part331_checked : part331.all (fun s _ => checkState cert s) = true := by decide
theorem part329_key : checkState cert (2,[2,2,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part329_checked : part329.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[2,2,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) () part330 part331 part329_key part330_checked part331_checked
theorem part325_key : checkState cert (2,[2,2,1,2],[(3,3),(0,2)]) = true := by decide
theorem part325_checked : part325.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[2,2,1,2],[(3,3),(0,2)]) () part326 part329 part325_key part326_checked part329_checked
theorem part334_checked : part334.all (fun s _ => checkState cert s) = true := by decide
theorem part335_checked : part335.all (fun s _ => checkState cert s) = true := by decide
theorem part333_key : checkState cert (2,[3],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part333_checked : part333.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3],[(0,3),(0,3),(0,2)]) () part334 part335 part333_key part334_checked part335_checked
theorem part337_checked : part337.all (fun s _ => checkState cert s) = true := by decide
theorem part338_checked : part338.all (fun s _ => checkState cert s) = true := by decide
theorem part336_key : checkState cert (2,[3],[(6,3),(0,3),(0,2)]) = true := by decide
theorem part336_checked : part336.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3],[(6,3),(0,3),(0,2)]) () part337 part338 part336_key part337_checked part338_checked
theorem part332_key : checkState cert (2,[3],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part332_checked : part332.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3],[(1,3),(0,3),(0,2)]) () part333 part336 part332_key part333_checked part336_checked
theorem part324_key : checkState cert (2,[2,2,1,2,1],[(3,3),(0,3),(0,3)]) = true := by decide
theorem part324_checked : part324.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[2,2,1,2,1],[(3,3),(0,3),(0,3)]) () part325 part332 part324_key part325_checked part332_checked
theorem part342_checked : part342.all (fun s _ => checkState cert s) = true := by decide
theorem part343_checked : part343.all (fun s _ => checkState cert s) = true := by decide
theorem part341_key : checkState cert (2,[3,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part341_checked : part341.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3,1,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part342 part343 part341_key part342_checked part343_checked
theorem part345_checked : part345.all (fun s _ => checkState cert s) = true := by decide
theorem part346_checked : part346.all (fun s _ => checkState cert s) = true := by decide
theorem part344_key : checkState cert (2,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part344_checked : part344.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3,1,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part345 part346 part344_key part345_checked part346_checked
theorem part340_key : checkState cert (2,[3,1,2],[(6,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part340_checked : part340.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3,1,2],[(6,3),(0,3),(0,3),(0,3),(0,1)]) () part341 part344 part340_key part341_checked part344_checked
theorem part349_checked : part349.all (fun s _ => checkState cert s) = true := by decide
theorem part350_checked : part350.all (fun s _ => checkState cert s) = true := by decide
theorem part348_key : checkState cert (2,[4,2],[(1,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part348_checked : part348.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[4,2],[(1,3),(0,3),(0,3),(0,3)]) () part349 part350 part348_key part349_checked part350_checked
theorem part352_checked : part352.all (fun s _ => checkState cert s) = true := by decide
theorem part353_checked : part353.all (fun s _ => checkState cert s) = true := by decide
theorem part351_key : checkState cert (2,[4,2,1,2,1],[(1,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part351_checked : part351.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[4,2,1,2,1],[(1,3),(0,3),(0,3),(0,3)]) () part352 part353 part351_key part352_checked part353_checked
theorem part347_key : checkState cert (2,[4,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part347_checked : part347.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[4,2,1,2],[(1,3),(0,3),(0,3),(0,3)]) () part348 part351 part347_key part348_checked part351_checked
theorem part339_key : checkState cert (2,[3,1,2,1,2],[(6,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part339_checked : part339.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3,1,2,1,2],[(6,3),(0,3),(0,3),(0,3)]) () part340 part347 part339_key part340_checked part347_checked
theorem part323_key : checkState cert (2,[3,1,2],[(0,3),(0,2)]) = true := by decide
theorem part323_checked : part323.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[3,1,2],[(0,3),(0,2)]) () part324 part339 part323_key part324_checked part339_checked
theorem part358_checked : part358.all (fun s _ => checkState cert s) = true := by decide
theorem part359_checked : part359.all (fun s _ => checkState cert s) = true := by decide
theorem part357_key : checkState cert (2,[6,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part357_checked : part357.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[6,2],[(0,3),(0,3),(0,3),(0,2)]) () part358 part359 part357_key part358_checked part359_checked
theorem part361_checked : part361.all (fun s _ => checkState cert s) = true := by decide
theorem part362_checked : part362.all (fun s _ => checkState cert s) = true := by decide
theorem part360_key : checkState cert (2,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part360_checked : part360.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[6,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) () part361 part362 part360_key part361_checked part362_checked
theorem part356_key : checkState cert (2,[6,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part356_checked : part356.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[6,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part357 part360 part356_key part357_checked part360_checked
theorem part365_checked : part365.all (fun s _ => checkState cert s) = true := by decide
theorem part366_checked : part366.all (fun s _ => checkState cert s) = true := by decide
theorem part364_key : checkState cert (3,[1,0,0,0,0],[(0,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part364_checked : part364.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,0,0],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part365 part366 part364_key part365_checked part366_checked
theorem part368_checked : part368.all (fun s _ => checkState cert s) = true := by decide
theorem part369_checked : part369.all (fun s _ => checkState cert s) = true := by decide
theorem part367_key : checkState cert (3,[1,0,0,1,0],[(0,3)]) = true := by decide
theorem part367_checked : part367.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,1,0],[(0,3)]) () part368 part369 part367_key part368_checked part369_checked
theorem part363_key : checkState cert (3,[1,0,0,0,1],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part363_checked : part363.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,0,1],[(0,3),(0,3),(0,1)]) () part364 part367 part363_key part364_checked part367_checked
theorem part355_key : checkState cert (3,[1,0,0,0,0],[(0,3),(0,2)]) = true := by decide
theorem part355_checked : part355.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,0,0],[(0,3),(0,2)]) () part356 part363 part355_key part356_checked part363_checked
theorem part373_checked : part373.all (fun s _ => checkState cert s) = true := by decide
theorem part374_checked : part374.all (fun s _ => checkState cert s) = true := by decide
theorem part372_key : checkState cert (3,[1,0,0,1,2],[(0,3),(0,2)]) = true := by decide
theorem part372_checked : part372.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,1,2],[(0,3),(0,2)]) () part373 part374 part372_key part373_checked part374_checked
theorem part376_checked : part376.all (fun s _ => checkState cert s) = true := by decide
theorem part377_checked : part377.all (fun s _ => checkState cert s) = true := by decide
theorem part375_key : checkState cert (3,[1,0,0,1,4],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part375_checked : part375.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,1,4],[(0,3),(0,3),(0,2)]) () part376 part377 part375_key part376_checked part377_checked
theorem part371_key : checkState cert (3,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part371_checked : part371.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part372 part375 part371_key part372_checked part375_checked
theorem part380_checked : part380.all (fun s _ => checkState cert s) = true := by decide
theorem part381_checked : part381.all (fun s _ => checkState cert s) = true := by decide
theorem part379_key : checkState cert (3,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part379_checked : part379.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,1)]) () part380 part381 part379_key part380_checked part381_checked
theorem part383_checked : part383.all (fun s _ => checkState cert s) = true := by decide
theorem part384_checked : part384.all (fun s _ => checkState cert s) = true := by decide
theorem part382_key : checkState cert (3,[1,0,1,0,2],[(0,3),(0,1)]) = true := by decide
theorem part382_checked : part382.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,0,2],[(0,3),(0,1)]) () part383 part384 part382_key part383_checked part384_checked
theorem part378_key : checkState cert (3,[1,0,1,0,0],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part378_checked : part378.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,0,0],[(0,3),(0,3),(0,1)]) () part379 part382 part378_key part379_checked part382_checked
theorem part370_key : checkState cert (3,[1,0,0,1,5],[(0,3)]) = true := by decide
theorem part370_checked : part370.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,1,5],[(0,3)]) () part371 part378 part370_key part371_checked part378_checked
theorem part354_key : checkState cert (3,[1,0,0,1,0],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part354_checked : part354.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,0,1,0],[(0,3),(0,3),(0,3)]) () part355 part370 part354_key part355_checked part370_checked
theorem part322_key : checkState cert (2,[5],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part322_checked : part322.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[5],[(0,3),(0,3),(0,3),(0,2)]) () part323 part354 part322_key part323_checked part354_checked
theorem part258_key : checkState cert (2,[2,2],[(3,3),(0,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part258_checked : part258.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (2,[2,2],[(3,3),(0,1),(2,3),(0,3),(0,1)]) () part259 part322 part258_key part259_checked part322_checked
theorem part391_checked : part391.all (fun s _ => checkState cert s) = true := by decide
theorem part392_checked : part392.all (fun s _ => checkState cert s) = true := by decide
theorem part390_key : checkState cert (3,[1,0,1,0,3],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part390_checked : part390.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,0,3],[(0,3),(0,3),(0,1)]) () part391 part392 part390_key part391_checked part392_checked
theorem part394_checked : part394.all (fun s _ => checkState cert s) = true := by decide
theorem part395_checked : part395.all (fun s _ => checkState cert s) = true := by decide
theorem part393_key : checkState cert (3,[1,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part393_checked : part393.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part394 part395 part393_key part394_checked part395_checked
theorem part389_key : checkState cert (3,[1,0,1,2],[(0,3)]) = true := by decide
theorem part389_checked : part389.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,2],[(0,3)]) () part390 part393 part389_key part390_checked part393_checked
theorem part398_checked : part398.all (fun s _ => checkState cert s) = true := by decide
theorem part399_checked : part399.all (fun s _ => checkState cert s) = true := by decide
theorem part397_key : checkState cert (3,[1,0,1,4],[(0,3)]) = true := by decide
theorem part397_checked : part397.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,4],[(0,3)]) () part398 part399 part397_key part398_checked part399_checked
theorem part401_checked : part401.all (fun s _ => checkState cert s) = true := by decide
theorem part402_checked : part402.all (fun s _ => checkState cert s) = true := by decide
theorem part400_key : checkState cert (3,[1,0,1,5,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part400_checked : part400.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,5,2],[(0,3),(0,3),(0,1)]) () part401 part402 part400_key part401_checked part402_checked
theorem part396_key : checkState cert (3,[1,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part396_checked : part396.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) () part397 part400 part396_key part397_checked part400_checked
theorem part388_key : checkState cert (3,[1,0,1,2,1],[(0,3),(0,3)]) = true := by decide
theorem part388_checked : part388.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,2,1],[(0,3),(0,3)]) () part389 part396 part388_key part389_checked part396_checked
theorem part406_checked : part406.all (fun s _ => checkState cert s) = true := by decide
theorem part407_checked : part407.all (fun s _ => checkState cert s) = true := by decide
theorem part405_key : checkState cert (3,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part405_checked : part405.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) () part406 part407 part405_key part406_checked part407_checked
theorem part409_checked : part409.all (fun s _ => checkState cert s) = true := by decide
theorem part410_checked : part410.all (fun s _ => checkState cert s) = true := by decide
theorem part408_key : checkState cert (3,[1,1,0,3,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part408_checked : part408.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,0,3,2],[(0,3),(0,3),(0,1)]) () part409 part410 part408_key part409_checked part410_checked
theorem part404_key : checkState cert (3,[1,1,0,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part404_checked : part404.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,0,2],[(0,3),(0,3),(0,3)]) () part405 part408 part404_key part405_checked part408_checked
theorem part413_checked : part413.all (fun s _ => checkState cert s) = true := by decide
theorem part414_checked : part414.all (fun s _ => checkState cert s) = true := by decide
theorem part412_key : checkState cert (3,[1,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part412_checked : part412.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part413 part414 part412_key part413_checked part414_checked
theorem part416_checked : part416.all (fun s _ => checkState cert s) = true := by decide
theorem part417_checked : part417.all (fun s _ => checkState cert s) = true := by decide
theorem part415_key : checkState cert (3,[1,1,4],[(0,3),(0,3)]) = true := by decide
theorem part415_checked : part415.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,4],[(0,3),(0,3)]) () part416 part417 part415_key part416_checked part417_checked
theorem part411_key : checkState cert (3,[1,1,2,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part411_checked : part411.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,2,1,2],[(0,3),(0,3),(0,2)]) () part412 part415 part411_key part412_checked part415_checked
theorem part403_key : checkState cert (3,[1,1,2],[(0,3),(0,1)]) = true := by decide
theorem part403_checked : part403.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,2],[(0,3),(0,1)]) () part404 part411 part403_key part404_checked part411_checked
theorem part387_key : checkState cert (3,[1,1,0,0,1],[(0,3),(0,1)]) = true := by decide
theorem part387_checked : part387.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,0,0,1],[(0,3),(0,1)]) () part388 part403 part387_key part388_checked part403_checked
theorem part422_checked : part422.all (fun s _ => checkState cert s) = true := by decide
theorem part423_checked : part423.all (fun s _ => checkState cert s) = true := by decide
theorem part421_key : checkState cert (3,[1,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part421_checked : part421.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,5,2],[(0,3),(0,3),(0,3),(0,1)]) () part422 part423 part421_key part422_checked part423_checked
theorem part425_checked : part425.all (fun s _ => checkState cert s) = true := by decide
theorem part426_checked : part426.all (fun s _ => checkState cert s) = true := by decide
theorem part424_key : checkState cert (3,[1,2],[(0,1),(1,3),(0,3),(0,2)]) = true := by decide
theorem part424_checked : part424.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,2],[(0,1),(1,3),(0,3),(0,2)]) () part425 part426 part424_key part425_checked part426_checked
theorem part420_key : checkState cert (3,[1,1,5,2,1],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part420_checked : part420.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,5,2,1],[(0,3),(0,3),(0,2)]) () part421 part424 part420_key part421_checked part424_checked
theorem part429_checked : part429.all (fun s _ => checkState cert s) = true := by decide
theorem part430_checked : part430.all (fun s _ => checkState cert s) = true := by decide
theorem part428_key : checkState cert (3,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part428_checked : part428.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,4,1,2],[(0,1),(2,3),(0,3),(0,3),(0,1)]) () part429 part430 part428_key part429_checked part430_checked
theorem part432_checked : part432.all (fun s _ => checkState cert s) = true := by decide
theorem part433_checked : part433.all (fun s _ => checkState cert s) = true := by decide
theorem part431_key : checkState cert (3,[2,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part431_checked : part431.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part432 part433 part431_key part432_checked part433_checked
theorem part427_key : checkState cert (3,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part427_checked : part427.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3),(0,2)]) () part428 part431 part427_key part428_checked part431_checked
theorem part419_key : checkState cert (3,[1,4],[(0,1),(2,3),(0,3),(0,3)]) = true := by decide
theorem part419_checked : part419.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,4],[(0,1),(2,3),(0,3),(0,3)]) () part420 part427 part419_key part420_checked part427_checked
theorem part437_checked : part437.all (fun s _ => checkState cert s) = true := by decide
theorem part438_checked : part438.all (fun s _ => checkState cert s) = true := by decide
theorem part436_key : checkState cert (3,[2,0,3,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part436_checked : part436.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,0,3,2],[(0,3),(0,3),(0,1)]) () part437 part438 part436_key part437_checked part438_checked
theorem part440_checked : part440.all (fun s _ => checkState cert s) = true := by decide
theorem part441_checked : part441.all (fun s _ => checkState cert s) = true := by decide
theorem part439_key : checkState cert (3,[2,2],[(0,3)]) = true := by decide
theorem part439_checked : part439.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,2],[(0,3)]) () part440 part441 part439_key part440_checked part441_checked
theorem part435_key : checkState cert (3,[2,0,3,2,1],[(0,3),(0,3)]) = true := by decide
theorem part435_checked : part435.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,0,3,2,1],[(0,3),(0,3)]) () part436 part439 part435_key part436_checked part439_checked
theorem part444_checked : part444.all (fun s _ => checkState cert s) = true := by decide
theorem part445_checked : part445.all (fun s _ => checkState cert s) = true := by decide
theorem part443_key : checkState cert (3,[2,2,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part443_checked : part443.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,2,1,2],[(0,3),(0,3),(0,2)]) () part444 part445 part443_key part444_checked part445_checked
theorem part447_checked : part447.all (fun s _ => checkState cert s) = true := by decide
theorem part448_checked : part448.all (fun s _ => checkState cert s) = true := by decide
theorem part446_key : checkState cert (3,[2,4],[(0,3),(0,2)]) = true := by decide
theorem part446_checked : part446.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,4],[(0,3),(0,2)]) () part447 part448 part446_key part447_checked part448_checked
theorem part442_key : checkState cert (3,[2,2,1,2,1],[(0,3),(0,3)]) = true := by decide
theorem part442_checked : part442.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,2,1,2,1],[(0,3),(0,3)]) () part443 part446 part442_key part443_checked part446_checked
theorem part434_key : checkState cert (3,[2,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part434_checked : part434.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,2],[(0,3),(0,3),(0,3),(0,1)]) () part435 part442 part434_key part435_checked part442_checked
theorem part418_key : checkState cert (3,[2,0,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part418_checked : part418.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,0,2],[(0,3),(0,3),(0,2)]) () part419 part434 part418_key part419_checked part434_checked
theorem part386_key : checkState cert (3,[1,1,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part386_checked : part386.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,1,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part387 part418 part386_key part387_checked part418_checked
theorem part454_checked : part454.all (fun s _ => checkState cert s) = true := by decide
theorem part455_checked : part455.all (fun s _ => checkState cert s) = true := by decide
theorem part453_key : checkState cert (3,[2,5,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part453_checked : part453.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,5,2],[(0,3),(0,3),(0,3),(0,1)]) () part454 part455 part453_key part454_checked part455_checked
theorem part457_checked : part457.all (fun s _ => checkState cert s) = true := by decide
theorem part458_checked : part458.all (fun s _ => checkState cert s) = true := by decide
theorem part456_key : checkState cert (3,[3],[(0,2),(1,3),(0,3),(0,3)]) = true := by decide
theorem part456_checked : part456.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[3],[(0,2),(1,3),(0,3),(0,3)]) () part457 part458 part456_key part457_checked part458_checked
theorem part452_key : checkState cert (3,[2,5,2,1,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part452_checked : part452.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,5,2,1,2],[(0,3),(0,3),(0,3)]) () part453 part456 part452_key part453_checked part456_checked
theorem part461_checked : part461.all (fun s _ => checkState cert s) = true := by decide
theorem part462_checked : part462.all (fun s _ => checkState cert s) = true := by decide
theorem part460_key : checkState cert (3,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part460_checked : part460.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part461 part462 part460_key part461_checked part462_checked
theorem part464_checked : part464.all (fun s _ => checkState cert s) = true := by decide
theorem part465_checked : part465.all (fun s _ => checkState cert s) = true := by decide
theorem part463_key : checkState cert (4,[0,0,0,1,0],[(0,1),(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part463_checked : part463.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,0,0,1,0],[(0,1),(1,3),(0,3),(0,3),(0,2)]) () part464 part465 part463_key part464_checked part465_checked
theorem part459_key : checkState cert (3,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part459_checked : part459.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,3)]) () part460 part463 part459_key part460_checked part463_checked
theorem part451_key : checkState cert (3,[5],[(0,2),(2,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part451_checked : part451.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[5],[(0,2),(2,3),(0,3),(0,3),(0,1)]) () part452 part459 part451_key part452_checked part459_checked
theorem part469_checked : part469.all (fun s _ => checkState cert s) = true := by decide
theorem part470_checked : part470.all (fun s _ => checkState cert s) = true := by decide
theorem part468_key : checkState cert (4,[0,0,0,1,4],[(0,1),(1,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part468_checked : part468.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,0,0,1,4],[(0,1),(1,3),(0,3),(0,3),(0,3)]) () part469 part470 part468_key part469_checked part470_checked
theorem part472_checked : part472.all (fun s _ => checkState cert s) = true := by decide
theorem part473_checked : part473.all (fun s _ => checkState cert s) = true := by decide
theorem part471_key : checkState cert (4,[0,0,1,2,1],[(0,1)]) = true := by decide
theorem part471_checked : part471.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,0,1,2,1],[(0,1)]) () part472 part473 part471_key part472_checked part473_checked
theorem part467_key : checkState cert (4,[0,0,1,2],[(0,1)]) = true := by decide
theorem part467_checked : part467.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,0,1,2],[(0,1)]) () part468 part471 part467_key part468_checked part471_checked
theorem part476_checked : part476.all (fun s _ => checkState cert s) = true := by decide
theorem part477_checked : part477.all (fun s _ => checkState cert s) = true := by decide
theorem part475_key : checkState cert (4,[0,2],[(0,3),(0,2),(2,3),(0,3),(0,1)]) = true := by decide
theorem part475_checked : part475.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,2],[(0,3),(0,2),(2,3),(0,3),(0,1)]) () part476 part477 part475_key part476_checked part477_checked
theorem part479_checked : part479.all (fun s _ => checkState cert s) = true := by decide
theorem part480_checked : part480.all (fun s _ => checkState cert s) = true := by decide
theorem part478_key : checkState cert (4,[0,3,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part478_checked : part478.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,3,2],[(0,3),(0,3),(0,2)]) () part479 part480 part478_key part479_checked part480_checked
theorem part474_key : checkState cert (4,[0,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part474_checked : part474.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,2],[(0,3),(0,3),(0,3),(0,2)]) () part475 part478 part474_key part475_checked part478_checked
theorem part466_key : checkState cert (4,[0,2],[(0,1)]) = true := by decide
theorem part466_checked : part466.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,2],[(0,1)]) () part467 part474 part466_key part467_checked part474_checked
theorem part450_key : checkState cert (4,[0,0,0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part450_checked : part450.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,0,0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,2)]) () part451 part466 part450_key part451_checked part466_checked
theorem part485_checked : part485.all (fun s _ => checkState cert s) = true := by decide
theorem part486_checked : part486.all (fun s _ => checkState cert s) = true := by decide
theorem part484_key : checkState cert (4,[0,3,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part484_checked : part484.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,3,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part485 part486 part484_key part485_checked part486_checked
theorem part488_checked : part488.all (fun s _ => checkState cert s) = true := by decide
theorem part489_checked : part489.all (fun s _ => checkState cert s) = true := by decide
theorem part487_key : checkState cert (4,[0,4,1,2],[(0,1),(3,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part487_checked : part487.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,4,1,2],[(0,1),(3,3),(0,3),(0,3),(0,3)]) () part488 part489 part487_key part488_checked part489_checked
theorem part483_key : checkState cert (4,[0,4],[(0,1),(3,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part483_checked : part483.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,4],[(0,1),(3,3),(0,3),(0,3),(0,2)]) () part484 part487 part483_key part484_checked part487_checked
theorem part492_checked : part492.all (fun s _ => checkState cert s) = true := by decide
theorem part493_checked : part493.all (fun s _ => checkState cert s) = true := by decide
theorem part491_key : checkState cert (4,[2],[(2,3),(0,1),(2,3),(0,3),(0,3)]) = true := by decide
theorem part491_checked : part491.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[2],[(2,3),(0,1),(2,3),(0,3),(0,3)]) () part492 part493 part491_key part492_checked part493_checked
theorem part495_checked : part495.all (fun s _ => checkState cert s) = true := by decide
theorem part496_checked : part496.all (fun s _ => checkState cert s) = true := by decide
theorem part494_key : checkState cert (4,[2],[(4,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part494_checked : part494.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[2],[(4,3),(0,3),(0,3),(0,3)]) () part495 part496 part494_key part495_checked part496_checked
theorem part490_key : checkState cert (4,[2],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part490_checked : part490.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[2],[(2,3),(0,3),(0,3),(0,3)]) () part491 part494 part490_key part491_checked part494_checked
theorem part482_key : checkState cert (4,[2],[]) = true := by decide
theorem part482_checked : part482.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[2],[]) () part483 part490 part482_key part483_checked part490_checked
theorem part500_checked : part500.all (fun s _ => checkState cert s) = true := by decide
theorem part501_checked : part501.all (fun s _ => checkState cert s) = true := by decide
theorem part499_key : checkState cert (4,[2,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part499_checked : part499.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[2,1,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part500 part501 part499_key part500_checked part501_checked
theorem part503_checked : part503.all (fun s _ => checkState cert s) = true := by decide
theorem part504_checked : part504.all (fun s _ => checkState cert s) = true := by decide
theorem part502_key : checkState cert (4,[3,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part502_checked : part502.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[3,2,1,2],[(2,3),(0,1),(2,3),(0,3),(0,1)]) () part503 part504 part502_key part503_checked part504_checked
theorem part498_key : checkState cert (4,[3,2],[(2,3),(0,3),(0,1)]) = true := by decide
theorem part498_checked : part498.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[3,2],[(2,3),(0,3),(0,1)]) () part499 part502 part498_key part499_checked part502_checked
theorem part507_checked : part507.all (fun s _ => checkState cert s) = true := by decide
theorem part508_checked : part508.all (fun s _ => checkState cert s) = true := by decide
theorem part506_key : checkState cert (4,[3,2,1,2,1],[(2,3),(0,1),(2,3),(0,3),(0,3)]) = true := by decide
theorem part506_checked : part506.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[3,2,1,2,1],[(2,3),(0,1),(2,3),(0,3),(0,3)]) () part507 part508 part506_key part507_checked part508_checked
theorem part510_checked : part510.all (fun s _ => checkState cert s) = true := by decide
theorem part511_checked : part511.all (fun s _ => checkState cert s) = true := by decide
theorem part509_key : checkState cert (4,[4],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part509_checked : part509.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[4],[(0,3),(0,3),(0,3),(0,3)]) () part510 part511 part509_key part510_checked part511_checked
theorem part505_key : checkState cert (4,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part505_checked : part505.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[3,2,1,2,1],[(2,3),(0,3),(0,3),(0,3)]) () part506 part509 part505_key part506_checked part509_checked
theorem part497_key : checkState cert (4,[3,2,1,2],[(2,3),(0,3),(0,3)]) = true := by decide
theorem part497_checked : part497.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[3,2,1,2],[(2,3),(0,3),(0,3)]) () part498 part505 part497_key part498_checked part505_checked
theorem part481_key : checkState cert (4,[2,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part481_checked : part481.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part482 part497 part481_key part482_checked part497_checked
theorem part449_key : checkState cert (4,[0,3,2,1,2],[(0,3),(0,2),(2,3),(0,3),(0,1)]) = true := by decide
theorem part449_checked : part449.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[0,3,2,1,2],[(0,3),(0,2),(2,3),(0,3),(0,1)]) () part450 part481 part449_key part450_checked part481_checked
theorem part385_key : checkState cert (3,[2,4],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part385_checked : part385.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[2,4],[(0,3),(0,3),(0,3),(0,2)]) () part386 part449 part385_key part386_checked part449_checked
theorem part257_key : checkState cert (3,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part257_checked : part257.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (3,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) () part258 part385 part257_key part258_checked part385_checked
theorem part1_key : checkState cert (1,[2,2,1,2],[(4,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part1_checked : part1.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (1,[2,2,1,2],[(4,3),(0,3),(0,3),(0,2)]) () part2 part257 part1_key part2_checked part257_checked
theorem part520_checked : part520.all (fun s _ => checkState cert s) = true := by decide
theorem part521_checked : part521.all (fun s _ => checkState cert s) = true := by decide
theorem part519_key : checkState cert (4,[4,1,2],[(5,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part519_checked : part519.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[4,1,2],[(5,3),(0,3),(0,3),(0,2)]) () part520 part521 part519_key part520_checked part521_checked
theorem part523_checked : part523.all (fun s _ => checkState cert s) = true := by decide
theorem part524_checked : part524.all (fun s _ => checkState cert s) = true := by decide
theorem part522_key : checkState cert (4,[5,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part522_checked : part522.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[5,2],[(0,3),(0,3),(0,3),(0,2)]) () part523 part524 part522_key part523_checked part524_checked
theorem part518_key : checkState cert (4,[4,1,2,1,2],[(5,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part518_checked : part518.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[4,1,2,1,2],[(5,3),(0,3),(0,3),(0,2)]) () part519 part522 part518_key part519_checked part522_checked
theorem part527_checked : part527.all (fun s _ => checkState cert s) = true := by decide
theorem part528_checked : part528.all (fun s _ => checkState cert s) = true := by decide
theorem part526_key : checkState cert (4,[5,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part526_checked : part526.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[5,2,1,2,1],[(0,3),(0,3),(0,3),(0,2)]) () part527 part528 part526_key part527_checked part528_checked
theorem part530_checked : part530.all (fun s _ => checkState cert s) = true := by decide
theorem part531_checked : part531.all (fun s _ => checkState cert s) = true := by decide
theorem part529_key : checkState cert (5,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part529_checked : part529.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,0,0],[(0,3),(0,3),(0,3),(0,3)]) () part530 part531 part529_key part530_checked part531_checked
theorem part525_key : checkState cert (5,[0,0,0,0,0],[(0,3),(0,2)]) = true := by decide
theorem part525_checked : part525.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,0,0],[(0,3),(0,2)]) () part526 part529 part525_key part526_checked part529_checked
theorem part517_key : checkState cert (4,[5,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part517_checked : part517.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[5,2,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part518 part525 part517_key part518_checked part525_checked
theorem part535_checked : part535.all (fun s _ => checkState cert s) = true := by decide
theorem part536_checked : part536.all (fun s _ => checkState cert s) = true := by decide
theorem part534_key : checkState cert (5,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part534_checked : part534.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part535 part536 part534_key part535_checked part536_checked
theorem part538_checked : part538.all (fun s _ => checkState cert s) = true := by decide
theorem part539_checked : part539.all (fun s _ => checkState cert s) = true := by decide
theorem part537_key : checkState cert (5,[0,0,0,1,2],[(0,3),(0,1)]) = true := by decide
theorem part537_checked : part537.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,1,2],[(0,3),(0,1)]) () part538 part539 part537_key part538_checked part539_checked
theorem part533_key : checkState cert (5,[0,0,0,1,0],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part533_checked : part533.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,1,0],[(0,3),(0,3),(0,3)]) () part534 part537 part533_key part534_checked part537_checked
theorem part542_checked : part542.all (fun s _ => checkState cert s) = true := by decide
theorem part543_checked : part543.all (fun s _ => checkState cert s) = true := by decide
theorem part541_key : checkState cert (5,[0,0,0,1,4],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part541_checked : part541.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,1,4],[(0,3),(0,3),(0,1)]) () part542 part543 part541_key part542_checked part543_checked
theorem part545_checked : part545.all (fun s _ => checkState cert s) = true := by decide
theorem part546_checked : part546.all (fun s _ => checkState cert s) = true := by decide
theorem part544_key : checkState cert (5,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part544_checked : part544.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,1,5],[(0,3),(0,3),(0,3),(0,1)]) () part545 part546 part544_key part545_checked part546_checked
theorem part540_key : checkState cert (5,[0,0,0,1,5],[(0,3)]) = true := by decide
theorem part540_checked : part540.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,1,5],[(0,3)]) () part541 part544 part540_key part541_checked part544_checked
theorem part532_key : checkState cert (5,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part532_checked : part532.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part533 part540 part532_key part533_checked part540_checked
theorem part516_key : checkState cert (5,[0,0,0,0,1],[(0,3),(0,3)]) = true := by decide
theorem part516_checked : part516.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,0,0,1],[(0,3),(0,3)]) () part517 part532 part516_key part517_checked part532_checked
theorem part551_checked : part551.all (fun s _ => checkState cert s) = true := by decide
theorem part552_checked : part552.all (fun s _ => checkState cert s) = true := by decide
theorem part550_key : checkState cert (5,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part550_checked : part550.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,0,0],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part551 part552 part550_key part551_checked part552_checked
theorem part554_checked : part554.all (fun s _ => checkState cert s) = true := by decide
theorem part555_checked : part555.all (fun s _ => checkState cert s) = true := by decide
theorem part553_key : checkState cert (5,[0,0,1,0,3],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part553_checked : part553.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,0,3],[(0,3),(0,3),(0,1)]) () part554 part555 part553_key part554_checked part555_checked
theorem part549_key : checkState cert (5,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part549_checked : part549.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,1)]) () part550 part553 part549_key part550_checked part553_checked
theorem part558_checked : part558.all (fun s _ => checkState cert s) = true := by decide
theorem part559_checked : part559.all (fun s _ => checkState cert s) = true := by decide
theorem part557_key : checkState cert (5,[0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part557_checked : part557.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part558 part559 part557_key part558_checked part559_checked
theorem part561_checked : part561.all (fun s _ => checkState cert s) = true := by decide
theorem part562_checked : part562.all (fun s _ => checkState cert s) = true := by decide
theorem part560_key : checkState cert (5,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part560_checked : part560.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,2,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part561 part562 part560_key part561_checked part562_checked
theorem part556_key : checkState cert (5,[0,0,1,2,1],[(0,3),(0,3)]) = true := by decide
theorem part556_checked : part556.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,2,1],[(0,3),(0,3)]) () part557 part560 part556_key part557_checked part560_checked
theorem part548_key : checkState cert (5,[0,0,1,2],[(0,2)]) = true := by decide
theorem part548_checked : part548.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,2],[(0,2)]) () part549 part556 part548_key part549_checked part556_checked
theorem part566_checked : part566.all (fun s _ => checkState cert s) = true := by decide
theorem part567_checked : part567.all (fun s _ => checkState cert s) = true := by decide
theorem part565_key : checkState cert (5,[0,0,1,5,2],[(0,3),(0,3)]) = true := by decide
theorem part565_checked : part565.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,5,2],[(0,3),(0,3)]) () part566 part567 part565_key part566_checked part567_checked
theorem part569_checked : part569.all (fun s _ => checkState cert s) = true := by decide
theorem part570_checked : part570.all (fun s _ => checkState cert s) = true := by decide
theorem part568_key : checkState cert (5,[0,0,2],[(0,1),(1,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part568_checked : part568.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,2],[(0,1),(1,3),(0,3),(0,3),(0,3)]) () part569 part570 part568_key part569_checked part570_checked
theorem part564_key : checkState cert (5,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part564_checked : part564.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part565 part568 part564_key part565_checked part568_checked
theorem part573_checked : part573.all (fun s _ => checkState cert s) = true := by decide
theorem part574_checked : part574.all (fun s _ => checkState cert s) = true := by decide
theorem part572_key : checkState cert (5,[0,1,0,0,1],[(0,3),(0,3)]) = true := by decide
theorem part572_checked : part572.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,0,0,1],[(0,3),(0,3)]) () part573 part574 part572_key part573_checked part574_checked
theorem part576_checked : part576.all (fun s _ => checkState cert s) = true := by decide
theorem part577_checked : part577.all (fun s _ => checkState cert s) = true := by decide
theorem part575_key : checkState cert (5,[0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part575_checked : part575.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) () part576 part577 part575_key part576_checked part577_checked
theorem part571_key : checkState cert (5,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part571_checked : part571.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,0,0,1],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part572 part575 part571_key part572_checked part575_checked
theorem part563_key : checkState cert (5,[0,0,4,1,2],[(0,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part563_checked : part563.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,4,1,2],[(0,1),(2,3),(0,3),(0,1)]) () part564 part571 part563_key part564_checked part571_checked
theorem part547_key : checkState cert (5,[0,0,1,4],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part547_checked : part547.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,4],[(0,3),(0,3),(0,3)]) () part548 part563 part547_key part548_checked part563_checked
theorem part515_key : checkState cert (5,[0,0,1,0,0],[(0,3),(0,3)]) = true := by decide
theorem part515_checked : part515.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,0,1,0,0],[(0,3),(0,3)]) () part516 part547 part515_key part516_checked part547_checked
theorem part583_checked : part583.all (fun s _ => checkState cert s) = true := by decide
theorem part584_checked : part584.all (fun s _ => checkState cert s) = true := by decide
theorem part582_key : checkState cert (5,[0,1,2],[(0,3),(0,2)]) = true := by decide
theorem part582_checked : part582.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,2],[(0,3),(0,2)]) () part583 part584 part582_key part583_checked part584_checked
theorem part586_checked : part586.all (fun s _ => checkState cert s) = true := by decide
theorem part587_checked : part587.all (fun s _ => checkState cert s) = true := by decide
theorem part585_key : checkState cert (5,[0,1,2,1,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part585_checked : part585.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,2,1,2],[(0,3),(0,3),(0,3)]) () part586 part587 part585_key part586_checked part587_checked
theorem part581_key : checkState cert (5,[0,1,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part581_checked : part581.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part582 part585 part581_key part582_checked part585_checked
theorem part590_checked : part590.all (fun s _ => checkState cert s) = true := by decide
theorem part591_checked : part591.all (fun s _ => checkState cert s) = true := by decide
theorem part589_key : checkState cert (5,[0,1,5,2],[(0,3),(0,2)]) = true := by decide
theorem part589_checked : part589.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,5,2],[(0,3),(0,2)]) () part590 part591 part589_key part590_checked part591_checked
theorem part593_checked : part593.all (fun s _ => checkState cert s) = true := by decide
theorem part594_checked : part594.all (fun s _ => checkState cert s) = true := by decide
theorem part592_key : checkState cert (5,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part592_checked : part592.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1)]) () part593 part594 part592_key part593_checked part594_checked
theorem part588_key : checkState cert (5,[0,1,5,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part588_checked : part588.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,5,2],[(0,3),(0,3),(0,3),(0,3)]) () part589 part592 part588_key part589_checked part592_checked
theorem part580_key : checkState cert (5,[0,1,4],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part580_checked : part580.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,4],[(0,3),(0,3),(0,1)]) () part581 part588 part580_key part581_checked part588_checked
theorem part598_checked : part598.all (fun s _ => checkState cert s) = true := by decide
theorem part599_checked : part599.all (fun s _ => checkState cert s) = true := by decide
theorem part597_key : checkState cert (5,[0,4],[(0,2),(2,3),(0,3),(0,3)]) = true := by decide
theorem part597_checked : part597.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,4],[(0,2),(2,3),(0,3),(0,3)]) () part598 part599 part597_key part598_checked part599_checked
theorem part601_checked : part601.all (fun s _ => checkState cert s) = true := by decide
theorem part602_checked : part602.all (fun s _ => checkState cert s) = true := by decide
theorem part600_key : checkState cert (5,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part600_checked : part600.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,4,1,2,1],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part601 part602 part600_key part601_checked part602_checked
theorem part596_key : checkState cert (5,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part596_checked : part596.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,4,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) () part597 part600 part596_key part597_checked part600_checked
theorem part605_checked : part605.all (fun s _ => checkState cert s) = true := by decide
theorem part606_checked : part606.all (fun s _ => checkState cert s) = true := by decide
theorem part604_key : checkState cert (5,[1,0,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part604_checked : part604.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,0,2],[(0,3),(0,3),(0,3),(0,1)]) () part605 part606 part604_key part605_checked part606_checked
theorem part608_checked : part608.all (fun s _ => checkState cert s) = true := by decide
theorem part609_checked : part609.all (fun s _ => checkState cert s) = true := by decide
theorem part607_key : checkState cert (5,[1,0,3,2,1],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part607_checked : part607.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,0,3,2,1],[(0,3),(0,3),(0,2)]) () part608 part609 part607_key part608_checked part609_checked
theorem part603_key : checkState cert (5,[1,0,3,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part603_checked : part603.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,0,3,2],[(0,3),(0,3),(0,3)]) () part604 part607 part603_key part604_checked part607_checked
theorem part595_key : checkState cert (5,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part595_checked : part595.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part596 part603 part595_key part596_checked part603_checked
theorem part579_key : checkState cert (5,[0,2],[(0,2),(1,3),(0,3),(0,2)]) = true := by decide
theorem part579_checked : part579.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,2],[(0,2),(1,3),(0,3),(0,2)]) () part580 part595 part579_key part580_checked part595_checked
theorem part614_checked : part614.all (fun s _ => checkState cert s) = true := by decide
theorem part615_checked : part615.all (fun s _ => checkState cert s) = true := by decide
theorem part613_key : checkState cert (5,[1,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part613_checked : part613.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,2],[(0,3),(0,3),(0,3),(0,3)]) () part614 part615 part613_key part614_checked part615_checked
theorem part617_checked : part617.all (fun s _ => checkState cert s) = true := by decide
theorem part618_checked : part618.all (fun s _ => checkState cert s) = true := by decide
theorem part616_key : checkState cert (5,[1,2,1,2,1],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part616_checked : part616.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,2,1,2,1],[(0,3),(0,3),(0,2)]) () part617 part618 part616_key part617_checked part618_checked
theorem part612_key : checkState cert (5,[1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part612_checked : part612.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,2,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part613 part616 part612_key part613_checked part616_checked
theorem part621_checked : part621.all (fun s _ => checkState cert s) = true := by decide
theorem part622_checked : part622.all (fun s _ => checkState cert s) = true := by decide
theorem part620_key : checkState cert (5,[1,5,2],[(0,3),(0,3)]) = true := by decide
theorem part620_checked : part620.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,5,2],[(0,3),(0,3)]) () part621 part622 part620_key part621_checked part622_checked
theorem part624_checked : part624.all (fun s _ => checkState cert s) = true := by decide
theorem part625_checked : part625.all (fun s _ => checkState cert s) = true := by decide
theorem part623_key : checkState cert (5,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part623_checked : part623.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,5,2,1,2],[(0,3),(0,3),(0,3),(0,3)]) () part624 part625 part623_key part624_checked part625_checked
theorem part619_key : checkState cert (5,[1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part619_checked : part619.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,5,2],[(0,3),(0,3),(0,3),(0,3),(0,1)]) () part620 part623 part619_key part620_checked part623_checked
theorem part611_key : checkState cert (5,[1,4],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part611_checked : part611.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,4],[(0,3),(0,3),(0,1)]) () part612 part619 part611_key part612_checked part619_checked
theorem part629_checked : part629.all (fun s _ => checkState cert s) = true := by decide
theorem part630_checked : part630.all (fun s _ => checkState cert s) = true := by decide
theorem part628_key : checkState cert (5,[2,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part628_checked : part628.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[2,0,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part629 part630 part628_key part629_checked part630_checked
theorem part632_checked : part632.all (fun s _ => checkState cert s) = true := by decide
theorem part633_checked : part633.all (fun s _ => checkState cert s) = true := by decide
theorem part631_key : checkState cert (5,[2,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part631_checked : part631.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[2,2],[(0,3),(0,3),(0,3),(0,1)]) () part632 part633 part631_key part632_checked part633_checked
theorem part627_key : checkState cert (5,[2,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part627_checked : part627.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[2,0,1,2,1],[(0,3),(0,3),(0,3),(0,1)]) () part628 part631 part627_key part628_checked part631_checked
theorem part636_checked : part636.all (fun s _ => checkState cert s) = true := by decide
theorem part637_checked : part637.all (fun s _ => checkState cert s) = true := by decide
theorem part635_key : checkState cert (5,[2,3,2,1,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part635_checked : part635.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[2,3,2,1,2],[(0,3),(0,3),(0,3)]) () part636 part637 part635_key part636_checked part637_checked
theorem part639_checked : part639.all (fun s _ => checkState cert s) = true := by decide
theorem part640_checked : part640.all (fun s _ => checkState cert s) = true := by decide
theorem part638_key : checkState cert (5,[4],[(0,3),(2,3),(0,3),(0,3)]) = true := by decide
theorem part638_checked : part638.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[4],[(0,3),(2,3),(0,3),(0,3)]) () part639 part640 part638_key part639_checked part640_checked
theorem part634_key : checkState cert (5,[4],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part634_checked : part634.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[4],[(0,3),(0,3),(0,2)]) () part635 part638 part634_key part635_checked part638_checked
theorem part626_key : checkState cert (5,[2,3,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part626_checked : part626.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[2,3,2],[(0,3),(0,3),(0,3)]) () part627 part634 part626_key part627_checked part634_checked
theorem part610_key : checkState cert (5,[2],[(0,3),(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part610_checked : part610.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[2],[(0,3),(1,3),(0,3),(0,3),(0,1)]) () part611 part626 part610_key part611_checked part626_checked
theorem part578_key : checkState cert (5,[1,2],[(0,3),(0,1)]) = true := by decide
theorem part578_checked : part578.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[1,2],[(0,3),(0,1)]) () part579 part610 part578_key part579_checked part610_checked
theorem part514_key : checkState cert (5,[0,1,0,3,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part514_checked : part514.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[0,1,0,3,2],[(0,3),(0,3),(0,2)]) () part515 part578 part514_key part515_checked part578_checked
theorem part647_checked : part647.all (fun s _ => checkState cert s) = true := by decide
theorem part648_checked : part648.all (fun s _ => checkState cert s) = true := by decide
theorem part646_key : checkState cert (5,[4,1,2],[(0,3),(2,3),(0,3),(0,2)]) = true := by decide
theorem part646_checked : part646.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[4,1,2],[(0,3),(2,3),(0,3),(0,2)]) () part647 part648 part646_key part647_checked part648_checked
theorem part650_checked : part650.all (fun s _ => checkState cert s) = true := by decide
theorem part651_checked : part651.all (fun s _ => checkState cert s) = true := by decide
theorem part649_key : checkState cert (5,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,2)]) = true := by decide
theorem part649_checked : part649.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[4,1,2,1,2],[(0,3),(2,3),(0,3),(0,2)]) () part650 part651 part649_key part650_checked part651_checked
theorem part645_key : checkState cert (5,[4,1,2,1,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part645_checked : part645.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[4,1,2,1,2],[(0,3),(0,3),(0,1)]) () part646 part649 part645_key part646_checked part649_checked
theorem part654_checked : part654.all (fun s _ => checkState cert s) = true := by decide
theorem part655_checked : part655.all (fun s _ => checkState cert s) = true := by decide
theorem part653_key : checkState cert (5,[7,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part653_checked : part653.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[7,2],[(0,3),(0,3),(0,2)]) () part654 part655 part653_key part654_checked part655_checked
theorem part657_checked : part657.all (fun s _ => checkState cert s) = true := by decide
theorem part658_checked : part658.all (fun s _ => checkState cert s) = true := by decide
theorem part656_key : checkState cert (5,[7,2,1,2,1],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part656_checked : part656.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[7,2,1,2,1],[(0,3),(0,3),(0,2)]) () part657 part658 part656_key part657_checked part658_checked
theorem part652_key : checkState cert (5,[7,2,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part652_checked : part652.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[7,2,1,2],[(0,3),(0,3),(0,2)]) () part653 part656 part652_key part653_checked part656_checked
theorem part644_key : checkState cert (5,[6],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part644_checked : part644.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[6],[(0,3),(0,3),(0,2)]) () part645 part652 part644_key part645_checked part652_checked
theorem part662_checked : part662.all (fun s _ => checkState cert s) = true := by decide
theorem part663_checked : part663.all (fun s _ => checkState cert s) = true := by decide
theorem part661_key : checkState cert (6,[0,2],[(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part661_checked : part661.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[0,2],[(1,3),(0,3),(0,3),(0,1)]) () part662 part663 part661_key part662_checked part663_checked
theorem part665_checked : part665.all (fun s _ => checkState cert s) = true := by decide
theorem part666_checked : part666.all (fun s _ => checkState cert s) = true := by decide
theorem part664_key : checkState cert (6,[0,3,2],[(1,3),(0,2)]) = true := by decide
theorem part664_checked : part664.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[0,3,2],[(1,3),(0,2)]) () part665 part666 part664_key part665_checked part666_checked
theorem part660_key : checkState cert (6,[0,2],[(3,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part660_checked : part660.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[0,2],[(3,3),(0,3),(0,3),(0,1)]) () part661 part664 part660_key part661_checked part664_checked
theorem part669_checked : part669.all (fun s _ => checkState cert s) = true := by decide
theorem part670_checked : part670.all (fun s _ => checkState cert s) = true := by decide
theorem part668_key : checkState cert (6,[0,3,2,1,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part668_checked : part668.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[0,3,2,1,2],[(1,3),(0,3),(0,3)]) () part669 part670 part668_key part669_checked part670_checked
theorem part672_checked : part672.all (fun s _ => checkState cert s) = true := by decide
theorem part673_checked : part673.all (fun s _ => checkState cert s) = true := by decide
theorem part671_key : checkState cert (6,[0,4,1,2],[(4,3),(0,3),(0,3)]) = true := by decide
theorem part671_checked : part671.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[0,4,1,2],[(4,3),(0,3),(0,3)]) () part672 part673 part671_key part672_checked part673_checked
theorem part667_key : checkState cert (6,[0,4],[(4,3),(0,3),(0,3)]) = true := by decide
theorem part667_checked : part667.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[0,4],[(4,3),(0,3),(0,3)]) () part668 part671 part667_key part668_checked part671_checked
theorem part659_key : checkState cert (6,[0,3,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part659_checked : part659.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[0,3,2],[(1,3),(0,3),(0,3),(0,3),(0,1)]) () part660 part667 part659_key part660_checked part667_checked
theorem part643_key : checkState cert (6,[0,2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part643_checked : part643.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[0,2],[(1,3),(0,1),(2,3),(0,3),(0,1)]) () part644 part659 part643_key part644_checked part659_checked
theorem part678_checked : part678.all (fun s _ => checkState cert s) = true := by decide
theorem part679_checked : part679.all (fun s _ => checkState cert s) = true := by decide
theorem part677_key : checkState cert (7,[0,0,0,0,0],[(1,1)]) = true := by decide
theorem part677_checked : part677.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,0,0],[(1,1)]) () part678 part679 part677_key part678_checked part679_checked
theorem part681_checked : part681.all (fun s _ => checkState cert s) = true := by decide
theorem part682_checked : part682.all (fun s _ => checkState cert s) = true := by decide
theorem part680_key : checkState cert (7,[0,0,0,0,1],[(1,3)]) = true := by decide
theorem part680_checked : part680.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,0,1],[(1,3)]) () part681 part682 part680_key part681_checked part682_checked
theorem part676_key : checkState cert (7,[0,0,0,0,0],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part676_checked : part676.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,0,0],[(1,3),(0,3),(0,2)]) () part677 part680 part676_key part677_checked part680_checked
theorem part685_checked : part685.all (fun s _ => checkState cert s) = true := by decide
theorem part686_checked : part686.all (fun s _ => checkState cert s) = true := by decide
theorem part684_key : checkState cert (7,[0,0,0,1,0],[(1,3),(0,1)]) = true := by decide
theorem part684_checked : part684.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,1,0],[(1,3),(0,1)]) () part685 part686 part684_key part685_checked part686_checked
theorem part688_checked : part688.all (fun s _ => checkState cert s) = true := by decide
theorem part689_checked : part689.all (fun s _ => checkState cert s) = true := by decide
theorem part687_key : checkState cert (7,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part687_checked : part687.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part688 part689 part687_key part688_checked part689_checked
theorem part683_key : checkState cert (7,[0,0,0,1,0],[(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part683_checked : part683.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,1,0],[(1,3),(0,3),(0,3),(0,2)]) () part684 part687 part683_key part684_checked part687_checked
theorem part675_key : checkState cert (7,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part675_checked : part675.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,0,1],[(1,3),(0,3),(0,3),(0,1)]) () part676 part683 part675_key part676_checked part683_checked
theorem part693_checked : part693.all (fun s _ => checkState cert s) = true := by decide
theorem part694_checked : part694.all (fun s _ => checkState cert s) = true := by decide
theorem part692_key : checkState cert (7,[0,0,0,1,4],[(1,2)]) = true := by decide
theorem part692_checked : part692.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,1,4],[(1,2)]) () part693 part694 part692_key part693_checked part694_checked
theorem part696_checked : part696.all (fun s _ => checkState cert s) = true := by decide
theorem part697_checked : part697.all (fun s _ => checkState cert s) = true := by decide
theorem part695_key : checkState cert (7,[0,0,0,1,5],[(1,3),(0,2)]) = true := by decide
theorem part695_checked : part695.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,1,5],[(1,3),(0,2)]) () part696 part697 part695_key part696_checked part697_checked
theorem part691_key : checkState cert (7,[0,0,0,1,4],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part691_checked : part691.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,1,4],[(1,3),(0,3),(0,3)]) () part692 part695 part691_key part692_checked part695_checked
theorem part700_checked : part700.all (fun s _ => checkState cert s) = true := by decide
theorem part701_checked : part701.all (fun s _ => checkState cert s) = true := by decide
theorem part699_key : checkState cert (7,[0,0,1,0,0],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part699_checked : part699.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,0,0],[(1,3),(0,3),(0,3)]) () part700 part701 part699_key part700_checked part701_checked
theorem part703_checked : part703.all (fun s _ => checkState cert s) = true := by decide
theorem part704_checked : part704.all (fun s _ => checkState cert s) = true := by decide
theorem part702_key : checkState cert (7,[0,0,1,0,3],[(1,3)]) = true := by decide
theorem part702_checked : part702.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,0,3],[(1,3)]) () part703 part704 part702_key part703_checked part704_checked
theorem part698_key : checkState cert (7,[0,0,1,0,2],[(1,3),(0,3)]) = true := by decide
theorem part698_checked : part698.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,0,2],[(1,3),(0,3)]) () part699 part702 part698_key part699_checked part702_checked
theorem part690_key : checkState cert (7,[0,0,0,1,5],[(1,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part690_checked : part690.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,1,5],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part691 part698 part690_key part691_checked part698_checked
theorem part674_key : checkState cert (7,[0,0,0,1,2],[(1,3),(0,3)]) = true := by decide
theorem part674_checked : part674.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,0,1,2],[(1,3),(0,3)]) () part675 part690 part674_key part675_checked part690_checked
theorem part642_key : checkState cert (6,[0,4,1,2,1],[(4,3),(0,3),(0,2)]) = true := by decide
theorem part642_checked : part642.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (6,[0,4,1,2,1],[(4,3),(0,3),(0,2)]) () part643 part674 part642_key part643_checked part674_checked
theorem part710_checked : part710.all (fun s _ => checkState cert s) = true := by decide
theorem part711_checked : part711.all (fun s _ => checkState cert s) = true := by decide
theorem part709_key : checkState cert (7,[0,0,1,2],[(1,3),(0,2)]) = true := by decide
theorem part709_checked : part709.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,2],[(1,3),(0,2)]) () part710 part711 part709_key part710_checked part711_checked
theorem part713_checked : part713.all (fun s _ => checkState cert s) = true := by decide
theorem part714_checked : part714.all (fun s _ => checkState cert s) = true := by decide
theorem part712_key : checkState cert (7,[0,0,1,2,1],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part712_checked : part712.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,2,1],[(1,3),(0,3),(0,2)]) () part713 part714 part712_key part713_checked part714_checked
theorem part708_key : checkState cert (7,[0,0,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part708_checked : part708.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part709 part712 part708_key part709_checked part712_checked
theorem part717_checked : part717.all (fun s _ => checkState cert s) = true := by decide
theorem part718_checked : part718.all (fun s _ => checkState cert s) = true := by decide
theorem part716_key : checkState cert (7,[0,0,1,4],[(1,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part716_checked : part716.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,4],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part717 part718 part716_key part717_checked part718_checked
theorem part720_checked : part720.all (fun s _ => checkState cert s) = true := by decide
theorem part721_checked : part721.all (fun s _ => checkState cert s) = true := by decide
theorem part719_key : checkState cert (7,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) = true := by decide
theorem part719_checked : part719.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) () part720 part721 part719_key part720_checked part721_checked
theorem part715_key : checkState cert (7,[0,0,1,5,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part715_checked : part715.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,5,2],[(1,3),(0,3),(0,3)]) () part716 part719 part715_key part716_checked part719_checked
theorem part707_key : checkState cert (7,[0,0,1,4],[(1,3),(0,2)]) = true := by decide
theorem part707_checked : part707.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,4],[(1,3),(0,2)]) () part708 part715 part707_key part708_checked part715_checked
theorem part725_checked : part725.all (fun s _ => checkState cert s) = true := by decide
theorem part726_checked : part726.all (fun s _ => checkState cert s) = true := by decide
theorem part724_key : checkState cert (7,[0,0,2],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part724_checked : part724.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,2],[(2,3),(0,3),(0,3),(0,3)]) () part725 part726 part724_key part725_checked part726_checked
theorem part728_checked : part728.all (fun s _ => checkState cert s) = true := by decide
theorem part729_checked : part729.all (fun s _ => checkState cert s) = true := by decide
theorem part727_key : checkState cert (7,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,3)]) = true := by decide
theorem part727_checked : part727.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,3)]) () part728 part729 part727_key part728_checked part729_checked
theorem part723_key : checkState cert (7,[0,0,3,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part723_checked : part723.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,3,2],[(0,3),(0,3),(0,2)]) () part724 part727 part723_key part724_checked part727_checked
theorem part732_checked : part732.all (fun s _ => checkState cert s) = true := by decide
theorem part733_checked : part733.all (fun s _ => checkState cert s) = true := by decide
theorem part731_key : checkState cert (7,[0,0,4],[(3,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part731_checked : part731.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,4],[(3,3),(0,3),(0,3),(0,3),(0,1)]) () part732 part733 part731_key part732_checked part733_checked
theorem part735_checked : part735.all (fun s _ => checkState cert s) = true := by decide
theorem part736_checked : part736.all (fun s _ => checkState cert s) = true := by decide
theorem part734_key : checkState cert (7,[0,1,0,0,1],[(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part734_checked : part734.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,0,0,1],[(1,3),(0,3),(0,3),(0,1)]) () part735 part736 part734_key part735_checked part736_checked
theorem part730_key : checkState cert (7,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part730_checked : part730.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,3),(0,1)]) () part731 part734 part730_key part731_checked part734_checked
theorem part722_key : checkState cert (7,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part722_checked : part722.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part723 part730 part722_key part723_checked part730_checked
theorem part706_key : checkState cert (7,[0,0,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part706_checked : part706.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,2],[(0,3),(0,3),(0,3),(0,2)]) () part707 part722 part706_key part707_checked part722_checked
theorem part741_checked : part741.all (fun s _ => checkState cert s) = true := by decide
theorem part742_checked : part742.all (fun s _ => checkState cert s) = true := by decide
theorem part740_key : checkState cert (7,[0,1,0,3,2],[(1,3),(0,2)]) = true := by decide
theorem part740_checked : part740.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,0,3,2],[(1,3),(0,2)]) () part741 part742 part740_key part741_checked part742_checked
theorem part744_checked : part744.all (fun s _ => checkState cert s) = true := by decide
theorem part745_checked : part745.all (fun s _ => checkState cert s) = true := by decide
theorem part743_key : checkState cert (7,[0,1,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part743_checked : part743.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,2],[(1,3),(0,3),(0,3)]) () part744 part745 part743_key part744_checked part745_checked
theorem part739_key : checkState cert (7,[0,1,0,3,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part739_checked : part739.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,0,3,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part740 part743 part739_key part740_checked part743_checked
theorem part748_checked : part748.all (fun s _ => checkState cert s) = true := by decide
theorem part749_checked : part749.all (fun s _ => checkState cert s) = true := by decide
theorem part747_key : checkState cert (7,[0,1,4],[(1,3),(0,1)]) = true := by decide
theorem part747_checked : part747.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,4],[(1,3),(0,1)]) () part748 part749 part747_key part748_checked part749_checked
theorem part751_checked : part751.all (fun s _ => checkState cert s) = true := by decide
theorem part752_checked : part752.all (fun s _ => checkState cert s) = true := by decide
theorem part750_key : checkState cert (7,[0,1,5,2],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part750_checked : part750.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,5,2],[(1,3),(0,3),(0,3)]) () part751 part752 part750_key part751_checked part752_checked
theorem part746_key : checkState cert (7,[0,1,4],[(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part746_checked : part746.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,4],[(1,3),(0,3),(0,3),(0,2)]) () part747 part750 part746_key part747_checked part750_checked
theorem part738_key : checkState cert (7,[0,1,2,1,2],[(1,3),(0,3)]) = true := by decide
theorem part738_checked : part738.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,2,1,2],[(1,3),(0,3)]) () part739 part746 part738_key part739_checked part746_checked
theorem part756_checked : part756.all (fun s _ => checkState cert s) = true := by decide
theorem part757_checked : part757.all (fun s _ => checkState cert s) = true := by decide
theorem part755_key : checkState cert (7,[0,2],[(0,3)]) = true := by decide
theorem part755_checked : part755.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,2],[(0,3)]) () part756 part757 part755_key part756_checked part757_checked
theorem part759_checked : part759.all (fun s _ => checkState cert s) = true := by decide
theorem part760_checked : part760.all (fun s _ => checkState cert s) = true := by decide
theorem part758_key : checkState cert (7,[0,2,1,2],[(0,3),(0,3)]) = true := by decide
theorem part758_checked : part758.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,2,1,2],[(0,3),(0,3)]) () part759 part760 part758_key part759_checked part760_checked
theorem part754_key : checkState cert (7,[0,2],[(1,1)]) = true := by decide
theorem part754_checked : part754.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,2],[(1,1)]) () part755 part758 part754_key part755_checked part758_checked
theorem part763_checked : part763.all (fun s _ => checkState cert s) = true := by decide
theorem part764_checked : part764.all (fun s _ => checkState cert s) = true := by decide
theorem part762_key : checkState cert (7,[0,2,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part762_checked : part762.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,2,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part763 part764 part762_key part763_checked part764_checked
theorem part766_checked : part766.all (fun s _ => checkState cert s) = true := by decide
theorem part767_checked : part767.all (fun s _ => checkState cert s) = true := by decide
theorem part765_key : checkState cert (7,[0,4,1,2],[(1,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part765_checked : part765.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,4,1,2],[(1,1),(2,3),(0,3),(0,1)]) () part766 part767 part765_key part766_checked part767_checked
theorem part761_key : checkState cert (7,[0,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part761_checked : part761.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,4],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part762 part765 part761_key part762_checked part765_checked
theorem part753_key : checkState cert (7,[0,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part753_checked : part753.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,2,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part754 part761 part753_key part754_checked part761_checked
theorem part737_key : checkState cert (7,[0,1,5,2,1],[(1,3),(0,3)]) = true := by decide
theorem part737_checked : part737.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,5,2,1],[(1,3),(0,3)]) () part738 part753 part737_key part738_checked part753_checked
theorem part705_key : checkState cert (7,[0,1,0,2],[(1,3),(0,3),(0,1)]) = true := by decide
theorem part705_checked : part705.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,1,0,2],[(1,3),(0,3),(0,1)]) () part706 part737 part705_key part706_checked part737_checked
theorem part641_key : checkState cert (7,[0,0,1,0,3],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part641_checked : part641.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,0,1,0,3],[(1,3),(0,3),(0,3)]) () part642 part705 part641_key part642_checked part705_checked
theorem part513_key : checkState cert (5,[4,1,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part513_checked : part513.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (5,[4,1,2],[(0,3),(0,3),(0,1)]) () part514 part641 part513_key part514_checked part641_checked
theorem part775_checked : part775.all (fun s _ => checkState cert s) = true := by decide
theorem part776_checked : part776.all (fun s _ => checkState cert s) = true := by decide
theorem part774_key : checkState cert (7,[0,5,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part774_checked : part774.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,5,2],[(0,3),(0,3),(0,1)]) () part775 part776 part774_key part775_checked part776_checked
theorem part778_checked : part778.all (fun s _ => checkState cert s) = true := by decide
theorem part779_checked : part779.all (fun s _ => checkState cert s) = true := by decide
theorem part777_key : checkState cert (7,[1,0,0,1,2],[(1,3),(0,3)]) = true := by decide
theorem part777_checked : part777.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,0,0,1,2],[(1,3),(0,3)]) () part778 part779 part777_key part778_checked part779_checked
theorem part773_key : checkState cert (7,[0,5,2,1,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part773_checked : part773.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,5,2,1,2],[(0,3),(0,3),(0,1)]) () part774 part777 part773_key part774_checked part777_checked
theorem part782_checked : part782.all (fun s _ => checkState cert s) = true := by decide
theorem part783_checked : part783.all (fun s _ => checkState cert s) = true := by decide
theorem part781_key : checkState cert (7,[1,0,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part781_checked : part781.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,0,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part782 part783 part781_key part782_checked part783_checked
theorem part785_checked : part785.all (fun s _ => checkState cert s) = true := by decide
theorem part786_checked : part786.all (fun s _ => checkState cert s) = true := by decide
theorem part784_key : checkState cert (7,[1,0,3,2,1],[(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part784_checked : part784.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,0,3,2,1],[(1,3),(0,3),(0,3),(0,1)]) () part785 part786 part784_key part785_checked part786_checked
theorem part780_key : checkState cert (7,[1,0,3,2],[(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part780_checked : part780.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,0,3,2],[(1,3),(0,3),(0,3),(0,2)]) () part781 part784 part780_key part781_checked part784_checked
theorem part772_key : checkState cert (7,[1,0,2],[(1,3),(0,2)]) = true := by decide
theorem part772_checked : part772.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,0,2],[(1,3),(0,2)]) () part773 part780 part772_key part773_checked part780_checked
theorem part790_checked : part790.all (fun s _ => checkState cert s) = true := by decide
theorem part791_checked : part791.all (fun s _ => checkState cert s) = true := by decide
theorem part789_key : checkState cert (7,[1,2,1,2],[(1,3),(0,2)]) = true := by decide
theorem part789_checked : part789.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,2,1,2],[(1,3),(0,2)]) () part790 part791 part789_key part790_checked part791_checked
theorem part793_checked : part793.all (fun s _ => checkState cert s) = true := by decide
theorem part794_checked : part794.all (fun s _ => checkState cert s) = true := by decide
theorem part792_key : checkState cert (7,[1,2,1,2,1],[(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part792_checked : part792.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,2,1,2,1],[(1,3),(0,3),(0,3),(0,1)]) () part793 part794 part792_key part793_checked part794_checked
theorem part788_key : checkState cert (7,[1,2,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part788_checked : part788.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,2,1,2],[(1,3),(0,3),(0,3),(0,2),(0,1)]) () part789 part792 part788_key part789_checked part792_checked
theorem part797_checked : part797.all (fun s _ => checkState cert s) = true := by decide
theorem part798_checked : part798.all (fun s _ => checkState cert s) = true := by decide
theorem part796_key : checkState cert (7,[1,5,2],[(1,3),(0,3),(0,2)]) = true := by decide
theorem part796_checked : part796.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,5,2],[(1,3),(0,3),(0,2)]) () part797 part798 part796_key part797_checked part798_checked
theorem part800_checked : part800.all (fun s _ => checkState cert s) = true := by decide
theorem part801_checked : part801.all (fun s _ => checkState cert s) = true := by decide
theorem part799_key : checkState cert (7,[2],[(1,2),(1,3),(0,3),(0,1)]) = true := by decide
theorem part799_checked : part799.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[2],[(1,2),(1,3),(0,3),(0,1)]) () part800 part801 part799_key part800_checked part801_checked
theorem part795_key : checkState cert (7,[1,5,2,1,2],[(1,3),(0,3),(0,1)]) = true := by decide
theorem part795_checked : part795.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,5,2,1,2],[(1,3),(0,3),(0,1)]) () part796 part799 part795_key part796_checked part799_checked
theorem part787_key : checkState cert (7,[1,4],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part787_checked : part787.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,4],[(1,3),(0,3),(0,3)]) () part788 part795 part787_key part788_checked part795_checked
theorem part771_key : checkState cert (7,[1,2],[(1,3),(0,3),(0,1)]) = true := by decide
theorem part771_checked : part771.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[1,2],[(1,3),(0,3),(0,1)]) () part772 part787 part771_key part772_checked part787_checked
theorem part806_checked : part806.all (fun s _ => checkState cert s) = true := by decide
theorem part807_checked : part807.all (fun s _ => checkState cert s) = true := by decide
theorem part805_key : checkState cert (7,[4,1,2],[(1,2),(2,3),(0,3),(0,2)]) = true := by decide
theorem part805_checked : part805.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[4,1,2],[(1,2),(2,3),(0,3),(0,2)]) () part806 part807 part805_key part806_checked part807_checked
theorem part809_checked : part809.all (fun s _ => checkState cert s) = true := by decide
theorem part810_checked : part810.all (fun s _ => checkState cert s) = true := by decide
theorem part808_key : checkState cert (8,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) = true := by decide
theorem part808_checked : part808.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,0,2],[(0,3),(0,1),(2,3),(0,3),(0,3)]) () part809 part810 part808_key part809_checked part810_checked
theorem part804_key : checkState cert (7,[4,1,2,1,2],[(1,2),(2,3),(0,3),(0,3)]) = true := by decide
theorem part804_checked : part804.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[4,1,2,1,2],[(1,2),(2,3),(0,3),(0,3)]) () part805 part808 part804_key part805_checked part808_checked
theorem part813_checked : part813.all (fun s _ => checkState cert s) = true := by decide
theorem part814_checked : part814.all (fun s _ => checkState cert s) = true := by decide
theorem part812_key : checkState cert (8,[0,0,2],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part812_checked : part812.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,0,2],[(2,3),(0,3),(0,3),(0,3)]) () part813 part814 part812_key part813_checked part814_checked
theorem part816_checked : part816.all (fun s _ => checkState cert s) = true := by decide
theorem part817_checked : part817.all (fun s _ => checkState cert s) = true := by decide
theorem part815_key : checkState cert (8,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,2)]) = true := by decide
theorem part815_checked : part815.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,0,3,2,1],[(0,3),(0,1),(2,3),(0,3),(0,2)]) () part816 part817 part815_key part816_checked part817_checked
theorem part811_key : checkState cert (8,[0,0,3,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part811_checked : part811.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,0,3,2],[(0,3),(0,3),(0,2)]) () part812 part815 part811_key part812_checked part815_checked
theorem part803_key : checkState cert (8,[0,0,2],[(0,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part803_checked : part803.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,0,2],[(0,3),(0,3),(0,3),(0,3)]) () part804 part811 part803_key part804_checked part811_checked
theorem part821_checked : part821.all (fun s _ => checkState cert s) = true := by decide
theorem part822_checked : part822.all (fun s _ => checkState cert s) = true := by decide
theorem part820_key : checkState cert (8,[0,0,4],[(3,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part820_checked : part820.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,0,4],[(3,3),(0,3),(0,3),(0,1)]) () part821 part822 part820_key part821_checked part822_checked
theorem part824_checked : part824.all (fun s _ => checkState cert s) = true := by decide
theorem part825_checked : part825.all (fun s _ => checkState cert s) = true := by decide
theorem part823_key : checkState cert (10,[0,0,0,0,1],[(1,3),(0,3),(0,3)]) = true := by decide
theorem part823_checked : part823.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[0,0,0,0,1],[(1,3),(0,3),(0,3)]) () part824 part825 part823_key part824_checked part825_checked
theorem part819_key : checkState cert (8,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part819_checked : part819.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,0,4,1,2],[(3,3),(0,3),(0,3),(0,1)]) () part820 part823 part819_key part820_checked part823_checked
theorem part828_checked : part828.all (fun s _ => checkState cert s) = true := by decide
theorem part829_checked : part829.all (fun s _ => checkState cert s) = true := by decide
theorem part827_key : checkState cert (10,[1,0,0,0,0],[(0,1)]) = true := by decide
theorem part827_checked : part827.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,0,0],[(0,1)]) () part828 part829 part827_key part828_checked part829_checked
theorem part831_checked : part831.all (fun s _ => checkState cert s) = true := by decide
theorem part832_checked : part832.all (fun s _ => checkState cert s) = true := by decide
theorem part830_key : checkState cert (10,[1,0,0,0,1],[(0,3)]) = true := by decide
theorem part830_checked : part830.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,0,1],[(0,3)]) () part831 part832 part830_key part831_checked part832_checked
theorem part826_key : checkState cert (10,[1,0,0,0,0],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part826_checked : part826.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,0,0],[(0,3),(0,3),(0,2)]) () part827 part830 part826_key part827_checked part830_checked
theorem part818_key : checkState cert (10,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part818_checked : part818.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[0,0,0,1,2],[(0,3),(0,3),(0,2)]) () part819 part826 part818_key part819_checked part826_checked
theorem part802_key : checkState cert (8,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part802_checked : part802.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (8,[0,0,3,2,1],[(0,3),(0,3),(0,3),(0,1)]) () part803 part818 part802_key part803_checked part818_checked
theorem part770_key : checkState cert (7,[4],[(1,2),(2,3),(0,3),(0,1)]) = true := by decide
theorem part770_checked : part770.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[4],[(1,2),(2,3),(0,3),(0,1)]) () part771 part802 part770_key part771_checked part802_checked
theorem part838_checked : part838.all (fun s _ => checkState cert s) = true := by decide
theorem part839_checked : part839.all (fun s _ => checkState cert s) = true := by decide
theorem part837_key : checkState cert (10,[1,0,0,1,0],[(0,3)]) = true := by decide
theorem part837_checked : part837.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,1,0],[(0,3)]) () part838 part839 part837_key part838_checked part839_checked
theorem part841_checked : part841.all (fun s _ => checkState cert s) = true := by decide
theorem part842_checked : part842.all (fun s _ => checkState cert s) = true := by decide
theorem part840_key : checkState cert (10,[1,0,0,1,2],[(0,3),(0,2)]) = true := by decide
theorem part840_checked : part840.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,1,2],[(0,3),(0,2)]) () part841 part842 part840_key part841_checked part842_checked
theorem part836_key : checkState cert (10,[1,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part836_checked : part836.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) () part837 part840 part836_key part837_checked part840_checked
theorem part845_checked : part845.all (fun s _ => checkState cert s) = true := by decide
theorem part846_checked : part846.all (fun s _ => checkState cert s) = true := by decide
theorem part844_key : checkState cert (10,[1,0,0,1,4],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part844_checked : part844.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,1,4],[(0,3),(0,3),(0,2)]) () part845 part846 part844_key part845_checked part846_checked
theorem part848_checked : part848.all (fun s _ => checkState cert s) = true := by decide
theorem part849_checked : part849.all (fun s _ => checkState cert s) = true := by decide
theorem part847_key : checkState cert (10,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part847_checked : part847.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,1,5],[(0,3),(0,3),(0,3),(0,2)]) () part848 part849 part847_key part848_checked part849_checked
theorem part843_key : checkState cert (10,[1,0,0,1,5],[(0,3),(0,1)]) = true := by decide
theorem part843_checked : part843.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,1,5],[(0,3),(0,1)]) () part844 part847 part843_key part844_checked part847_checked
theorem part835_key : checkState cert (10,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part835_checked : part835.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,1,2],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part836 part843 part835_key part836_checked part843_checked
theorem part853_checked : part853.all (fun s _ => checkState cert s) = true := by decide
theorem part854_checked : part854.all (fun s _ => checkState cert s) = true := by decide
theorem part852_key : checkState cert (10,[1,0,1,0,2],[(0,3),(0,1)]) = true := by decide
theorem part852_checked : part852.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,0,2],[(0,3),(0,1)]) () part853 part854 part852_key part853_checked part854_checked
theorem part856_checked : part856.all (fun s _ => checkState cert s) = true := by decide
theorem part857_checked : part857.all (fun s _ => checkState cert s) = true := by decide
theorem part855_key : checkState cert (10,[1,0,1,0,3],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part855_checked : part855.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,0,3],[(0,3),(0,3),(0,2)]) () part856 part857 part855_key part856_checked part857_checked
theorem part851_key : checkState cert (10,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part851_checked : part851.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,0,2],[(0,3),(0,3),(0,3),(0,2)]) () part852 part855 part851_key part852_checked part855_checked
theorem part860_checked : part860.all (fun s _ => checkState cert s) = true := by decide
theorem part861_checked : part861.all (fun s _ => checkState cert s) = true := by decide
theorem part859_key : checkState cert (10,[1,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part859_checked : part859.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,2],[(0,3),(0,3),(0,3),(0,2)]) () part860 part861 part859_key part860_checked part861_checked
theorem part863_checked : part863.all (fun s _ => checkState cert s) = true := by decide
theorem part864_checked : part864.all (fun s _ => checkState cert s) = true := by decide
theorem part862_key : checkState cert (10,[1,0,1,4],[(0,3),(0,1)]) = true := by decide
theorem part862_checked : part862.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,4],[(0,3),(0,1)]) () part863 part864 part862_key part863_checked part864_checked
theorem part858_key : checkState cert (10,[1,0,1,2,1],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part858_checked : part858.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,2,1],[(0,3),(0,3),(0,1)]) () part859 part862 part858_key part859_checked part862_checked
theorem part850_key : checkState cert (10,[1,0,1,2],[(0,3),(0,1)]) = true := by decide
theorem part850_checked : part850.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,2],[(0,3),(0,1)]) () part851 part858 part850_key part851_checked part858_checked
theorem part834_key : checkState cert (10,[1,0,1,0,0],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part834_checked : part834.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,0,0],[(0,3),(0,3),(0,1)]) () part835 part850 part834_key part835_checked part850_checked
theorem part869_checked : part869.all (fun s _ => checkState cert s) = true := by decide
theorem part870_checked : part870.all (fun s _ => checkState cert s) = true := by decide
theorem part868_key : checkState cert (10,[1,0,1,5,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part868_checked : part868.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,5,2],[(0,3),(0,3),(0,1)]) () part869 part870 part868_key part869_checked part870_checked
theorem part872_checked : part872.all (fun s _ => checkState cert s) = true := by decide
theorem part873_checked : part873.all (fun s _ => checkState cert s) = true := by decide
theorem part871_key : checkState cert (10,[1,0,4],[(2,3),(0,3),(0,1)]) = true := by decide
theorem part871_checked : part871.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,4],[(2,3),(0,3),(0,1)]) () part872 part873 part871_key part872_checked part873_checked
theorem part867_key : checkState cert (10,[1,0,2],[(1,3),(0,3),(0,1)]) = true := by decide
theorem part867_checked : part867.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,2],[(1,3),(0,3),(0,1)]) () part868 part871 part867_key part868_checked part871_checked
theorem part876_checked : part876.all (fun s _ => checkState cert s) = true := by decide
theorem part877_checked : part877.all (fun s _ => checkState cert s) = true := by decide
theorem part875_key : checkState cert (10,[1,1,0,0,1],[(0,3),(0,1)]) = true := by decide
theorem part875_checked : part875.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,0,0,1],[(0,3),(0,1)]) () part876 part877 part875_key part876_checked part877_checked
theorem part879_checked : part879.all (fun s _ => checkState cert s) = true := by decide
theorem part880_checked : part880.all (fun s _ => checkState cert s) = true := by decide
theorem part878_key : checkState cert (10,[1,1,0,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part878_checked : part878.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,0,2],[(0,3),(0,3),(0,3)]) () part879 part880 part878_key part879_checked part880_checked
theorem part874_key : checkState cert (10,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part874_checked : part874.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,0,0,1],[(0,3),(0,3),(0,3),(0,2)]) () part875 part878 part874_key part875_checked part878_checked
theorem part866_key : checkState cert (10,[1,0,4,1,2],[(2,3),(0,3),(0,1)]) = true := by decide
theorem part866_checked : part866.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,4,1,2],[(2,3),(0,3),(0,1)]) () part867 part874 part866_key part867_checked part874_checked
theorem part884_checked : part884.all (fun s _ => checkState cert s) = true := by decide
theorem part885_checked : part885.all (fun s _ => checkState cert s) = true := by decide
theorem part883_key : checkState cert (10,[1,1,2],[(0,2)]) = true := by decide
theorem part883_checked : part883.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,2],[(0,2)]) () part884 part885 part883_key part884_checked part885_checked
theorem part887_checked : part887.all (fun s _ => checkState cert s) = true := by decide
theorem part888_checked : part888.all (fun s _ => checkState cert s) = true := by decide
theorem part886_key : checkState cert (10,[1,1,2,1,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part886_checked : part886.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,2,1,2],[(0,3),(0,3),(0,1)]) () part887 part888 part886_key part887_checked part888_checked
theorem part882_key : checkState cert (10,[1,1,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part882_checked : part882.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,2],[(0,3),(0,3),(0,3),(0,1)]) () part883 part886 part882_key part883_checked part886_checked
theorem part891_checked : part891.all (fun s _ => checkState cert s) = true := by decide
theorem part892_checked : part892.all (fun s _ => checkState cert s) = true := by decide
theorem part890_key : checkState cert (10,[1,1,4],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part890_checked : part890.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,4],[(0,3),(0,3),(0,3),(0,2)]) () part891 part892 part890_key part891_checked part892_checked
theorem part894_checked : part894.all (fun s _ => checkState cert s) = true := by decide
theorem part895_checked : part895.all (fun s _ => checkState cert s) = true := by decide
theorem part893_key : checkState cert (10,[1,1,5,2,1],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part893_checked : part893.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,5,2,1],[(0,3),(0,3),(0,1)]) () part894 part895 part893_key part894_checked part895_checked
theorem part889_key : checkState cert (10,[1,1,5,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part889_checked : part889.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,5,2],[(0,3),(0,3),(0,3)]) () part890 part893 part889_key part890_checked part893_checked
theorem part881_key : checkState cert (10,[1,1,4],[(0,3),(0,1)]) = true := by decide
theorem part881_checked : part881.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,4],[(0,3),(0,1)]) () part882 part889 part881_key part882_checked part889_checked
theorem part865_key : checkState cert (10,[1,1,0,3,2],[(0,3),(0,3)]) = true := by decide
theorem part865_checked : part865.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,1,0,3,2],[(0,3),(0,3)]) () part866 part881 part865_key part866_checked part881_checked
theorem part833_key : checkState cert (10,[1,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part833_checked : part833.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) () part834 part865 part833_key part834_checked part865_checked
theorem part769_key : checkState cert (10,[1,0,0,0,1],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part769_checked : part769.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,0,0,0,1],[(0,3),(0,3),(0,3)]) () part770 part833 part769_key part770_checked part833_checked
theorem part902_checked : part902.all (fun s _ => checkState cert s) = true := by decide
theorem part903_checked : part903.all (fun s _ => checkState cert s) = true := by decide
theorem part901_key : checkState cert (10,[1,4],[(0,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part901_checked : part901.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,4],[(0,1),(2,3),(0,3),(0,1)]) () part902 part903 part901_key part902_checked part903_checked
theorem part905_checked : part905.all (fun s _ => checkState cert s) = true := by decide
theorem part906_checked : part906.all (fun s _ => checkState cert s) = true := by decide
theorem part904_key : checkState cert (10,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3)]) = true := by decide
theorem part904_checked : part904.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,4,1,2,1],[(0,1),(2,3),(0,3),(0,3)]) () part905 part906 part904_key part905_checked part906_checked
theorem part900_key : checkState cert (10,[1,4,1,2],[(0,1),(2,3),(0,3),(0,2)]) = true := by decide
theorem part900_checked : part900.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,4,1,2],[(0,1),(2,3),(0,3),(0,2)]) () part901 part904 part900_key part901_checked part904_checked
theorem part909_checked : part909.all (fun s _ => checkState cert s) = true := by decide
theorem part910_checked : part910.all (fun s _ => checkState cert s) = true := by decide
theorem part908_key : checkState cert (10,[2,0,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part908_checked : part908.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,0,2],[(0,3),(0,3),(0,1)]) () part909 part910 part908_key part909_checked part910_checked
theorem part912_checked : part912.all (fun s _ => checkState cert s) = true := by decide
theorem part913_checked : part913.all (fun s _ => checkState cert s) = true := by decide
theorem part911_key : checkState cert (10,[2,0,3,2,1],[(0,3),(0,2)]) = true := by decide
theorem part911_checked : part911.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,0,3,2,1],[(0,3),(0,2)]) () part912 part913 part911_key part912_checked part913_checked
theorem part907_key : checkState cert (10,[2,0,3,2],[(0,3),(0,3)]) = true := by decide
theorem part907_checked : part907.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,0,3,2],[(0,3),(0,3)]) () part908 part911 part907_key part908_checked part911_checked
theorem part899_key : checkState cert (10,[2,0,0,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part899_checked : part899.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,0,0,1,2],[(0,3),(0,3),(0,2)]) () part900 part907 part899_key part900_checked part907_checked
theorem part917_checked : part917.all (fun s _ => checkState cert s) = true := by decide
theorem part918_checked : part918.all (fun s _ => checkState cert s) = true := by decide
theorem part916_key : checkState cert (10,[2,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part916_checked : part916.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,2],[(0,3),(0,3),(0,3)]) () part917 part918 part916_key part917_checked part918_checked
theorem part920_checked : part920.all (fun s _ => checkState cert s) = true := by decide
theorem part921_checked : part921.all (fun s _ => checkState cert s) = true := by decide
theorem part919_key : checkState cert (10,[2,2,1,2,1],[(0,3),(0,2)]) = true := by decide
theorem part919_checked : part919.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,2,1,2,1],[(0,3),(0,2)]) () part920 part921 part919_key part920_checked part921_checked
theorem part915_key : checkState cert (10,[2,2,1,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part915_checked : part915.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,2,1,2],[(0,3),(0,3),(0,1)]) () part916 part919 part915_key part916_checked part919_checked
theorem part924_checked : part924.all (fun s _ => checkState cert s) = true := by decide
theorem part925_checked : part925.all (fun s _ => checkState cert s) = true := by decide
theorem part923_key : checkState cert (10,[2,4],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part923_checked : part923.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,4],[(0,3),(0,3),(0,3),(0,2)]) () part924 part925 part923_key part924_checked part925_checked
theorem part927_checked : part927.all (fun s _ => checkState cert s) = true := by decide
theorem part928_checked : part928.all (fun s _ => checkState cert s) = true := by decide
theorem part926_key : checkState cert (10,[2,5,2,1,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part926_checked : part926.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,5,2,1,2],[(0,3),(0,3),(0,3)]) () part927 part928 part926_key part927_checked part928_checked
theorem part922_key : checkState cert (10,[2,5,2],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part922_checked : part922.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,5,2],[(0,3),(0,3),(0,3),(0,1)]) () part923 part926 part922_key part923_checked part926_checked
theorem part914_key : checkState cert (10,[2,2,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) = true := by decide
theorem part914_checked : part914.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,2,1,2,1],[(0,3),(0,3),(0,3),(0,2),(0,1)]) () part915 part922 part914_key part915_checked part922_checked
theorem part898_key : checkState cert (10,[2,0,3,2,1],[(0,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part898_checked : part898.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[2,0,3,2,1],[(0,3),(0,3),(0,3),(0,2)]) () part899 part914 part898_key part899_checked part914_checked
theorem part933_checked : part933.all (fun s _ => checkState cert s) = true := by decide
theorem part934_checked : part934.all (fun s _ => checkState cert s) = true := by decide
theorem part932_key : checkState cert (10,[5],[(0,2),(2,3),(0,3),(0,3)]) = true := by decide
theorem part932_checked : part932.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[5],[(0,2),(2,3),(0,3),(0,3)]) () part933 part934 part932_key part933_checked part934_checked
theorem part936_checked : part936.all (fun s _ => checkState cert s) = true := by decide
theorem part937_checked : part937.all (fun s _ => checkState cert s) = true := by decide
theorem part935_key : checkState cert (10,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part935_checked : part935.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[5,1,2,1,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part936 part937 part935_key part936_checked part937_checked
theorem part931_key : checkState cert (10,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part931_checked : part931.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[5,1,2],[(0,2),(2,3),(0,3),(0,3),(0,1)]) () part932 part935 part931_key part932_checked part935_checked
theorem part940_checked : part940.all (fun s _ => checkState cert s) = true := by decide
theorem part941_checked : part941.all (fun s _ => checkState cert s) = true := by decide
theorem part939_key : checkState cert (11,[0,0,0,0,1],[]) = true := by decide
theorem part939_checked : part939.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,0,1],[]) () part940 part941 part939_key part940_checked part941_checked
theorem part943_checked : part943.all (fun s _ => checkState cert s) = true := by decide
theorem part944_checked : part944.all (fun s _ => checkState cert s) = true := by decide
theorem part942_key : checkState cert (11,[0,0,0,1,0],[(0,3),(0,1)]) = true := by decide
theorem part942_checked : part942.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,1,0],[(0,3),(0,1)]) () part943 part944 part942_key part943_checked part944_checked
theorem part938_key : checkState cert (11,[0,0,0,0,1],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part938_checked : part938.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,0,1],[(0,3),(0,3),(0,1)]) () part939 part942 part938_key part939_checked part942_checked
theorem part930_key : checkState cert (11,[0,0,0,0,0],[(0,3),(0,2)]) = true := by decide
theorem part930_checked : part930.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,0,0],[(0,3),(0,2)]) () part931 part938 part930_key part931_checked part938_checked
theorem part948_checked : part948.all (fun s _ => checkState cert s) = true := by decide
theorem part949_checked : part949.all (fun s _ => checkState cert s) = true := by decide
theorem part947_key : checkState cert (11,[0,0,0,1,0],[(2,3),(0,3),(0,3),(0,3)]) = true := by decide
theorem part947_checked : part947.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,1,0],[(2,3),(0,3),(0,3),(0,3)]) () part948 part949 part947_key part948_checked part949_checked
theorem part951_checked : part951.all (fun s _ => checkState cert s) = true := by decide
theorem part952_checked : part952.all (fun s _ => checkState cert s) = true := by decide
theorem part950_key : checkState cert (11,[0,0,0,1,4],[(0,3),(0,1)]) = true := by decide
theorem part950_checked : part950.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,1,4],[(0,3),(0,1)]) () part951 part952 part950_key part951_checked part952_checked
theorem part946_key : checkState cert (11,[0,0,0,1,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part946_checked : part946.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,1,2],[(0,3),(0,3),(0,1)]) () part947 part950 part946_key part947_checked part950_checked
theorem part955_checked : part955.all (fun s _ => checkState cert s) = true := by decide
theorem part956_checked : part956.all (fun s _ => checkState cert s) = true := by decide
theorem part954_key : checkState cert (11,[0,0,0,1,5],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part954_checked : part954.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,1,5],[(0,3),(0,3),(0,1)]) () part955 part956 part954_key part955_checked part956_checked
theorem part958_checked : part958.all (fun s _ => checkState cert s) = true := by decide
theorem part959_checked : part959.all (fun s _ => checkState cert s) = true := by decide
theorem part957_key : checkState cert (11,[0,0,1,0,2],[(0,1),(2,3),(0,3),(0,2)]) = true := by decide
theorem part957_checked : part957.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,0,2],[(0,1),(2,3),(0,3),(0,2)]) () part958 part959 part957_key part958_checked part959_checked
theorem part953_key : checkState cert (11,[0,0,1,0,0],[(0,3),(0,3)]) = true := by decide
theorem part953_checked : part953.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,0,0],[(0,3),(0,3)]) () part954 part957 part953_key part954_checked part957_checked
theorem part945_key : checkState cert (11,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part945_checked : part945.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,1,4],[(0,3),(0,3),(0,3),(0,1)]) () part946 part953 part945_key part946_checked part953_checked
theorem part929_key : checkState cert (11,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part929_checked : part929.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,0,1,0],[(0,3),(0,3),(0,3),(0,1)]) () part930 part945 part929_key part930_checked part945_checked
theorem part897_key : checkState cert (10,[3],[(0,2),(1,3),(0,3),(0,2)]) = true := by decide
theorem part897_checked : part897.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[3],[(0,2),(1,3),(0,3),(0,2)]) () part898 part929 part897_key part898_checked part929_checked
theorem part965_checked : part965.all (fun s _ => checkState cert s) = true := by decide
theorem part966_checked : part966.all (fun s _ => checkState cert s) = true := by decide
theorem part964_key : checkState cert (11,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) = true := by decide
theorem part964_checked : part964.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,0,2],[(0,3),(0,3),(0,3),(0,1),(0,1)]) () part965 part966 part964_key part965_checked part966_checked
theorem part968_checked : part968.all (fun s _ => checkState cert s) = true := by decide
theorem part969_checked : part969.all (fun s _ => checkState cert s) = true := by decide
theorem part967_key : checkState cert (11,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part967_checked : part967.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,0,3],[(0,3),(0,3),(0,3),(0,1)]) () part968 part969 part967_key part968_checked part969_checked
theorem part963_key : checkState cert (11,[0,0,1,0,3],[(0,2)]) = true := by decide
theorem part963_checked : part963.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,0,3],[(0,2)]) () part964 part967 part963_key part964_checked part967_checked
theorem part972_checked : part972.all (fun s _ => checkState cert s) = true := by decide
theorem part973_checked : part973.all (fun s _ => checkState cert s) = true := by decide
theorem part971_key : checkState cert (11,[0,0,1,2,1],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part971_checked : part971.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,2,1],[(0,3),(0,3),(0,1)]) () part972 part973 part971_key part972_checked part973_checked
theorem part975_checked : part975.all (fun s _ => checkState cert s) = true := by decide
theorem part976_checked : part976.all (fun s _ => checkState cert s) = true := by decide
theorem part974_key : checkState cert (11,[0,0,1,5,2],[(0,3)]) = true := by decide
theorem part974_checked : part974.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,5,2],[(0,3)]) () part975 part976 part974_key part975_checked part976_checked
theorem part970_key : checkState cert (11,[0,0,1,4],[(0,3),(0,2)]) = true := by decide
theorem part970_checked : part970.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,4],[(0,3),(0,2)]) () part971 part974 part970_key part971_checked part974_checked
theorem part962_key : checkState cert (11,[0,0,1,2],[(1,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part962_checked : part962.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,2],[(1,3),(0,3),(0,3),(0,2)]) () part963 part970 part962_key part963_checked part970_checked
theorem part980_checked : part980.all (fun s _ => checkState cert s) = true := by decide
theorem part981_checked : part981.all (fun s _ => checkState cert s) = true := by decide
theorem part979_key : checkState cert (11,[0,1,0,0,1],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part979_checked : part979.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,0,0,1],[(0,3),(0,3),(0,3)]) () part980 part981 part979_key part980_checked part981_checked
theorem part983_checked : part983.all (fun s _ => checkState cert s) = true := by decide
theorem part984_checked : part984.all (fun s _ => checkState cert s) = true := by decide
theorem part982_key : checkState cert (11,[0,1,0,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part982_checked : part982.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,0,2],[(0,3),(0,3),(0,3)]) () part983 part984 part982_key part983_checked part984_checked
theorem part978_key : checkState cert (11,[0,1,0,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part978_checked : part978.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,0,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part979 part982 part978_key part979_checked part982_checked
theorem part987_checked : part987.all (fun s _ => checkState cert s) = true := by decide
theorem part988_checked : part988.all (fun s _ => checkState cert s) = true := by decide
theorem part986_key : checkState cert (11,[0,1,0,3,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part986_checked : part986.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,0,3,2],[(0,3),(0,3),(0,3)]) () part987 part988 part986_key part987_checked part988_checked
theorem part990_checked : part990.all (fun s _ => checkState cert s) = true := by decide
theorem part991_checked : part991.all (fun s _ => checkState cert s) = true := by decide
theorem part989_key : checkState cert (11,[0,1,2,1,2],[(0,3),(0,3),(0,2)]) = true := by decide
theorem part989_checked : part989.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,2,1,2],[(0,3),(0,3),(0,2)]) () part990 part991 part989_key part990_checked part991_checked
theorem part985_key : checkState cert (11,[0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,1)]) = true := by decide
theorem part985_checked : part985.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,2],[(0,1),(1,3),(0,3),(0,3),(0,1)]) () part986 part989 part985_key part986_checked part989_checked
theorem part977_key : checkState cert (11,[0,1,0,3,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part977_checked : part977.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,0,3,2],[(0,2),(2,3),(0,3),(0,3),(0,2)]) () part978 part985 part977_key part978_checked part985_checked
theorem part961_key : checkState cert (11,[0,0,1,5,2],[(0,3),(0,3),(0,3)]) = true := by decide
theorem part961_checked : part961.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,5,2],[(0,3),(0,3),(0,3)]) () part962 part977 part961_key part962_checked part977_checked
theorem part996_checked : part996.all (fun s _ => checkState cert s) = true := by decide
theorem part997_checked : part997.all (fun s _ => checkState cert s) = true := by decide
theorem part995_key : checkState cert (11,[0,1,5,2],[(0,3),(0,2)]) = true := by decide
theorem part995_checked : part995.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,5,2],[(0,3),(0,2)]) () part996 part997 part995_key part996_checked part997_checked
theorem part999_checked : part999.all (fun s _ => checkState cert s) = true := by decide
theorem part1000_checked : part1000.all (fun s _ => checkState cert s) = true := by decide
theorem part998_key : checkState cert (11,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1),(0,1)]) = true := by decide
theorem part998_checked : part998.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,5,2,1],[(0,3),(0,3),(0,3),(0,1),(0,1)]) () part999 part1000 part998_key part999_checked part1000_checked
theorem part994_key : checkState cert (11,[0,1,5,2,1],[(0,3),(0,1)]) = true := by decide
theorem part994_checked : part994.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,5,2,1],[(0,3),(0,1)]) () part995 part998 part994_key part995_checked part998_checked
theorem part1003_checked : part1003.all (fun s _ => checkState cert s) = true := by decide
theorem part1004_checked : part1004.all (fun s _ => checkState cert s) = true := by decide
theorem part1002_key : checkState cert (11,[1,0,2],[(0,3),(2,3),(0,3),(0,1)]) = true := by decide
theorem part1002_checked : part1002.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,0,2],[(0,3),(2,3),(0,3),(0,1)]) () part1003 part1004 part1002_key part1003_checked part1004_checked
theorem part1006_checked : part1006.all (fun s _ => checkState cert s) = true := by decide
theorem part1007_checked : part1007.all (fun s _ => checkState cert s) = true := by decide
theorem part1005_key : checkState cert (11,[1,0,3,2],[(0,3),(2,3),(0,3),(0,2)]) = true := by decide
theorem part1005_checked : part1005.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,0,3,2],[(0,3),(2,3),(0,3),(0,2)]) () part1006 part1007 part1005_key part1006_checked part1007_checked
theorem part1001_key : checkState cert (11,[1,0,3,2],[(0,3),(0,3)]) = true := by decide
theorem part1001_checked : part1001.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,0,3,2],[(0,3),(0,3)]) () part1002 part1005 part1001_key part1002_checked part1005_checked
theorem part993_key : checkState cert (11,[1,0,2],[(0,3),(0,1)]) = true := by decide
theorem part993_checked : part993.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,0,2],[(0,3),(0,1)]) () part994 part1001 part993_key part994_checked part1001_checked
theorem part1011_checked : part1011.all (fun s _ => checkState cert s) = true := by decide
theorem part1012_checked : part1012.all (fun s _ => checkState cert s) = true := by decide
theorem part1010_key : checkState cert (11,[1,0,3,2,1],[(0,3),(2,3),(0,3),(0,2)]) = true := by decide
theorem part1010_checked : part1010.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,0,3,2,1],[(0,3),(2,3),(0,3),(0,2)]) () part1011 part1012 part1010_key part1011_checked part1012_checked
theorem part1014_checked : part1014.all (fun s _ => checkState cert s) = true := by decide
theorem part1015_checked : part1015.all (fun s _ => checkState cert s) = true := by decide
theorem part1013_key : checkState cert (11,[1,2,1,2],[(0,3),(0,3),(0,1)]) = true := by decide
theorem part1013_checked : part1013.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,2,1,2],[(0,3),(0,3),(0,1)]) () part1014 part1015 part1013_key part1014_checked part1015_checked
theorem part1009_key : checkState cert (11,[1,2],[(0,2),(1,3),(0,3),(0,2)]) = true := by decide
theorem part1009_checked : part1009.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,2],[(0,2),(1,3),(0,3),(0,2)]) () part1010 part1013 part1009_key part1010_checked part1013_checked
theorem part1018_checked : part1018.all (fun s _ => checkState cert s) = true := by decide
theorem part1019_checked : part1019.all (fun s _ => checkState cert s) = true := by decide
theorem part1017_key : checkState cert (11,[1,4],[(0,3),(0,3)]) = true := by decide
theorem part1017_checked : part1017.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,4],[(0,3),(0,3)]) () part1018 part1019 part1017_key part1018_checked part1019_checked
theorem part1021_checked : part1021.all (fun s _ => checkState cert s) = true := by decide
theorem part1022_checked : part1022.all (fun s _ => checkState cert s) = true := by decide
theorem part1020_key : checkState cert (11,[1,5,2,1,2],[(0,3),(0,3)]) = true := by decide
theorem part1020_checked : part1020.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,5,2,1,2],[(0,3),(0,3)]) () part1021 part1022 part1020_key part1021_checked part1022_checked
theorem part1016_key : checkState cert (11,[1,5,2],[(0,3),(0,3)]) = true := by decide
theorem part1016_checked : part1016.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,5,2],[(0,3),(0,3)]) () part1017 part1020 part1016_key part1017_checked part1020_checked
theorem part1008_key : checkState cert (11,[1,2,1,2,1],[(0,3),(0,3)]) = true := by decide
theorem part1008_checked : part1008.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,2,1,2,1],[(0,3),(0,3)]) () part1009 part1016 part1008_key part1009_checked part1016_checked
theorem part992_key : checkState cert (11,[1,0,3,2,1],[(0,3),(0,3)]) = true := by decide
theorem part992_checked : part992.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[1,0,3,2,1],[(0,3),(0,3)]) () part993 part1008 part992_key part993_checked part1008_checked
theorem part960_key : checkState cert (11,[0,1,4],[(0,3),(0,3)]) = true := by decide
theorem part960_checked : part960.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,1,4],[(0,3),(0,3)]) () part961 part992 part960_key part961_checked part992_checked
theorem part896_key : checkState cert (11,[0,0,1,0,2],[(0,3),(0,1)]) = true := by decide
theorem part896_checked : part896.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (11,[0,0,1,0,2],[(0,3),(0,1)]) () part897 part960 part896_key part897_checked part960_checked
theorem part768_key : checkState cert (10,[1,2],[(0,1)]) = true := by decide
theorem part768_checked : part768.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (10,[1,2],[(0,1)]) () part769 part896 part768_key part769_checked part896_checked
theorem part512_key : checkState cert (7,[0,4,1,2,1],[(1,1),(2,3),(0,3),(0,1)]) = true := by decide
theorem part512_checked : part512.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (7,[0,4,1,2,1],[(1,1),(2,3),(0,3),(0,1)]) () part513 part768 part512_key part513_checked part768_checked
theorem part0_key : checkState cert (4,[4],[(5,3),(0,3),(0,3),(0,2)]) = true := by decide
theorem part0_checked : part0.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (4,[4],[(5,3),(0,3),(0,3),(0,2)]) () part1 part512 part0_key part1_checked part512_checked

theorem graph_checked : check cert = true :=
  check_from_parts cert (by decide) part0_checked
theorem local_checked : checkLocalAll chunkEncoding table cert = true := by decide
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,12,13,2,17,23,10,24,10,21]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert chunkEncoding table cert graph_checked local_checked m hm)
#print axioms cover
end BB6.Agent2Raw132LCFastBank.L5106
