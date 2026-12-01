import Raw132LCFastBridge
import Raw132RunStackFastChunks
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LCFastBank.L10395
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2RunStackFast BB6.Agent2RunStackEncoding
/-- 1RB0LA1RC1RD0RD---0RE1LF1LC1RB1LD1RA; generated from a finite unbounded-stack closure. -/
def table : PartialMachine := FAR.fromCodes [7,0,11,15,13,24,17,22,10,7,14,3]
def part6 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[],[(4,3),(2,5),(0,5),(0,2)]) ()
(.node (0,[],[(4,3),(2,3),(2,4)]) ()
(.node (0,[],[(4,3)]) ()
(.node (0,[],[]) ()
.empty
.empty)
.empty)
(.node (0,[],[(4,3),(2,5),(0,4),(2,5)]) ()
.empty
.empty))
(.node (0,[],[(4,3),(2,5),(0,5),(0,5)]) ()
(.node (0,[],[(4,3),(2,5),(0,5),(0,3)]) ()
.empty
.empty)
(.node (0,[],[(4,5),(0,2)]) ()
.empty
.empty)))
def part7 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[],[(6,5),(0,5),(0,4),(0,2)]) ()
(.node (0,[],[(6,5),(0,2),(2,4)]) ()
(.node (0,[],[(6,4)]) ()
(.node (0,[],[(4,5),(0,5),(2,4)]) ()
.empty
.empty)
.empty)
(.node (0,[],[(6,5),(0,5),(0,3),(2,5)]) ()
.empty
.empty))
(.node (0,[],[(6,5),(0,5),(0,4),(0,5)]) ()
(.node (0,[],[(6,5),(0,5),(0,4),(0,3)]) ()
.empty
.empty)
(.node (0,[],[(8,3),(2,4)]) ()
.empty
.empty)))
def part5 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[],[(4,5),(0,5),(0,5),(0,1)]) () part6 part7
def part9 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[],[(8,5),(0,5),(0,5),(0,1)]) ()
(.node (0,[],[(8,5),(0,5),(0,2),(2,5)]) ()
(.node (0,[],[(8,5),(0,4),(2,5),(0,5)]) ()
(.node (0,[],[(8,5),(0,4),(2,5),(0,4)]) ()
.empty
.empty)
.empty)
(.node (0,[],[(8,5),(0,5),(0,3)]) ()
.empty
.empty))
(.node (0,[0,2,2,2],[(3,1)]) ()
(.node (0,[],[(8,5),(0,5),(0,5),(2,5)]) ()
.empty
.empty)
(.node (0,[0,2,2,2],[(3,3),(2,5),(0,2)]) ()
.empty
.empty)))
def part10 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,2,2],[(3,4)]) ()
(.node (0,[0,2,2,2],[(3,3),(2,5),(0,5),(0,3)]) ()
(.node (0,[0,2,2,2],[(3,3),(2,5),(0,5),(0,2)]) ()
(.node (0,[0,2,2,2],[(3,3),(2,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,2,2],[(3,3),(2,5),(0,5),(0,5)]) ()
.empty
.empty))
(.node (0,[0,2,2,2],[(3,4),(0,2),(0,1),(0,2)]) ()
(.node (0,[0,2,2,2],[(3,4),(0,2),(0,1)]) ()
.empty
.empty)
(.node (0,[0,2,2,2],[(3,4),(0,2),(2,5),(0,2)]) ()
.empty
.empty)))
def part8 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,2,2],[(3,3),(2,5),(0,4),(2,5)]) () part9 part10
def part4 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[],[(8,5),(0,4),(2,5),(0,2)]) () part5 part8
def part13 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,2,2],[(3,4),(0,5),(0,1),(0,3)]) ()
(.node (0,[0,2,2,2],[(3,4),(0,5),(0,1)]) ()
(.node (0,[0,2,2,2],[(3,4),(0,3)]) ()
(.node (0,[0,2,2,2],[(3,4),(0,2),(2,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,2,2],[(3,4),(0,5),(0,1),(0,2)]) ()
.empty
.empty))
(.node (0,[0,2,2,2],[(3,4),(0,5),(2,5),(0,2)]) ()
(.node (0,[0,2,2,2],[(3,4),(0,5),(0,1),(0,5)]) ()
.empty
.empty)
(.node (0,[0,2,2,2],[(3,4),(0,5),(2,5),(0,4)]) ()
.empty
.empty)))
def part14 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,2,2],[(3,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[0,2,2,2],[(3,5),(0,1),(2,5),(0,2)]) ()
(.node (0,[0,2,2,2],[(3,5),(0,1),(0,1),(0,2)]) ()
(.node (0,[0,2,2,2],[(3,5),(0,1),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,2,2],[(3,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty))
(.node (0,[0,2,2,2],[(3,5),(0,2),(0,2),(0,1)]) ()
(.node (0,[0,2,2,2],[(3,5),(0,2)]) ()
.empty
.empty)
(.node (0,[0,2,2,2],[(3,5),(0,2),(0,2),(2,5)]) ()
.empty
.empty)))
def part12 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,2,2],[(3,4),(0,5),(2,5),(0,5)]) () part13 part14
def part16 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,2,2],[(3,5),(0,4),(0,1),(0,3)]) ()
(.node (0,[0,2,2,2],[(3,5),(0,4),(0,1)]) ()
(.node (0,[0,2,2,2],[(3,5),(0,2),(0,5),(2,5)]) ()
(.node (0,[0,2,2,2],[(3,5),(0,2),(0,5),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,2,2],[(3,5),(0,4),(0,1),(0,2)]) ()
.empty
.empty))
(.node (0,[0,2,2,2],[(3,5),(0,4),(2,5),(0,2)]) ()
(.node (0,[0,2,2,2],[(3,5),(0,4),(0,1),(0,5)]) ()
.empty
.empty)
(.node (0,[0,2,2,2],[(3,5),(0,4),(2,5),(0,4)]) ()
.empty
.empty)))
def part17 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,2,2],[(5,5),(0,4),(2,5),(0,5)]) ()
(.node (0,[0,2,2,2],[(5,5),(0,4),(2,5),(0,2)]) ()
(.node (0,[0,2,2,2],[(5,5),(0,2)]) ()
(.node (0,[0,2,2,2],[(4,3)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,2,2],[(5,5),(0,4),(2,5),(0,4)]) ()
.empty
.empty))
(.node (0,[0,2,2,2],[(5,5),(0,5),(0,2),(2,5)]) ()
(.node (0,[0,2,2,2],[(5,5),(0,5)]) ()
.empty
.empty)
(.node (0,[0,2,2,2],[(5,5),(0,5),(0,3)]) ()
.empty
.empty)))
def part15 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,2,2],[(3,5),(0,4),(2,5),(0,5)]) () part16 part17
def part11 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,2,2],[(3,5),(0,2),(0,3)]) () part12 part15
def part3 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,2,2],[(3,4),(0,2),(2,5),(0,4)]) () part4 part11
def part21 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,2,4],[(3,3),(2,5),(0,5)]) ()
(.node (0,[0,2,2,4],[(3,3),(2,5),(0,2)]) ()
(.node (0,[0,2,2,4],[(3,1)]) ()
(.node (0,[0,2,2,2],[(5,5),(0,5),(0,5),(2,5)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,2,4],[(3,3),(2,5),(0,4),(2,5)]) ()
.empty
.empty))
(.node (0,[0,2,2,4],[(3,3),(2,5),(0,5),(0,3)]) ()
(.node (0,[0,2,2,4],[(3,3),(2,5),(0,5),(0,2)]) ()
.empty
.empty)
(.node (0,[0,2,2,4],[(3,3),(2,5),(0,5),(0,5)]) ()
.empty
.empty)))
def part22 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,2,4],[(3,5),(0,1),(2,5),(0,2)]) ()
(.node (0,[0,2,2,4],[(3,5),(0,1),(0,1),(0,3)]) ()
(.node (0,[0,2,2,4],[(3,5),(0,1),(0,1),(0,2)]) ()
(.node (0,[0,2,2,4],[(3,5),(0,1),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,2,4],[(3,5),(0,1),(0,1),(0,5)]) ()
.empty
.empty))
(.node (0,[0,2,2,4],[(3,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[0,2,2,4],[(3,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty)
(.node (0,[0,2,2,4],[(3,5),(0,2)]) ()
.empty
.empty)))
def part20 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,2,4],[(3,4)]) () part21 part22
def part24 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,2,4],[(3,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[0,2,2,4],[(3,5),(0,4),(0,1),(0,5)]) ()
(.node (0,[0,2,2,4],[(3,5),(0,4),(0,1),(0,3)]) ()
(.node (0,[0,2,2,4],[(3,5),(0,4),(0,1),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,2,4],[(3,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[0,2,2,4],[(4,3)]) ()
(.node (0,[0,2,2,4],[(3,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[0,2,2,4],[(5,4)]) ()
.empty
.empty)))
def part25 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,2,4],[(5,5),(0,5),(0,2),(2,5)]) ()
(.node (0,[0,2,2,4],[(5,5),(0,4),(2,5),(0,5)]) ()
(.node (0,[0,2,2,4],[(5,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[0,2,2,4],[(5,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,2,4],[(5,5),(0,5)]) ()
.empty
.empty))
(.node (0,[0,2,2,4],[(5,5),(0,5),(0,5),(0,1)]) ()
(.node (0,[0,2,2,4],[(5,5),(0,5),(0,3)]) ()
.empty
.empty)
(.node (0,[0,2,2,4],[(5,5),(0,5),(0,5),(2,5)]) ()
.empty
.empty)))
def part23 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,2,4],[(5,5),(0,2)]) () part24 part25
def part19 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,2,4],[(3,5),(0,4),(0,1)]) () part20 part23
def part28 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,4,2],[(3,3),(2,5),(0,2)]) ()
(.node (0,[0,2,4],[(3,5),(0,3),(0,1),(2,5)]) ()
(.node (0,[0,2,4],[(3,5),(0,3),(0,1),(0,1)]) ()
(.node (0,[0,2,4],[(3,3),(2,4)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,4,2],[(3,1)]) ()
.empty
.empty))
(.node (0,[0,2,4,2],[(3,3),(2,5),(0,5)]) ()
(.node (0,[0,2,4,2],[(3,3),(2,5),(0,4),(2,5)]) ()
.empty
.empty)
(.node (0,[0,2,4,2],[(3,3),(2,5),(0,5),(0,2)]) ()
.empty
.empty)))
def part29 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,4,2],[(3,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[0,2,4,2],[(3,5),(0,1),(2,5),(0,2)]) ()
(.node (0,[0,2,4,2],[(3,4)]) ()
(.node (0,[0,2,4,2],[(3,3),(2,5),(0,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,4,2],[(3,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty))
(.node (0,[0,2,4,2],[(3,5),(0,2),(0,2),(0,1)]) ()
(.node (0,[0,2,4,2],[(3,5),(0,2)]) ()
.empty
.empty)
(.node (0,[0,2,4,2],[(3,5),(0,2),(0,2),(2,5)]) ()
.empty
.empty)))
def part27 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,4,2],[(3,3),(2,5),(0,5),(0,3)]) () part28 part29
def part31 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,2,4,2],[(5,5),(0,4),(2,5),(0,2)]) ()
(.node (0,[0,2,4,2],[(4,3)]) ()
(.node (0,[0,2,4,2],[(3,5),(0,2),(0,5),(2,5)]) ()
(.node (0,[0,2,4,2],[(3,5),(0,2),(0,5),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[0,2,4,2],[(5,5),(0,2)]) ()
.empty
.empty))
(.node (0,[0,2,4,2],[(5,5),(0,4),(2,5),(0,5)]) ()
(.node (0,[0,2,4,2],[(5,5),(0,4),(2,5),(0,4)]) ()
.empty
.empty)
(.node (0,[0,2,4,2],[(5,5),(0,5)]) ()
.empty
.empty)))
def part32 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,4],[(2,2)]) ()
(.node (0,[0,2,4,2],[(5,5),(0,5),(0,5),(0,1)]) ()
(.node (0,[0,2,4,2],[(5,5),(0,5),(0,3)]) ()
.empty
.empty)
(.node (0,[0,2,4,2],[(5,5),(0,5),(0,5),(2,5)]) ()
.empty
.empty))
(.node (0,[0,4],[(2,5),(0,5),(0,2),(0,2)]) ()
(.node (0,[0,4],[(2,5),(0,5),(0,1),(2,5)]) ()
.empty
.empty)
(.node (0,[0,4],[(2,5),(0,5),(0,2),(0,3)]) ()
.empty
.empty)))
def part30 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,4,2],[(5,5),(0,5),(0,2),(2,5)]) () part31 part32
def part26 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,4,2],[(3,5),(0,2),(0,3)]) () part27 part30
def part18 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,4],[]) () part19 part26
def part2 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,2,2,2],[(5,5),(0,5),(0,5),(0,1)]) () part3 part18
def part37 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,4,2,2],[(2,2)]) ()
(.node (0,[0,4],[(3,5),(0,1),(2,4)]) ()
(.node (0,[0,4],[(3,3)]) ()
(.node (0,[0,4],[(2,5),(2,4)]) ()
.empty
.empty)
.empty)
(.node (0,[0,4],[(3,5),(0,5),(0,1),(0,1)]) ()
.empty
.empty))
(.node (0,[0,4,2,2],[(3,3),(2,5),(0,2)]) ()
(.node (0,[0,4,2,2],[(3,1)]) ()
.empty
.empty)
(.node (0,[0,4,2,2],[(3,3),(2,5),(0,4),(2,5)]) ()
.empty
.empty)))
def part38 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,4,2,2],[(3,5),(0,1),(2,5),(0,2)]) ()
(.node (0,[0,4,2,2],[(3,3),(2,5),(0,5),(0,5)]) ()
(.node (0,[0,4,2,2],[(3,3),(2,5),(0,5),(0,3)]) ()
(.node (0,[0,4,2,2],[(3,3),(2,5),(0,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[0,4,2,2],[(3,4)]) ()
.empty
.empty))
(.node (0,[0,4,2,2],[(3,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[0,4,2,2],[(3,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty)
(.node (0,[0,4,2,2],[(3,5),(0,2)]) ()
.empty
.empty)))
def part36 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,4,2,2],[(3,3),(2,5),(0,5)]) () part37 part38
def part40 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[0,4,2,2],[(3,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[0,4,2,2],[(3,5),(0,4),(0,1),(0,5)]) ()
(.node (0,[0,4,2,2],[(3,5),(0,4),(0,1),(0,3)]) ()
(.node (0,[0,4,2,2],[(3,5),(0,4),(0,1),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[0,4,2,2],[(3,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[0,4,2,2],[(4,3)]) ()
(.node (0,[0,4,2,2],[(3,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[0,4,2,4],[(2,2)]) ()
.empty
.empty)))
def part41 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2],[(2,2),(2,5),(0,5),(0,2)]) ()
(.node (0,[2],[(2,2),(2,3),(2,4)]) ()
(.node (0,[2],[(2,2)]) ()
(.node (0,[0,6,4],[(2,2)]) ()
.empty
.empty)
.empty)
(.node (0,[2],[(2,2),(2,5),(0,4),(2,5)]) ()
.empty
.empty))
(.node (0,[2],[(2,2),(2,5),(0,5),(0,5)]) ()
(.node (0,[2],[(2,2),(2,5),(0,5),(0,3)]) ()
.empty
.empty)
(.node (0,[2],[(2,5),(0,1)]) ()
.empty
.empty)))
def part39 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,4,4,2],[(2,2)]) () part40 part41
def part35 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,4,2,2],[(3,5),(0,4),(0,1)]) () part36 part39
def part44 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2],[(3,2),(2,5),(0,4),(2,5)]) ()
(.node (0,[2],[(3,2)]) ()
(.node (0,[2],[(2,5),(0,5),(0,5),(2,5)]) ()
(.node (0,[2],[(2,5),(0,5),(0,5),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[2],[(3,2),(2,3),(2,4)]) ()
.empty
.empty))
(.node (0,[2],[(3,2),(2,5),(0,5),(0,3)]) ()
(.node (0,[2],[(3,2),(2,5),(0,5),(0,2)]) ()
.empty
.empty)
(.node (0,[2],[(3,2),(2,5),(0,5),(0,5)]) ()
.empty
.empty)))
def part45 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,0,4,2],[(2,2)]) ()
(.node (0,[2,0,2,2],[(2,2)]) ()
(.node (0,[2],[(3,5),(0,5),(0,4),(0,1)]) ()
(.node (0,[2],[(3,5),(0,4),(2,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,0,2,4],[(2,2)]) ()
.empty
.empty))
(.node (0,[2,2,2,2],[(3,2)]) ()
(.node (0,[2,2,2,2],[(3,1)]) ()
.empty
.empty)
(.node (0,[2,2,2,2],[(3,4)]) ()
.empty
.empty)))
def part43 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2],[(3,5),(0,1)]) () part44 part45
def part47 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,2,2],[(3,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[2,2,2,2],[(3,5),(0,2)]) ()
(.node (0,[2,2,2,2],[(3,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[2,2,2,2],[(3,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,2,2],[(3,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[2,2,2,2],[(3,5),(0,5)]) ()
(.node (0,[2,2,2,2],[(3,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[2,2,2,2],[(3,5),(0,5),(0,2),(0,1)]) ()
.empty
.empty)))
def part48 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,2,2],[(6,3),(2,5),(0,5),(0,2)]) ()
(.node (0,[2,2,2,2],[(6,3),(2,5),(0,4),(2,5)]) ()
(.node (0,[2,2,2,2],[(6,3),(2,5),(0,2)]) ()
.empty
.empty)
(.node (0,[2,2,2,2],[(6,3),(2,5),(0,5)]) ()
.empty
.empty))
(.node (0,[2,2,2,2],[(6,3),(2,5),(0,5),(0,5)]) ()
(.node (0,[2,2,2,2],[(6,3),(2,5),(0,5),(0,3)]) ()
.empty
.empty)
(.node (0,[2,2,2,2],[(6,4)]) ()
.empty
.empty)))
def part46 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2,2],[(3,5),(0,5),(0,2),(2,5)]) () part47 part48
def part42 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2,2],[(3,5),(0,1),(2,5),(0,2)]) () part43 part46
def part34 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2],[(2,5),(0,4),(2,4)]) () part35 part42
def part52 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,2,2],[(6,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[2,2,2,2],[(6,5),(0,2)]) ()
(.node (0,[2,2,2,2],[(6,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[2,2,2,2],[(6,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,2,2],[(6,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[2,2,2,2],[(6,5),(0,5)]) ()
(.node (0,[2,2,2,2],[(6,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[2,2,2,2],[(6,5),(0,5),(0,2),(2,5)]) ()
.empty
.empty)))
def part53 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,2,2],[(8,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[2,2,2,2],[(8,5),(0,2)]) ()
(.node (0,[2,2,2,2],[(6,5),(0,5),(0,5),(2,5)]) ()
(.node (0,[2,2,2,2],[(6,5),(0,5),(0,5),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,2,2],[(8,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[2,2,2,2],[(8,5),(0,5)]) ()
(.node (0,[2,2,2,2],[(8,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[2,2,2,2],[(8,5),(0,5),(0,2),(2,5)]) ()
.empty
.empty)))
def part51 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2,2],[(6,5),(0,5),(0,3)]) () part52 part53
def part55 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,2,4],[(3,5),(0,1),(2,5),(0,2)]) ()
(.node (0,[2,2,2,4],[(3,2)]) ()
(.node (0,[2,2,2,2],[(8,5),(0,5),(0,5),(2,5)]) ()
(.node (0,[2,2,2,2],[(8,5),(0,5),(0,5),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,2,4],[(3,4)]) ()
.empty
.empty))
(.node (0,[2,2,2,4],[(3,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[2,2,2,4],[(3,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty)
(.node (0,[2,2,2,4],[(3,5),(0,2)]) ()
.empty
.empty)))
def part56 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,2,4],[(3,5),(0,5),(0,2),(2,5)]) ()
(.node (0,[2,2,2,4],[(3,5),(0,5)]) ()
(.node (0,[2,2,2,4],[(3,5),(0,4),(2,5),(0,5)]) ()
(.node (0,[2,2,2,4],[(3,5),(0,4),(2,5),(0,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,2,4],[(3,5),(0,5),(0,2),(0,1)]) ()
.empty
.empty))
(.node (0,[2,2,2,4],[(6,3),(2,5),(0,4),(2,5)]) ()
(.node (0,[2,2,2,4],[(6,3),(2,5),(0,2)]) ()
.empty
.empty)
(.node (0,[2,2,2,4],[(6,3),(2,5),(0,5)]) ()
.empty
.empty)))
def part54 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2,4],[(3,5),(0,4),(2,5),(0,2)]) () part55 part56
def part50 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2,2],[(8,5),(0,5),(0,3)]) () part51 part54
def part59 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,2,4],[(6,5),(0,1),(2,5),(0,4)]) ()
(.node (0,[2,2,2,4],[(6,4)]) ()
(.node (0,[2,2,2,4],[(6,3),(2,5),(0,5),(0,5)]) ()
(.node (0,[2,2,2,4],[(6,3),(2,5),(0,5),(0,3)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,2,4],[(6,5),(0,1),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[2,2,2,4],[(6,5),(0,2)]) ()
(.node (0,[2,2,2,4],[(6,5),(0,1),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[2,2,2,4],[(6,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty)))
def part60 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,2,4],[(6,5),(0,5),(0,5),(0,1)]) ()
(.node (0,[2,2,2,4],[(6,5),(0,5),(0,2),(2,5)]) ()
(.node (0,[2,2,2,4],[(6,5),(0,5)]) ()
(.node (0,[2,2,2,4],[(6,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,2,4],[(6,5),(0,5),(0,3)]) ()
.empty
.empty))
(.node (0,[2,2,2,4],[(8,5),(0,2)]) ()
(.node (0,[2,2,2,4],[(6,5),(0,5),(0,5),(2,5)]) ()
.empty
.empty)
(.node (0,[2,2,2,4],[(8,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty)))
def part58 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2,4],[(6,5),(0,4),(2,5),(0,4)]) () part59 part60
def part62 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,2,4],[(8,5),(0,5),(0,5),(0,1)]) ()
(.node (0,[2,2,2,4],[(8,5),(0,5),(0,2),(2,5)]) ()
(.node (0,[2,2,2,4],[(8,5),(0,5)]) ()
(.node (0,[2,2,2,4],[(8,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,2,4],[(8,5),(0,5),(0,3)]) ()
.empty
.empty))
(.node (0,[2,2,4],[(2,2)]) ()
(.node (0,[2,2,2,4],[(8,5),(0,5),(0,5),(2,5)]) ()
.empty
.empty)
(.node (0,[2,2,4],[(6,3),(2,5),(0,2)]) ()
.empty
.empty)))
def part63 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,4],[(6,3),(2,5),(0,5),(0,5)]) ()
(.node (0,[2,2,4],[(6,3),(2,5),(0,5),(0,2)]) ()
(.node (0,[2,2,4],[(6,3),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[2,2,4],[(6,3),(2,5),(0,5),(0,3)]) ()
.empty
.empty))
(.node (0,[2,2,4],[(6,5),(0,1),(2,5),(0,2)]) ()
(.node (0,[2,2,4],[(6,4)]) ()
.empty
.empty)
(.node (0,[2,2,4],[(6,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty)))
def part61 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,4],[(6,3),(2,5),(0,4),(2,5)]) () part62 part63
def part57 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2,4],[(8,5),(0,4),(2,5),(0,4)]) () part58 part61
def part49 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2,4],[(6,3),(2,5),(0,5),(0,2)]) () part50 part57
def part33 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,2,2],[(6,5),(0,1),(2,5),(0,2)]) () part34 part49
def part1 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[0,4],[(2,5),(0,5),(0,2),(0,5)]) () part2 part33
def part69 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,4],[(6,5),(0,5)]) ()
(.node (0,[2,2,4],[(6,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[2,2,4],[(6,5),(0,4),(2,5),(0,2)]) ()
(.node (0,[2,2,4],[(6,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,4],[(6,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty))
(.node (0,[2,2,4],[(6,5),(0,5),(0,3)]) ()
(.node (0,[2,2,4],[(6,5),(0,5),(0,2),(2,5)]) ()
.empty
.empty)
(.node (0,[2,2,4],[(6,5),(0,5),(0,5),(0,1)]) ()
.empty
.empty)))
def part70 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,4],[(8,5),(0,5)]) ()
(.node (0,[2,2,4],[(8,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[2,2,4],[(8,5),(0,4),(2,5),(0,2)]) ()
(.node (0,[2,2,4],[(8,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,4],[(8,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty))
(.node (0,[2,2,4],[(8,5),(0,5),(0,3)]) ()
(.node (0,[2,2,4],[(8,5),(0,5),(0,2),(2,5)]) ()
.empty
.empty)
(.node (0,[2,2,4],[(8,5),(0,5),(0,5),(0,1)]) ()
.empty
.empty)))
def part68 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,4],[(6,5),(0,5),(0,5),(2,5)]) () part69 part70
def part72 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,4,2],[(6,3),(2,5),(0,5),(0,2)]) ()
(.node (0,[2,2,4,2],[(6,3),(2,5),(0,4),(2,5)]) ()
(.node (0,[2,2,4,2],[(6,3),(2,5),(0,2)]) ()
(.node (0,[2,2,4,2],[(3,2)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,4,2],[(6,3),(2,5),(0,5)]) ()
.empty
.empty))
(.node (0,[2,2,4,2],[(6,3),(2,5),(0,5),(0,5)]) ()
(.node (0,[2,2,4,2],[(6,3),(2,5),(0,5),(0,3)]) ()
.empty
.empty)
(.node (0,[2,2,4,2],[(6,4)]) ()
.empty
.empty)))
def part73 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,4,2],[(6,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[2,2,4,2],[(6,5),(0,2)]) ()
(.node (0,[2,2,4,2],[(6,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[2,2,4,2],[(6,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,4,2],[(6,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[2,2,4,2],[(6,5),(0,5)]) ()
(.node (0,[2,2,4,2],[(6,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[2,2,4,2],[(6,5),(0,5),(0,2),(2,5)]) ()
.empty
.empty)))
def part71 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,4,2],[(6,5),(0,1),(2,5),(0,2)]) () part72 part73
def part67 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,4],[(8,5),(0,5),(0,5),(2,5)]) () part68 part71
def part76 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,2,4,2],[(8,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[2,2,4,2],[(8,5),(0,2)]) ()
(.node (0,[2,2,4,2],[(6,5),(0,5),(0,5),(2,5)]) ()
(.node (0,[2,2,4,2],[(6,5),(0,5),(0,5),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[2,2,4,2],[(8,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[2,2,4,2],[(8,5),(0,5)]) ()
(.node (0,[2,2,4,2],[(8,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[2,2,4,2],[(8,5),(0,5),(0,2),(2,5)]) ()
.empty
.empty)))
def part77 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4],[(6,3),(2,5),(0,4),(2,5)]) ()
(.node (0,[2,4],[(4,3)]) ()
(.node (0,[2,2,4,2],[(8,5),(0,5),(0,5),(2,5)]) ()
(.node (0,[2,2,4,2],[(8,5),(0,5),(0,5),(0,1)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4],[(6,3),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[2,4],[(6,3),(2,5),(0,5),(0,2)]) ()
(.node (0,[2,4],[(6,3),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[2,4],[(6,3),(2,5),(0,5),(0,3)]) ()
.empty
.empty)))
def part75 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,4,2],[(8,5),(0,5),(0,3)]) () part76 part77
def part79 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4],[(6,5),(0,4),(2,5),(0,2)]) ()
(.node (0,[2,4],[(6,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[2,4],[(6,5),(0,1),(2,5),(0,4)]) ()
(.node (0,[2,4],[(6,5),(0,1),(2,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4],[(6,5),(0,2)]) ()
.empty
.empty))
(.node (0,[2,4],[(6,5),(0,4),(2,5),(0,5)]) ()
(.node (0,[2,4],[(6,5),(0,4),(2,5),(0,4)]) ()
.empty
.empty)
(.node (0,[2,4],[(6,5),(0,5)]) ()
.empty
.empty)))
def part80 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4,2,2],[(6,3),(2,5),(0,2)]) ()
(.node (0,[2,4],[(6,5),(0,5),(0,5),(2,5)]) ()
(.node (0,[2,4],[(6,5),(0,5),(0,5),(0,1)]) ()
(.node (0,[2,4],[(6,5),(0,5),(0,3)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,2,2],[(3,2)]) ()
.empty
.empty))
(.node (0,[2,4,2,2],[(6,3),(2,5),(0,5)]) ()
(.node (0,[2,4,2,2],[(6,3),(2,5),(0,4),(2,5)]) ()
.empty
.empty)
(.node (0,[2,4,2,2],[(6,3),(2,5),(0,5),(0,2)]) ()
.empty
.empty)))
def part78 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4],[(6,5),(0,5),(0,2),(2,5)]) () part79 part80
def part74 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4],[(6,3),(2,5),(0,5),(0,5)]) () part75 part78
def part66 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,4,2],[(6,5),(0,5),(0,3)]) () part67 part74
def part84 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4,2,2],[(6,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[2,4,2,2],[(6,5),(0,1),(2,5),(0,2)]) ()
(.node (0,[2,4,2,2],[(6,4)]) ()
(.node (0,[2,4,2,2],[(6,3),(2,5),(0,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,2,2],[(6,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty))
(.node (0,[2,4,2,2],[(6,5),(0,4),(2,5),(0,2)]) ()
(.node (0,[2,4,2,2],[(6,5),(0,2)]) ()
.empty
.empty)
(.node (0,[2,4,2,2],[(6,5),(0,4),(2,5),(0,4)]) ()
.empty
.empty)))
def part85 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[2,4,2,2],[(6,5),(0,5),(0,5),(2,5)]) ()
(.node (0,[2,4,2,2],[(6,5),(0,5),(0,3)]) ()
(.node (0,[2,4,2,2],[(6,5),(0,5),(0,2),(2,5)]) ()
(.node (0,[2,4,2,2],[(6,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[2,4,2,2],[(6,5),(0,5),(0,5),(0,1)]) ()
.empty
.empty))
(.node (0,[4],[(2,5),(0,1),(2,4)]) ()
(.node (0,[4],[(2,3)]) ()
.empty
.empty)
(.node (0,[4],[(2,5),(0,5),(0,2),(2,5)]) ()
.empty
.empty)))
def part83 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4,2,2],[(6,5),(0,4),(2,5),(0,5)]) () part84 part85
def part87 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4],[(6,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[4],[(6,5),(0,1),(2,5),(0,2)]) ()
(.node (0,[4],[(2,5),(0,5),(0,3),(0,5)]) ()
(.node (0,[4],[(2,5),(0,5),(0,3),(0,3)]) ()
.empty
.empty)
.empty)
(.node (0,[4],[(6,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty))
(.node (0,[4],[(6,5),(0,4),(2,5),(0,4)]) ()
(.node (0,[4],[(6,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty)
(.node (0,[4],[(6,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)))
def part88 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4],[(8,4)]) ()
(.node (0,[4],[(6,5),(0,5),(0,5),(0,1)]) ()
(.node (0,[4],[(6,5),(0,5),(0,3)]) ()
(.node (0,[4],[(6,5),(0,5),(0,2),(2,5)]) ()
.empty
.empty)
.empty)
(.node (0,[4],[(6,5),(0,5),(0,5),(2,5)]) ()
.empty
.empty))
(.node (0,[4,2,2,2],[(2,2),(2,5),(0,4),(2,5)]) ()
(.node (0,[4,2,2,2],[(2,2),(2,5),(0,2)]) ()
.empty
.empty)
(.node (0,[4,2,2,2],[(2,2),(2,5),(0,5)]) ()
.empty
.empty)))
def part86 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4],[(6,5),(0,5)]) () part87 part88
def part82 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4],[(2,5),(0,5),(0,3),(0,2)]) () part83 part86
def part91 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,2,2],[(2,5),(0,3),(2,5),(0,2)]) ()
(.node (0,[4,2,2,2],[(2,3)]) ()
(.node (0,[4,2,2,2],[(2,2),(2,5),(0,5),(0,5)]) ()
(.node (0,[4,2,2,2],[(2,2),(2,5),(0,5),(0,3)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,2,2],[(2,5),(0,1)]) ()
.empty
.empty))
(.node (0,[4,2,2,2],[(2,5),(0,3),(2,5),(0,5)]) ()
(.node (0,[4,2,2,2],[(2,5),(0,3),(2,5),(0,4)]) ()
.empty
.empty)
(.node (0,[4,2,2,2],[(2,5),(0,4)]) ()
.empty
.empty)))
def part92 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,2,2],[(2,5),(2,5),(0,2)]) ()
(.node (0,[4,2,2,2],[(2,5),(0,5),(0,5)]) ()
(.node (0,[4,2,2,2],[(2,5),(0,5),(0,4),(2,5)]) ()
(.node (0,[4,2,2,2],[(2,5),(0,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,2,2],[(2,5),(0,5),(0,5),(0,2)]) ()
.empty
.empty))
(.node (0,[4,2,2,2],[(2,5),(2,5),(0,5)]) ()
(.node (0,[4,2,2,2],[(2,5),(2,5),(0,4),(2,5)]) ()
.empty
.empty)
(.node (0,[4,2,2,2],[(2,5),(2,5),(0,5),(0,2)]) ()
.empty
.empty)))
def part90 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,2,2],[(2,5),(0,5),(0,1),(2,5)]) () part91 part92
def part94 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,2,2],[(6,5),(0,1),(2,5),(0,5)]) ()
(.node (0,[4,2,2,2],[(6,5),(0,1),(2,5),(0,2)]) ()
(.node (0,[4,2,2,2],[(6,4)]) ()
(.node (0,[4,2,2,2],[(2,5),(2,5),(0,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,2,2],[(6,5),(0,1),(2,5),(0,4)]) ()
.empty
.empty))
(.node (0,[4,2,2,2],[(6,5),(0,4),(2,5),(0,2)]) ()
(.node (0,[4,2,2,2],[(6,5),(0,2)]) ()
.empty
.empty)
(.node (0,[4,2,2,2],[(6,5),(0,4),(2,5),(0,4)]) ()
.empty
.empty)))
def part95 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,2,2],[(6,5),(0,5),(0,5),(0,1)]) ()
(.node (0,[4,2,2,2],[(6,5),(0,5),(0,2),(2,5)]) ()
(.node (0,[4,2,2,2],[(6,5),(0,5)]) ()
.empty
.empty)
(.node (0,[4,2,2,2],[(6,5),(0,5),(0,3)]) ()
.empty
.empty))
(.node (0,[4,2,2,4],[(2,2),(2,5),(0,2)]) ()
(.node (0,[4,2,2,2],[(6,5),(0,5),(0,5),(2,5)]) ()
.empty
.empty)
(.node (0,[4,2,2,4],[(2,2),(2,5),(0,4),(2,5)]) ()
.empty
.empty)))
def part93 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,2,2],[(6,5),(0,4),(2,5),(0,5)]) () part94 part95
def part89 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,2,2],[(2,5),(2,5),(0,5),(0,3)]) () part90 part93
def part81 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,2,2],[(2,2),(2,5),(0,5),(0,2)]) () part82 part89
def part65 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,4,2,2],[(6,3),(2,5),(0,5),(0,3)]) () part66 part81
def part100 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,2,4],[(2,5),(0,1)]) ()
(.node (0,[4,2,2,4],[(2,2),(2,5),(0,5),(0,5)]) ()
(.node (0,[4,2,2,4],[(2,2),(2,5),(0,5),(0,3)]) ()
(.node (0,[4,2,2,4],[(2,2),(2,5),(0,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,2,4],[(2,3)]) ()
.empty
.empty))
(.node (0,[4,2,2,4],[(2,5),(0,3),(2,5),(0,4)]) ()
(.node (0,[4,2,2,4],[(2,5),(0,3),(2,5),(0,2)]) ()
.empty
.empty)
(.node (0,[4,2,2,4],[(2,5),(0,3),(2,5),(0,5)]) ()
.empty
.empty)))
def part101 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,2,4],[(2,5),(0,5),(0,5),(0,2)]) ()
(.node (0,[4,2,2,4],[(2,5),(0,5),(0,4),(2,5)]) ()
(.node (0,[4,2,2,4],[(2,5),(0,5),(0,2)]) ()
(.node (0,[4,2,2,4],[(2,5),(0,5),(0,1),(2,5)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,2,4],[(2,5),(0,5),(0,5)]) ()
.empty
.empty))
(.node (0,[4,2,2,4],[(2,5),(2,5),(0,4),(2,5)]) ()
(.node (0,[4,2,2,4],[(2,5),(2,5),(0,2)]) ()
.empty
.empty)
(.node (0,[4,2,2,4],[(2,5),(2,5),(0,5)]) ()
.empty
.empty)))
def part99 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,2,4],[(2,5),(0,4)]) () part100 part101
def part103 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,2,4],[(6,5),(0,1),(2,5),(0,4)]) ()
(.node (0,[4,2,2,4],[(6,4)]) ()
(.node (0,[4,2,2,4],[(2,5),(2,5),(0,5),(0,5)]) ()
(.node (0,[4,2,2,4],[(2,5),(2,5),(0,5),(0,3)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,2,4],[(6,5),(0,1),(2,5),(0,2)]) ()
.empty
.empty))
(.node (0,[4,2,2,4],[(6,5),(0,2)]) ()
(.node (0,[4,2,2,4],[(6,5),(0,1),(2,5),(0,5)]) ()
.empty
.empty)
(.node (0,[4,2,2,4],[(6,5),(0,4),(2,5),(0,2)]) ()
.empty
.empty)))
def part104 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,2,4],[(6,5),(0,5),(0,5),(0,1)]) ()
(.node (0,[4,2,2,4],[(6,5),(0,5),(0,2),(2,5)]) ()
(.node (0,[4,2,2,4],[(6,5),(0,5)]) ()
(.node (0,[4,2,2,4],[(6,5),(0,4),(2,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,2,4],[(6,5),(0,5),(0,3)]) ()
.empty
.empty))
(.node (0,[4,2,4],[(2,2),(2,5),(0,2)]) ()
(.node (0,[4,2,2,4],[(6,5),(0,5),(0,5),(2,5)]) ()
.empty
.empty)
(.node (0,[4,2,4],[(2,2),(2,5),(0,4),(2,5)]) ()
.empty
.empty)))
def part102 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,2,4],[(6,5),(0,4),(2,5),(0,4)]) () part103 part104
def part98 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,2,4],[(2,5),(2,5),(0,5),(0,2)]) () part99 part102
def part107 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,4],[(2,5),(0,3),(2,5),(0,2)]) ()
(.node (0,[4,2,4],[(2,2),(2,5),(0,5),(0,5)]) ()
(.node (0,[4,2,4],[(2,2),(2,5),(0,5),(0,3)]) ()
(.node (0,[4,2,4],[(2,2),(2,5),(0,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,4],[(2,5),(0,1)]) ()
.empty
.empty))
(.node (0,[4,2,4],[(2,5),(0,3),(2,5),(0,5)]) ()
(.node (0,[4,2,4],[(2,5),(0,3),(2,5),(0,4)]) ()
.empty
.empty)
(.node (0,[4,2,4],[(2,5),(0,4)]) ()
.empty
.empty)))
def part108 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,4],[(2,5),(2,5),(0,2)]) ()
(.node (0,[4,2,4],[(2,5),(0,5),(0,5)]) ()
(.node (0,[4,2,4],[(2,5),(0,5),(0,4),(2,5)]) ()
(.node (0,[4,2,4],[(2,5),(0,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,4],[(2,5),(0,5),(0,5),(0,2)]) ()
.empty
.empty))
(.node (0,[4,2,4],[(2,5),(2,5),(0,5)]) ()
(.node (0,[4,2,4],[(2,5),(2,5),(0,4),(2,5)]) ()
.empty
.empty)
(.node (0,[4,2,4],[(2,5),(2,5),(0,5),(0,2)]) ()
.empty
.empty)))
def part106 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,4],[(2,5),(0,5),(0,1),(2,5)]) () part107 part108
def part110 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,4,2],[(2,2),(2,5),(0,5),(0,2)]) ()
(.node (0,[4,2,4,2],[(2,2),(2,5),(0,4),(2,5)]) ()
(.node (0,[4,2,4,2],[(2,2),(2,5),(0,2)]) ()
(.node (0,[4,2,4],[(2,5),(2,5),(0,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,4,2],[(2,2),(2,5),(0,5)]) ()
.empty
.empty))
(.node (0,[4,2,4,2],[(2,2),(2,5),(0,5),(0,5)]) ()
(.node (0,[4,2,4,2],[(2,2),(2,5),(0,5),(0,3)]) ()
.empty
.empty)
(.node (0,[4,2,4,2],[(2,3)]) ()
.empty
.empty)))
def part111 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,4,2],[(2,5),(0,4)]) ()
(.node (0,[4,2,4,2],[(2,5),(0,3),(2,5),(0,4)]) ()
(.node (0,[4,2,4,2],[(2,5),(0,3),(2,5),(0,2)]) ()
.empty
.empty)
(.node (0,[4,2,4,2],[(2,5),(0,3),(2,5),(0,5)]) ()
.empty
.empty))
(.node (0,[4,2,4,2],[(2,5),(0,5),(0,2)]) ()
(.node (0,[4,2,4,2],[(2,5),(0,5),(0,1),(2,5)]) ()
.empty
.empty)
(.node (0,[4,2,4,2],[(2,5),(0,5),(0,4),(2,5)]) ()
.empty
.empty)))
def part109 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,4,2],[(2,5),(0,1)]) () part110 part111
def part105 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,4],[(2,5),(2,5),(0,5),(0,3)]) () part106 part109
def part97 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,4],[(2,2),(2,5),(0,5)]) () part98 part105
def part115 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,2,4,2],[(2,5),(2,5),(0,5),(0,2)]) ()
(.node (0,[4,2,4,2],[(2,5),(2,5),(0,4),(2,5)]) ()
(.node (0,[4,2,4,2],[(2,5),(2,5),(0,2)]) ()
(.node (0,[4,2,4,2],[(2,5),(0,5),(0,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[4,2,4,2],[(2,5),(2,5),(0,5)]) ()
.empty
.empty))
(.node (0,[4,2,4,2],[(2,5),(2,5),(0,5),(0,5)]) ()
(.node (0,[4,2,4,2],[(2,5),(2,5),(0,5),(0,3)]) ()
.empty
.empty)
(.node (0,[4,4],[(2,5),(0,3),(2,5),(0,2)]) ()
.empty
.empty)))
def part116 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,4],[(2,5),(0,5),(0,4),(2,5)]) ()
(.node (0,[4,4],[(2,5),(0,5),(0,1),(2,5)]) ()
(.node (0,[4,4],[(2,5),(0,4)]) ()
(.node (0,[4,4],[(2,5),(0,3),(2,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[4,4],[(2,5),(0,5),(0,2)]) ()
.empty
.empty))
(.node (0,[4,4],[(2,5),(0,5),(0,5),(0,2)]) ()
(.node (0,[4,4],[(2,5),(0,5),(0,5)]) ()
.empty
.empty)
(.node (0,[4,4],[(2,5),(2,5),(0,2)]) ()
.empty
.empty)))
def part114 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,4],[(2,5),(0,3),(2,5),(0,4)]) () part115 part116
def part118 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,4],[(3,2)]) ()
(.node (0,[4,4],[(2,5),(2,5),(0,5),(0,3)]) ()
(.node (0,[4,4],[(2,5),(2,5),(0,5),(0,2)]) ()
(.node (0,[4,4],[(2,5),(2,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[4,4],[(2,5),(2,5),(0,5),(0,5)]) ()
.empty
.empty))
(.node (0,[4,4,2,2],[(2,5),(0,1)]) ()
(.node (0,[4,4,2,2],[(2,3)]) ()
.empty
.empty)
(.node (0,[4,4,2,2],[(2,5),(0,3),(2,5),(0,2)]) ()
.empty
.empty)))
def part119 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[4,4,2,2],[(2,5),(0,5),(0,4),(2,5)]) ()
(.node (0,[4,4,2,2],[(2,5),(0,5),(0,1),(2,5)]) ()
(.node (0,[4,4,2,2],[(2,5),(0,4)]) ()
(.node (0,[4,4,2,2],[(2,5),(0,3),(2,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[4,4,2,2],[(2,5),(0,5),(0,2)]) ()
.empty
.empty))
(.node (0,[4,4,2,2],[(2,5),(0,5),(0,5),(0,2)]) ()
(.node (0,[4,4,2,2],[(2,5),(0,5),(0,5)]) ()
.empty
.empty)
(.node (0,[4,4,2,2],[(2,5),(2,5),(0,2)]) ()
.empty
.empty)))
def part117 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,4,2,2],[(2,5),(0,3),(2,5),(0,4)]) () part118 part119
def part113 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,4],[(2,5),(2,5),(0,4),(2,5)]) () part114 part117
def part122 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[6],[(2,2),(2,4)]) ()
(.node (0,[4,4,2,2],[(2,5),(2,5),(0,5),(0,3)]) ()
(.node (0,[4,4,2,2],[(2,5),(2,5),(0,5),(0,2)]) ()
(.node (0,[4,4,2,2],[(2,5),(2,5),(0,5)]) ()
.empty
.empty)
.empty)
(.node (0,[4,4,2,2],[(2,5),(2,5),(0,5),(0,5)]) ()
.empty
.empty))
(.node (0,[6],[(2,5),(0,3),(2,5),(0,4)]) ()
(.node (0,[6],[(2,5),(0,3),(2,5),(0,2)]) ()
.empty
.empty)
(.node (0,[6],[(2,5),(0,3),(2,5),(0,5)]) ()
.empty
.empty)))
def part123 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[6,2,2,2],[(2,5),(0,1)]) ()
(.node (0,[6],[(2,5),(0,5),(0,5)]) ()
(.node (0,[6],[(2,5),(0,5),(0,4),(2,5)]) ()
(.node (0,[6],[(2,5),(0,5),(0,2)]) ()
.empty
.empty)
.empty)
(.node (0,[6],[(2,5),(0,5),(0,5),(0,2)]) ()
.empty
.empty))
(.node (0,[6,2,2,2],[(2,5),(0,3),(2,5),(0,4)]) ()
(.node (0,[6,2,2,2],[(2,5),(0,3),(2,5),(0,2)]) ()
.empty
.empty)
(.node (0,[6,2,2,2],[(2,5),(0,3),(2,5),(0,5)]) ()
.empty
.empty)))
def part121 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[6],[(2,5),(0,5),(0,1),(2,5)]) () part122 part123
def part125 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[6,2,2,2],[(2,5),(0,5),(0,5),(0,2)]) ()
(.node (0,[6,2,2,2],[(2,5),(0,5),(0,4),(2,5)]) ()
(.node (0,[6,2,2,2],[(2,5),(0,5),(0,2)]) ()
(.node (0,[6,2,2,2],[(2,5),(0,5),(0,1),(2,5)]) ()
.empty
.empty)
.empty)
(.node (0,[6,2,2,2],[(2,5),(0,5),(0,5)]) ()
.empty
.empty))
(.node (0,[6,2,2,4],[(2,5),(0,3),(2,5),(0,2)]) ()
(.node (0,[6,2,2,4],[(2,5),(0,1)]) ()
.empty
.empty)
(.node (0,[6,2,2,4],[(2,5),(0,3),(2,5),(0,4)]) ()
.empty
.empty)))
def part126 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := (.node (0,[6,2,2,4],[(2,5),(0,5),(0,4),(2,5)]) ()
(.node (0,[6,2,2,4],[(2,5),(0,5),(0,1),(2,5)]) ()
(.node (0,[6,2,2,4],[(2,5),(0,4)]) ()
.empty
.empty)
(.node (0,[6,2,2,4],[(2,5),(0,5),(0,2)]) ()
.empty
.empty))
(.node (0,[6,2,2,4],[(2,5),(0,5),(0,5),(0,2)]) ()
(.node (0,[6,2,2,4],[(2,5),(0,5),(0,5)]) ()
.empty
.empty)
(.node (0,[6,4],[(2,3)]) ()
.empty
.empty)))
def part124 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[6,2,2,4],[(2,5),(0,3),(2,5),(0,5)]) () part125 part126
def part120 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[6,2,2,2],[(2,5),(0,4)]) () part121 part124
def part112 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,4,2,2],[(2,5),(2,5),(0,4),(2,5)]) () part113 part120
def part96 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,4,2],[(2,5),(0,5),(0,5)]) () part97 part112
def part64 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[4,2,2,4],[(2,2),(2,5),(0,5)]) () part65 part96
def part0 : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node (0,[2,2,4],[(6,5),(0,1),(2,5),(0,5)]) () part1 part64

def cert : Certificate := {
  depth := 4
  ctxL := 1
  ctxR := 3
  states := part0
  leftEdges := (.node [2,2,2,4] [[2,2,4],[2,2,4,2]]
(.node [0,4,2,4] [[4,2,4,2]]
(.node [0,2,4] [[2,4]]
(.node [0,2,2,2] [[2,2,2,4],[2,2,2,2]]
(.node [] [[]]
.empty
.empty)
(.node [0,2,2,4] [[2,2,4],[2,2,4,2]]
.empty
.empty))
(.node [0,4] [[4]]
(.node [0,2,4,2] [[2,4,2,2]]
.empty
.empty)
(.node [0,4,2,2] [[4,2,2,2],[4,2,2,4]]
.empty
.empty)))
(.node [2,0,2,2] [[0,2,2,4],[0,2,2,2]]
(.node [0,6,4] [[6,4]]
(.node [0,4,4,2] [[4,4,2,2]]
.empty
.empty)
(.node [2] [[]]
.empty
.empty))
(.node [2,0,4,2] [[0,4,2,2]]
(.node [2,0,2,4] [[0,2,4,2]]
.empty
.empty)
(.node [2,2,2,2] [[2,2,2,4],[2,2,2,2]]
.empty
.empty))))
(.node [4,2,4] [[2,4]]
(.node [2,4,2,2] [[4,2,2,2],[4,2,2,4]]
(.node [2,2,4,2] [[2,4,2,2]]
(.node [2,2,4] [[2,4]]
.empty
.empty)
(.node [2,4] [[4]]
.empty
.empty))
(.node [4,2,2,2] [[2,2,2,4],[2,2,2,2]]
(.node [4] [[]]
.empty
.empty)
(.node [4,2,2,4] [[2,2,4],[2,2,4,2]]
.empty
.empty)))
(.node [6] [[]]
(.node [4,4] [[4]]
(.node [4,2,4,2] [[2,4,2,2]]
.empty
.empty)
(.node [4,4,2,2] [[4,2,2,2],[4,2,2,4]]
.empty
.empty))
(.node [6,2,2,4] [[2,2,4],[2,2,4,2]]
(.node [6,2,2,2] [[2,2,2,4],[2,2,2,2]]
.empty
.empty)
(.node [6,4] [[4]]
.empty
.empty)))))
  rightEdges := (.node [(0,5),(0,5),(0,2),(0,1)] [[(0,5),(0,2),(0,1),(0,2)],[(0,5),(0,2),(0,1)]]
(.node [(0,3),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
(.node [(0,2),(0,2),(0,1)] [[(0,2),(0,1)]]
(.node [(0,1),(0,5),(0,1)] [[(0,5),(0,1)]]
(.node [(0,1),(0,1),(0,5),(0,1)] [[(0,1),(0,5),(0,1),(0,2)],[(0,1),(0,5),(0,1),(0,5)],[(0,1),(0,5),(0,1)],[(0,1),(0,5),(0,1),(0,3)]]
(.node [(0,1),(0,1),(0,1),(0,3)] [[(0,1),(0,1),(0,3)]]
(.node [(0,1),(0,1)] [[(0,1)]]
(.node [(0,1)] [[]]
(.node [] [[]]
.empty
.empty)
.empty)
(.node [(0,1),(0,1),(0,1),(0,2)] [[(0,1),(0,1),(0,2),(2,5)],[(0,1),(0,1),(0,2),(0,1)]]
(.node [(0,1),(0,1),(0,1)] [[(0,1),(0,1)]]
.empty
.empty)
.empty))
(.node [(0,1),(0,1),(0,2),(2,5)] [[(0,1),(0,2),(2,5),(0,2)],[(0,1),(0,2),(2,5),(0,5)],[(0,1),(0,2),(2,5),(0,4)]]
(.node [(0,1),(0,1),(0,2),(0,1)] [[(0,1),(0,2),(0,1),(0,2)],[(0,1),(0,2),(0,1)]]
(.node [(0,1),(0,1),(0,1),(0,5)] [[(0,1),(0,1),(0,5),(2,5)],[(0,1),(0,1),(0,5),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,1),(0,1),(0,3)] [[(0,1),(0,3)]]
.empty
.empty)))
(.node [(0,1),(0,2),(0,1),(0,2)] [[(0,2),(0,1),(0,2),(2,5)],[(0,2),(0,1),(0,2),(0,1)]]
(.node [(0,1),(0,1),(2,5),(0,4)] [[(0,1),(2,5),(0,4),(2,5)]]
(.node [(0,1),(0,1),(2,5),(0,2)] [[(0,1),(2,5),(0,2)]]
(.node [(0,1),(0,1),(0,5),(2,5)] [[(0,1),(0,5),(2,5),(0,2)],[(0,1),(0,5),(2,5),(0,5)],[(0,1),(0,5),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(0,1),(0,2),(0,1)] [[(0,2),(0,1)]]
(.node [(0,1),(0,1),(2,5),(0,5)] [[(0,1),(2,5),(0,5)],[(0,1),(2,5),(0,5),(0,2)],[(0,1),(2,5),(0,5),(0,5)],[(0,1),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty))
(.node [(0,1),(0,2),(2,5),(0,5)] [[(0,2),(2,5),(0,5)],[(0,2),(2,5),(0,5),(0,2)],[(0,2),(2,5),(0,5),(0,5)],[(0,2),(2,5),(0,5),(0,3)]]
(.node [(0,1),(0,2),(2,5),(0,4)] [[(0,2),(2,5),(0,4),(2,5)]]
(.node [(0,1),(0,2),(2,5),(0,2)] [[(0,2),(2,5),(0,2)]]
.empty
.empty)
.empty)
(.node [(0,1),(0,3)] [[(0,3)]]
.empty
.empty))))
(.node [(0,1),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
(.node [(0,1),(0,5),(2,5),(0,5)] [[(0,5),(2,5),(0,5)],[(0,5),(2,5),(0,5),(0,2)],[(0,5),(2,5),(0,5),(0,5)],[(0,5),(2,5),(0,5),(0,3)]]
(.node [(0,1),(0,5),(0,1),(0,5)] [[(0,5),(0,1),(0,5),(2,5)],[(0,5),(0,1),(0,5),(0,1)]]
(.node [(0,1),(0,5),(0,1),(0,3)] [[(0,5),(0,1),(0,3)]]
(.node [(0,1),(0,5),(0,1),(0,2)] [[(0,5),(0,1),(0,2),(2,5)],[(0,5),(0,1),(0,2),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,1),(0,5),(2,5),(0,4)] [[(0,5),(2,5),(0,4),(2,5)]]
(.node [(0,1),(0,5),(2,5),(0,2)] [[(0,5),(2,5),(0,2)]]
.empty
.empty)
.empty))
(.node [(0,1),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
(.node [(0,1),(2,5),(0,2)] [[(2,5),(0,2)]]
(.node [(0,1),(2,4)] [[(2,4)]]
.empty
.empty)
.empty)
(.node [(0,1),(2,5),(0,5)] [[(2,5),(0,5)]]
.empty
.empty)))
(.node [(0,2),(0,1),(0,2),(0,1)] [[(0,1),(0,2),(0,1),(0,2)],[(0,1),(0,2),(0,1)]]
(.node [(0,2)] [[]]
(.node [(0,1),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
(.node [(0,1),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,2),(0,1)] [[(0,1)]]
.empty
.empty))
(.node [(0,2),(0,1),(0,5),(0,1)] [[(0,1),(0,5),(0,1),(0,2)],[(0,1),(0,5),(0,1),(0,5)],[(0,1),(0,5),(0,1)],[(0,1),(0,5),(0,1),(0,3)]]
(.node [(0,2),(0,1),(0,3)] [[(0,1),(0,3)]]
(.node [(0,2),(0,1),(0,2),(2,5)] [[(0,1),(0,2),(2,5),(0,2)],[(0,1),(0,2),(2,5),(0,5)],[(0,1),(0,2),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(0,2),(0,1),(0,5),(2,5)] [[(0,1),(0,5),(2,5),(0,2)],[(0,1),(0,5),(2,5),(0,5)],[(0,1),(0,5),(2,5),(0,4)]]
.empty
.empty)))))
(.node [(0,3),(0,1),(0,1),(0,2)] [[(0,1),(0,1),(0,2),(2,5)],[(0,1),(0,1),(0,2),(0,1)]]
(.node [(0,2),(0,5),(2,5),(0,4)] [[(0,5),(2,5),(0,4),(2,5)]]
(.node [(0,2),(0,5),(0,1)] [[(0,5),(0,1)]]
(.node [(0,2),(0,2),(2,5),(0,4)] [[(0,2),(2,5),(0,4),(2,5)]]
(.node [(0,2),(0,2),(2,5),(0,2)] [[(0,2),(2,5),(0,2)]]
(.node [(0,2),(0,2),(0,1),(0,2)] [[(0,2),(0,1),(0,2),(2,5)],[(0,2),(0,1),(0,2),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,2),(0,3)] [[(0,3)]]
(.node [(0,2),(0,2),(2,5),(0,5)] [[(0,2),(2,5),(0,5)],[(0,2),(2,5),(0,5),(0,2)],[(0,2),(2,5),(0,5),(0,5)],[(0,2),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty))
(.node [(0,2),(0,5),(0,1),(0,5)] [[(0,5),(0,1),(0,5),(2,5)],[(0,5),(0,1),(0,5),(0,1)]]
(.node [(0,2),(0,5),(0,1),(0,3)] [[(0,5),(0,1),(0,3)]]
(.node [(0,2),(0,5),(0,1),(0,2)] [[(0,5),(0,1),(0,2),(2,5)],[(0,5),(0,1),(0,2),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,2),(0,5),(2,5),(0,2)] [[(0,5),(2,5),(0,2)]]
.empty
.empty)))
(.node [(0,2),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
(.node [(0,2),(2,5),(0,2)] [[(2,5),(0,2)]]
(.node [(0,2),(2,4)] [[(2,4)]]
(.node [(0,2),(0,5),(2,5),(0,5)] [[(0,5),(2,5),(0,5)],[(0,5),(2,5),(0,5),(0,2)],[(0,5),(2,5),(0,5),(0,5)],[(0,5),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,2),(2,5),(0,5)] [[(2,5),(0,5)]]
(.node [(0,2),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
.empty
.empty)
.empty))
(.node [(0,3)] [[]]
(.node [(0,2),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
(.node [(0,2),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,3),(0,1),(0,1)] [[(0,1),(0,1)]]
.empty
.empty))))
(.node [(0,3),(0,5),(0,1),(0,2)] [[(0,5),(0,1),(0,2),(2,5)],[(0,5),(0,1),(0,2),(0,1)]]
(.node [(0,3),(0,2),(2,5),(0,2)] [[(0,2),(2,5),(0,2)]]
(.node [(0,3),(0,1),(2,5),(0,2)] [[(0,1),(2,5),(0,2)]]
(.node [(0,3),(0,1),(0,1),(0,5)] [[(0,1),(0,1),(0,5),(2,5)],[(0,1),(0,1),(0,5),(0,1)]]
(.node [(0,3),(0,1),(0,1),(0,3)] [[(0,1),(0,1),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,3),(0,1),(2,5),(0,5)] [[(0,1),(2,5),(0,5)],[(0,1),(2,5),(0,5),(0,2)],[(0,1),(2,5),(0,5),(0,5)],[(0,1),(2,5),(0,5),(0,3)]]
(.node [(0,3),(0,1),(2,5),(0,4)] [[(0,1),(2,5),(0,4),(2,5)]]
.empty
.empty)
.empty))
(.node [(0,3),(0,3)] [[(0,3)]]
(.node [(0,3),(0,2),(2,5),(0,5)] [[(0,2),(2,5),(0,5)],[(0,2),(2,5),(0,5),(0,2)],[(0,2),(2,5),(0,5),(0,5)],[(0,2),(2,5),(0,5),(0,3)]]
(.node [(0,3),(0,2),(2,5),(0,4)] [[(0,2),(2,5),(0,4),(2,5)]]
.empty
.empty)
.empty)
(.node [(0,3),(0,5),(0,1)] [[(0,5),(0,1)]]
.empty
.empty)))
(.node [(0,3),(0,5),(2,5),(0,5)] [[(0,5),(2,5),(0,5)],[(0,5),(2,5),(0,5),(0,2)],[(0,5),(2,5),(0,5),(0,5)],[(0,5),(2,5),(0,5),(0,3)]]
(.node [(0,3),(0,5),(2,5),(0,2)] [[(0,5),(2,5),(0,2)]]
(.node [(0,3),(0,5),(0,1),(0,5)] [[(0,5),(0,1),(0,5),(2,5)],[(0,5),(0,1),(0,5),(0,1)]]
(.node [(0,3),(0,5),(0,1),(0,3)] [[(0,5),(0,1),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,3),(0,5),(2,5),(0,4)] [[(0,5),(2,5),(0,4),(2,5)]]
.empty
.empty))
(.node [(0,3),(2,5),(0,5)] [[(2,5),(0,5)]]
(.node [(0,3),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
(.node [(0,3),(2,5),(0,2)] [[(2,5),(0,2)]]
.empty
.empty)
.empty)
(.node [(0,3),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
.empty
.empty))))))
(.node [(0,5),(0,1),(0,2),(2,5)] [[(0,1),(0,2),(2,5),(0,2)],[(0,1),(0,2),(2,5),(0,5)],[(0,1),(0,2),(2,5),(0,4)]]
(.node [(0,4),(0,5),(0,1),(0,3)] [[(0,5),(0,1),(0,3)]]
(.node [(0,4),(0,1),(0,5),(0,1)] [[(0,1),(0,5),(0,1),(0,2)],[(0,1),(0,5),(0,1),(0,5)],[(0,1),(0,5),(0,1)],[(0,1),(0,5),(0,1),(0,3)]]
(.node [(0,4),(0,1),(0,1),(0,3)] [[(0,1),(0,1),(0,3)]]
(.node [(0,4),(0,1)] [[(0,1)]]
(.node [(0,4)] [[]]
(.node [(0,3),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,4),(0,1),(0,1),(0,2)] [[(0,1),(0,1),(0,2),(2,5)],[(0,1),(0,1),(0,2),(0,1)]]
(.node [(0,4),(0,1),(0,1)] [[(0,1),(0,1)]]
.empty
.empty)
.empty))
(.node [(0,4),(0,1),(0,2),(2,5)] [[(0,1),(0,2),(2,5),(0,2)],[(0,1),(0,2),(2,5),(0,5)],[(0,1),(0,2),(2,5),(0,4)]]
(.node [(0,4),(0,1),(0,2),(0,1)] [[(0,1),(0,2),(0,1),(0,2)],[(0,1),(0,2),(0,1)]]
(.node [(0,4),(0,1),(0,1),(0,5)] [[(0,1),(0,1),(0,5),(2,5)],[(0,1),(0,1),(0,5),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,4),(0,1),(0,3)] [[(0,1),(0,3)]]
.empty
.empty)))
(.node [(0,4),(0,2),(2,5),(0,4)] [[(0,2),(2,5),(0,4),(2,5)]]
(.node [(0,4),(0,1),(2,5),(0,4)] [[(0,1),(2,5),(0,4),(2,5)]]
(.node [(0,4),(0,1),(2,5),(0,2)] [[(0,1),(2,5),(0,2)]]
(.node [(0,4),(0,1),(0,5),(2,5)] [[(0,1),(0,5),(2,5),(0,2)],[(0,1),(0,5),(2,5),(0,5)],[(0,1),(0,5),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(0,4),(0,2),(2,5),(0,2)] [[(0,2),(2,5),(0,2)]]
(.node [(0,4),(0,1),(2,5),(0,5)] [[(0,1),(2,5),(0,5)],[(0,1),(2,5),(0,5),(0,2)],[(0,1),(2,5),(0,5),(0,5)],[(0,1),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty))
(.node [(0,4),(0,5),(0,1)] [[(0,5),(0,1)]]
(.node [(0,4),(0,3)] [[(0,3)]]
(.node [(0,4),(0,2),(2,5),(0,5)] [[(0,2),(2,5),(0,5)],[(0,2),(2,5),(0,5),(0,2)],[(0,2),(2,5),(0,5),(0,5)],[(0,2),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,4),(0,5),(0,1),(0,2)] [[(0,5),(0,1),(0,2),(2,5)],[(0,5),(0,1),(0,2),(0,1)]]
.empty
.empty))))
(.node [(0,4),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
(.node [(0,4),(2,5),(0,2)] [[(2,5),(0,2)]]
(.node [(0,4),(0,5),(2,5),(0,4)] [[(0,5),(2,5),(0,4),(2,5)]]
(.node [(0,4),(0,5),(2,5),(0,2)] [[(0,5),(2,5),(0,2)]]
(.node [(0,4),(0,5),(0,1),(0,5)] [[(0,5),(0,1),(0,5),(2,5)],[(0,5),(0,1),(0,5),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,4),(2,4)] [[(2,4)]]
(.node [(0,4),(0,5),(2,5),(0,5)] [[(0,5),(2,5),(0,5)],[(0,5),(2,5),(0,5),(0,2)],[(0,5),(2,5),(0,5),(0,5)],[(0,5),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty))
(.node [(0,4),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
(.node [(0,4),(2,5),(0,5)] [[(2,5),(0,5)]]
(.node [(0,4),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(0,4),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
.empty
.empty)))
(.node [(0,5),(0,1),(0,1),(0,2)] [[(0,1),(0,1),(0,2),(2,5)],[(0,1),(0,1),(0,2),(0,1)]]
(.node [(0,5),(0,1),(0,1)] [[(0,1),(0,1)]]
(.node [(0,5),(0,1)] [[(0,1)]]
(.node [(0,5)] [[]]
.empty
.empty)
.empty)
(.node [(0,5),(0,1),(0,1),(0,1)] [[(0,1),(0,1),(0,1),(0,2)],[(0,1),(0,1),(0,1),(0,5)],[(0,1),(0,1),(0,1)],[(0,1),(0,1),(0,1),(0,3)]]
.empty
.empty))
(.node [(0,5),(0,1),(0,1),(2,5)] [[(0,1),(0,1),(2,5),(0,2)],[(0,1),(0,1),(2,5),(0,5)],[(0,1),(0,1),(2,5),(0,4)]]
(.node [(0,5),(0,1),(0,1),(0,5)] [[(0,1),(0,1),(0,5),(2,5)],[(0,1),(0,1),(0,5),(0,1)]]
(.node [(0,5),(0,1),(0,1),(0,3)] [[(0,1),(0,1),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,5),(0,1),(0,2),(0,1)] [[(0,1),(0,2),(0,1),(0,2)],[(0,1),(0,2),(0,1)]]
.empty
.empty)))))
(.node [(0,5),(0,3),(0,5),(0,1)] [[(0,3),(0,5),(0,1),(0,2)],[(0,3),(0,5),(0,1),(0,5)],[(0,3),(0,5),(0,1)],[(0,3),(0,5),(0,1),(0,3)]]
(.node [(0,5),(0,2),(0,1),(0,5)] [[(0,2),(0,1),(0,5),(2,5)],[(0,2),(0,1),(0,5),(0,1)]]
(.node [(0,5),(0,1),(2,5),(0,5)] [[(0,1),(2,5),(0,5)],[(0,1),(2,5),(0,5),(0,2)],[(0,1),(2,5),(0,5),(0,5)],[(0,1),(2,5),(0,5),(0,3)]]
(.node [(0,5),(0,1),(0,5),(2,5)] [[(0,1),(0,5),(2,5),(0,2)],[(0,1),(0,5),(2,5),(0,5)],[(0,1),(0,5),(2,5),(0,4)]]
(.node [(0,5),(0,1),(0,5),(0,1)] [[(0,1),(0,5),(0,1),(0,2)],[(0,1),(0,5),(0,1),(0,5)],[(0,1),(0,5),(0,1)],[(0,1),(0,5),(0,1),(0,3)]]
(.node [(0,5),(0,1),(0,3)] [[(0,1),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,5),(0,1),(2,5),(0,4)] [[(0,1),(2,5),(0,4),(2,5)]]
(.node [(0,5),(0,1),(2,5),(0,2)] [[(0,1),(2,5),(0,2)]]
.empty
.empty)
.empty))
(.node [(0,5),(0,2),(0,1),(0,2)] [[(0,2),(0,1),(0,2),(2,5)],[(0,2),(0,1),(0,2),(0,1)]]
(.node [(0,5),(0,2),(0,1)] [[(0,2),(0,1)]]
(.node [(0,5),(0,2)] [[(0,2)]]
.empty
.empty)
.empty)
(.node [(0,5),(0,2),(0,1),(0,3)] [[(0,2),(0,1),(0,3)]]
.empty
.empty)))
(.node [(0,5),(0,2),(2,5),(0,4)] [[(0,2),(2,5),(0,4),(2,5)]]
(.node [(0,5),(0,2),(0,5),(0,1)] [[(0,2),(0,5),(0,1),(0,2)],[(0,2),(0,5),(0,1),(0,5)],[(0,2),(0,5),(0,1)],[(0,2),(0,5),(0,1),(0,3)]]
(.node [(0,5),(0,2),(0,3)] [[(0,2),(0,3)]]
(.node [(0,5),(0,2),(0,2),(2,5)] [[(0,2),(0,2),(2,5),(0,2)],[(0,2),(0,2),(2,5),(0,5)],[(0,2),(0,2),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(0,5),(0,2),(2,5),(0,2)] [[(0,2),(2,5),(0,2)]]
(.node [(0,5),(0,2),(0,5),(2,5)] [[(0,2),(0,5),(2,5),(0,2)],[(0,2),(0,5),(2,5),(0,5)],[(0,2),(0,5),(2,5),(0,4)]]
.empty
.empty)
.empty))
(.node [(0,5),(0,3),(0,2),(2,5)] [[(0,3),(0,2),(2,5),(0,2)],[(0,3),(0,2),(2,5),(0,5)],[(0,3),(0,2),(2,5),(0,4)]]
(.node [(0,5),(0,3)] [[(0,3)]]
(.node [(0,5),(0,2),(2,5),(0,5)] [[(0,2),(2,5),(0,5)],[(0,2),(2,5),(0,5),(0,2)],[(0,2),(2,5),(0,5),(0,5)],[(0,2),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty)
(.node [(0,5),(0,3),(0,3)] [[(0,3),(0,3)]]
.empty
.empty))))
(.node [(0,5),(0,4),(2,5),(0,2)] [[(0,4),(2,5),(0,2)]]
(.node [(0,5),(0,4),(0,1),(2,5)] [[(0,4),(0,1),(2,5),(0,2)],[(0,4),(0,1),(2,5),(0,5)],[(0,4),(0,1),(2,5),(0,4)]]
(.node [(0,5),(0,3),(2,5),(0,4)] [[(0,3),(2,5),(0,4),(2,5)]]
(.node [(0,5),(0,3),(2,5),(0,2)] [[(0,3),(2,5),(0,2)]]
(.node [(0,5),(0,3),(0,5),(2,5)] [[(0,3),(0,5),(2,5),(0,2)],[(0,3),(0,5),(2,5),(0,5)],[(0,3),(0,5),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(0,5),(0,4),(0,1),(0,1)] [[(0,4),(0,1),(0,1),(0,2)],[(0,4),(0,1),(0,1),(0,5)],[(0,4),(0,1),(0,1)],[(0,4),(0,1),(0,1),(0,3)]]
(.node [(0,5),(0,3),(2,5),(0,5)] [[(0,3),(2,5),(0,5)],[(0,3),(2,5),(0,5),(0,2)],[(0,3),(2,5),(0,5),(0,5)],[(0,3),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty))
(.node [(0,5),(0,4),(0,5),(0,1)] [[(0,4),(0,5),(0,1),(0,2)],[(0,4),(0,5),(0,1),(0,5)],[(0,4),(0,5),(0,1)],[(0,4),(0,5),(0,1),(0,3)]]
(.node [(0,5),(0,4),(0,3)] [[(0,4),(0,3)]]
(.node [(0,5),(0,4),(0,2),(2,5)] [[(0,4),(0,2),(2,5),(0,2)],[(0,4),(0,2),(2,5),(0,5)],[(0,4),(0,2),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(0,5),(0,4),(0,5),(2,5)] [[(0,4),(0,5),(2,5),(0,2)],[(0,4),(0,5),(2,5),(0,5)],[(0,4),(0,5),(2,5),(0,4)]]
.empty
.empty)))
(.node [(0,5),(0,5),(0,1),(0,1)] [[(0,5),(0,1),(0,1),(0,2)],[(0,5),(0,1),(0,1),(0,5)],[(0,5),(0,1),(0,1)],[(0,5),(0,1),(0,1),(0,3)]]
(.node [(0,5),(0,5)] [[(0,5)]]
(.node [(0,5),(0,4),(2,5),(0,5)] [[(0,4),(2,5),(0,5)],[(0,4),(2,5),(0,5),(0,2)],[(0,4),(2,5),(0,5),(0,5)],[(0,4),(2,5),(0,5),(0,3)]]
(.node [(0,5),(0,4),(2,5),(0,4)] [[(0,4),(2,5),(0,4),(2,5)]]
.empty
.empty)
.empty)
(.node [(0,5),(0,5),(0,1)] [[(0,5),(0,1)]]
.empty
.empty))
(.node [(0,5),(0,5),(0,1),(0,5)] [[(0,5),(0,1),(0,5),(2,5)],[(0,5),(0,1),(0,5),(0,1)]]
(.node [(0,5),(0,5),(0,1),(0,3)] [[(0,5),(0,1),(0,3)]]
(.node [(0,5),(0,5),(0,1),(0,2)] [[(0,5),(0,1),(0,2),(2,5)],[(0,5),(0,1),(0,2),(0,1)]]
.empty
.empty)
.empty)
(.node [(0,5),(0,5),(0,1),(2,5)] [[(0,5),(0,1),(2,5),(0,2)],[(0,5),(0,1),(2,5),(0,5)],[(0,5),(0,1),(2,5),(0,4)]]
.empty
.empty)))))))
(.node [(3,4),(0,5),(2,5),(0,5)] [[(0,5),(2,5),(0,5)],[(0,5),(2,5),(0,5),(0,2)],[(0,5),(2,5),(0,5),(0,5)],[(0,5),(2,5),(0,5),(0,3)]]
(.node [(2,5),(0,5),(0,3),(0,2)] [[(0,5),(0,3),(0,2),(2,5)]]
(.node [(2,3),(2,4)] [[(2,4)]]
(.node [(0,5),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
(.node [(0,5),(2,5),(0,2)] [[(2,5),(0,2)]]
(.node [(0,5),(0,5),(2,5),(0,4)] [[(0,5),(2,5),(0,4),(2,5)]]
(.node [(0,5),(0,5),(2,5),(0,2)] [[(0,5),(2,5),(0,2)]]
(.node [(0,5),(0,5),(0,2),(2,5)] [[(0,5),(0,2),(2,5),(0,2)],[(0,5),(0,2),(2,5),(0,5)],[(0,5),(0,2),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(0,5),(2,4)] [[(2,4)]]
(.node [(0,5),(0,5),(2,5),(0,5)] [[(0,5),(2,5),(0,5)],[(0,5),(2,5),(0,5),(0,2)],[(0,5),(2,5),(0,5),(0,5)],[(0,5),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty))
(.node [(0,5),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
(.node [(0,5),(2,5),(0,5)] [[(2,5),(0,5)]]
(.node [(0,5),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(0,5),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
.empty
.empty)))
(.node [(2,2),(2,5),(0,5)] [[(2,5),(0,5)]]
(.node [(2,2),(2,4)] [[(2,4)]]
(.node [(2,2),(2,3),(2,4)] [[(2,3),(2,4)]]
(.node [(2,2)] [[]]
.empty
.empty)
.empty)
(.node [(2,2),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
(.node [(2,2),(2,5),(0,2)] [[(2,5),(0,2)]]
.empty
.empty)
.empty))
(.node [(2,2),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
(.node [(2,2),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
(.node [(2,2),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
.empty
.empty)
.empty)
(.node [(2,3)] [[]]
.empty
.empty))))
(.node [(2,5),(0,4),(2,5),(0,4)] [[(0,4),(2,5),(0,4),(2,5)]]
(.node [(2,5),(0,3),(2,5),(0,4)] [[(0,3),(2,5),(0,4),(2,5)]]
(.node [(2,5),(0,1),(2,4)] [[(0,1),(2,4)]]
(.node [(2,5),(0,1)] [[(0,1)]]
(.node [(2,4)] [[]]
.empty
.empty)
.empty)
(.node [(2,5),(0,3),(2,5),(0,2)] [[(0,3),(2,5),(0,2)]]
(.node [(2,5),(0,2)] [[(0,2)]]
.empty
.empty)
.empty))
(.node [(2,5),(0,4),(2,4)] [[(0,4),(2,4)]]
(.node [(2,5),(0,4)] [[(0,4)]]
(.node [(2,5),(0,3),(2,5),(0,5)] [[(0,3),(2,5),(0,5)],[(0,3),(2,5),(0,5),(0,2)],[(0,3),(2,5),(0,5),(0,5)],[(0,3),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty)
(.node [(2,5),(0,4),(2,5),(0,2)] [[(0,4),(2,5),(0,2)]]
.empty
.empty)))
(.node [(2,5),(0,5),(0,2),(0,2)] [[(0,5),(0,2),(0,2),(2,5)]]
(.node [(2,5),(0,5),(0,1),(2,5)] [[(0,5),(0,1),(2,5),(0,2)],[(0,5),(0,1),(2,5),(0,5)],[(0,5),(0,1),(2,5),(0,4)]]
(.node [(2,5),(0,5)] [[(0,5)]]
(.node [(2,5),(0,4),(2,5),(0,5)] [[(0,4),(2,5),(0,5)],[(0,4),(2,5),(0,5),(0,2)],[(0,4),(2,5),(0,5),(0,5)],[(0,4),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty)
(.node [(2,5),(0,5),(0,2)] [[(0,5),(0,2)]]
.empty
.empty))
(.node [(2,5),(0,5),(0,2),(2,5)] [[(0,5),(0,2),(2,5),(0,2)],[(0,5),(0,2),(2,5),(0,5)],[(0,5),(0,2),(2,5),(0,4)]]
(.node [(2,5),(0,5),(0,2),(0,5)] [[(0,5),(0,2),(0,5),(2,5)],[(0,5),(0,2),(0,5),(0,1)]]
(.node [(2,5),(0,5),(0,2),(0,3)] [[(0,5),(0,2),(0,3)]]
.empty
.empty)
.empty)
(.node [(2,5),(0,5),(0,3)] [[(0,5),(0,3)]]
.empty
.empty)))))
(.node [(3,3)] [[]]
(.node [(2,5),(2,5),(0,5)] [[(2,5),(0,5)]]
(.node [(2,5),(0,5),(0,5),(0,2)] [[(0,5),(0,5),(0,2),(2,5)],[(0,5),(0,5),(0,2),(0,1)]]
(.node [(2,5),(0,5),(0,4),(2,5)] [[(0,5),(0,4),(2,5),(0,2)],[(0,5),(0,4),(2,5),(0,5)],[(0,5),(0,4),(2,5),(0,4)]]
(.node [(2,5),(0,5),(0,3),(0,5)] [[(0,5),(0,3),(0,5),(2,5)],[(0,5),(0,3),(0,5),(0,1)]]
(.node [(2,5),(0,5),(0,3),(0,3)] [[(0,5),(0,3),(0,3)]]
.empty
.empty)
.empty)
(.node [(2,5),(0,5),(0,5),(0,1)] [[(0,5),(0,5),(0,1),(0,2)],[(0,5),(0,5),(0,1),(0,5)],[(0,5),(0,5),(0,1)],[(0,5),(0,5),(0,1),(0,3)]]
(.node [(2,5),(0,5),(0,5)] [[(0,5),(0,5)]]
.empty
.empty)
.empty))
(.node [(2,5),(2,5),(0,2)] [[(2,5),(0,2)]]
(.node [(2,5),(2,4)] [[(2,4)]]
(.node [(2,5),(0,5),(0,5),(2,5)] [[(0,5),(0,5),(2,5),(0,2)],[(0,5),(0,5),(2,5),(0,5)],[(0,5),(0,5),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(2,5),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
.empty
.empty)))
(.node [(3,2),(2,3),(2,4)] [[(2,3),(2,4)]]
(.node [(2,5),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
(.node [(2,5),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
(.node [(2,5),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
.empty
.empty)
.empty)
(.node [(3,2)] [[]]
(.node [(3,1)] [[]]
.empty
.empty)
.empty))
(.node [(3,2),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
(.node [(3,2),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
(.node [(3,2),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(3,2),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
.empty
.empty))))
(.node [(3,4),(0,2),(2,5),(0,2)] [[(0,2),(2,5),(0,2)]]
(.node [(3,3),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
(.node [(3,3),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
(.node [(3,3),(2,5),(0,2)] [[(2,5),(0,2)]]
(.node [(3,3),(2,4)] [[(2,4)]]
.empty
.empty)
.empty)
(.node [(3,3),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
(.node [(3,3),(2,5),(0,5)] [[(2,5),(0,5)]]
.empty
.empty)
.empty))
(.node [(3,4),(0,2),(0,1)] [[(0,2),(0,1)]]
(.node [(3,4)] [[]]
(.node [(3,3),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
.empty
.empty)
.empty)
(.node [(3,4),(0,2),(0,1),(0,2)] [[(0,2),(0,1),(0,2),(2,5)],[(0,2),(0,1),(0,2),(0,1)]]
.empty
.empty)))
(.node [(3,4),(0,5),(0,1),(0,2)] [[(0,5),(0,1),(0,2),(2,5)],[(0,5),(0,1),(0,2),(0,1)]]
(.node [(3,4),(0,3)] [[(0,3)]]
(.node [(3,4),(0,2),(2,5),(0,5)] [[(0,2),(2,5),(0,5)],[(0,2),(2,5),(0,5),(0,2)],[(0,2),(2,5),(0,5),(0,5)],[(0,2),(2,5),(0,5),(0,3)]]
(.node [(3,4),(0,2),(2,5),(0,4)] [[(0,2),(2,5),(0,4),(2,5)]]
.empty
.empty)
.empty)
(.node [(3,4),(0,5),(0,1)] [[(0,5),(0,1)]]
.empty
.empty))
(.node [(3,4),(0,5),(2,5),(0,2)] [[(0,5),(2,5),(0,2)]]
(.node [(3,4),(0,5),(0,1),(0,5)] [[(0,5),(0,1),(0,5),(2,5)],[(0,5),(0,1),(0,5),(0,1)]]
(.node [(3,4),(0,5),(0,1),(0,3)] [[(0,5),(0,1),(0,3)]]
.empty
.empty)
.empty)
(.node [(3,4),(0,5),(2,5),(0,4)] [[(0,5),(2,5),(0,4),(2,5)]]
.empty
.empty))))))
(.node [(5,5),(0,4),(2,5),(0,4)] [[(0,4),(2,5),(0,4),(2,5)]]
(.node [(3,5),(0,4),(2,4)] [[(0,4),(2,4)]]
(.node [(3,5),(0,2),(0,2),(0,1)] [[(0,2),(0,2),(0,1),(0,2)],[(0,2),(0,2),(0,1)]]
(.node [(3,5),(0,1),(2,4)] [[(0,1),(2,4)]]
(.node [(3,5),(0,1),(0,1),(0,2)] [[(0,1),(0,1),(0,2),(2,5)],[(0,1),(0,1),(0,2),(0,1)]]
(.node [(3,5),(0,1),(0,1)] [[(0,1),(0,1)]]
(.node [(3,5),(0,1)] [[(0,1)]]
.empty
.empty)
.empty)
(.node [(3,5),(0,1),(0,1),(0,5)] [[(0,1),(0,1),(0,5),(2,5)],[(0,1),(0,1),(0,5),(0,1)]]
(.node [(3,5),(0,1),(0,1),(0,3)] [[(0,1),(0,1),(0,3)]]
.empty
.empty)
.empty))
(.node [(3,5),(0,1),(2,5),(0,5)] [[(0,1),(2,5),(0,5)],[(0,1),(2,5),(0,5),(0,2)],[(0,1),(2,5),(0,5),(0,5)],[(0,1),(2,5),(0,5),(0,3)]]
(.node [(3,5),(0,1),(2,5),(0,4)] [[(0,1),(2,5),(0,4),(2,5)]]
(.node [(3,5),(0,1),(2,5),(0,2)] [[(0,1),(2,5),(0,2)]]
.empty
.empty)
.empty)
(.node [(3,5),(0,2)] [[(0,2)]]
.empty
.empty)))
(.node [(3,5),(0,3),(0,1),(2,5)] [[(0,3),(0,1),(2,5),(0,2)],[(0,3),(0,1),(2,5),(0,5)],[(0,3),(0,1),(2,5),(0,4)]]
(.node [(3,5),(0,2),(0,5),(0,1)] [[(0,2),(0,5),(0,1),(0,2)],[(0,2),(0,5),(0,1),(0,5)],[(0,2),(0,5),(0,1)],[(0,2),(0,5),(0,1),(0,3)]]
(.node [(3,5),(0,2),(0,3)] [[(0,2),(0,3)]]
(.node [(3,5),(0,2),(0,2),(2,5)] [[(0,2),(0,2),(2,5),(0,2)],[(0,2),(0,2),(2,5),(0,5)],[(0,2),(0,2),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(3,5),(0,3),(0,1),(0,1)] [[(0,3),(0,1),(0,1),(0,2)],[(0,3),(0,1),(0,1),(0,5)],[(0,3),(0,1),(0,1)],[(0,3),(0,1),(0,1),(0,3)]]
(.node [(3,5),(0,2),(0,5),(2,5)] [[(0,2),(0,5),(2,5),(0,2)],[(0,2),(0,5),(2,5),(0,5)],[(0,2),(0,5),(2,5),(0,4)]]
.empty
.empty)
.empty))
(.node [(3,5),(0,4),(0,1),(0,3)] [[(0,4),(0,1),(0,3)]]
(.node [(3,5),(0,4),(0,1),(0,2)] [[(0,4),(0,1),(0,2),(2,5)],[(0,4),(0,1),(0,2),(0,1)]]
(.node [(3,5),(0,4),(0,1)] [[(0,4),(0,1)]]
.empty
.empty)
.empty)
(.node [(3,5),(0,4),(0,1),(0,5)] [[(0,4),(0,1),(0,5),(2,5)],[(0,4),(0,1),(0,5),(0,1)]]
.empty
.empty))))
(.node [(4,3),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
(.node [(3,5),(0,5),(0,2),(0,1)] [[(0,5),(0,2),(0,1),(0,2)],[(0,5),(0,2),(0,1),(0,5)],[(0,5),(0,2),(0,1)],[(0,5),(0,2),(0,1),(0,3)]]
(.node [(3,5),(0,4),(2,5),(0,5)] [[(0,4),(2,5),(0,5)],[(0,4),(2,5),(0,5),(0,2)],[(0,4),(2,5),(0,5),(0,5)],[(0,4),(2,5),(0,5),(0,3)]]
(.node [(3,5),(0,4),(2,5),(0,4)] [[(0,4),(2,5),(0,4),(2,5)]]
(.node [(3,5),(0,4),(2,5),(0,2)] [[(0,4),(2,5),(0,2)]]
.empty
.empty)
.empty)
(.node [(3,5),(0,5),(0,1),(0,1)] [[(0,5),(0,1),(0,1),(0,1)],[(0,5),(0,1),(0,1),(2,5)]]
(.node [(3,5),(0,5)] [[(0,5)]]
.empty
.empty)
.empty))
(.node [(4,3)] [[]]
(.node [(3,5),(0,5),(0,4),(0,1)] [[(0,5),(0,4),(0,1),(0,1)],[(0,5),(0,4),(0,1),(2,5)]]
(.node [(3,5),(0,5),(0,2),(2,5)] [[(0,5),(0,2),(2,5),(0,2)],[(0,5),(0,2),(2,5),(0,5)],[(0,5),(0,2),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(4,3),(2,3),(2,4)] [[(2,3),(2,4)]]
.empty
.empty)))
(.node [(4,5),(0,5),(0,5),(0,1)] [[(0,5),(0,5),(0,1),(0,1)],[(0,5),(0,5),(0,1),(2,5)]]
(.node [(4,3),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
(.node [(4,3),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
(.node [(4,3),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
.empty
.empty)
.empty)
(.node [(4,5),(0,2)] [[(0,2)]]
.empty
.empty))
(.node [(5,5),(0,2)] [[(0,2)]]
(.node [(5,4)] [[]]
(.node [(4,5),(0,5),(2,4)] [[(0,5),(2,4)]]
.empty
.empty)
.empty)
(.node [(5,5),(0,4),(2,5),(0,2)] [[(0,4),(2,5),(0,2)]]
.empty
.empty)))))
(.node [(6,5),(0,4),(2,5),(0,5)] [[(0,4),(2,5),(0,5)],[(0,4),(2,5),(0,5),(0,2)],[(0,4),(2,5),(0,5),(0,5)],[(0,4),(2,5),(0,5),(0,3)]]
(.node [(6,3),(2,5),(0,5),(0,3)] [[(2,5),(0,5),(0,3)]]
(.node [(5,5),(0,5),(0,5),(2,5)] [[(0,5),(0,5),(2,5),(0,2)],[(0,5),(0,5),(2,5),(0,5)],[(0,5),(0,5),(2,5),(0,4)]]
(.node [(5,5),(0,5),(0,2),(2,5)] [[(0,5),(0,2),(2,5),(0,2)],[(0,5),(0,2),(2,5),(0,5)],[(0,5),(0,2),(2,5),(0,4)]]
(.node [(5,5),(0,5)] [[(0,5)]]
(.node [(5,5),(0,4),(2,5),(0,5)] [[(0,4),(2,5),(0,5)],[(0,4),(2,5),(0,5),(0,2)],[(0,4),(2,5),(0,5),(0,5)],[(0,4),(2,5),(0,5),(0,3)]]
.empty
.empty)
.empty)
(.node [(5,5),(0,5),(0,5),(0,1)] [[(0,5),(0,5),(0,1),(0,2)],[(0,5),(0,5),(0,1),(0,5)],[(0,5),(0,5),(0,1)],[(0,5),(0,5),(0,1),(0,3)]]
(.node [(5,5),(0,5),(0,3)] [[(0,5),(0,3)]]
.empty
.empty)
.empty))
(.node [(6,3),(2,5),(0,5)] [[(2,5),(0,5)]]
(.node [(6,3),(2,5),(0,4),(2,5)] [[(2,5),(0,4),(2,5),(0,2)],[(2,5),(0,4),(2,5),(0,5)],[(2,5),(0,4),(2,5),(0,4)]]
(.node [(6,3),(2,5),(0,2)] [[(2,5),(0,2)]]
.empty
.empty)
.empty)
(.node [(6,3),(2,5),(0,5),(0,2)] [[(2,5),(0,5),(0,2),(2,5)]]
.empty
.empty)))
(.node [(6,5),(0,1),(2,5),(0,5)] [[(0,1),(2,5),(0,5)],[(0,1),(2,5),(0,5),(0,2)],[(0,1),(2,5),(0,5),(0,5)],[(0,1),(2,5),(0,5),(0,3)]]
(.node [(6,5),(0,1),(2,5),(0,2)] [[(0,1),(2,5),(0,2)]]
(.node [(6,4)] [[]]
(.node [(6,3),(2,5),(0,5),(0,5)] [[(2,5),(0,5),(0,5),(2,5)],[(2,5),(0,5),(0,5),(0,1)]]
.empty
.empty)
.empty)
(.node [(6,5),(0,1),(2,5),(0,4)] [[(0,1),(2,5),(0,4),(2,5)]]
.empty
.empty))
(.node [(6,5),(0,4),(2,5),(0,2)] [[(0,4),(2,5),(0,2)]]
(.node [(6,5),(0,2),(2,4)] [[(0,2),(2,4)]]
(.node [(6,5),(0,2)] [[(0,2)]]
.empty
.empty)
.empty)
(.node [(6,5),(0,4),(2,5),(0,4)] [[(0,4),(2,5),(0,4),(2,5)]]
.empty
.empty))))
(.node [(8,4)] [[]]
(.node [(6,5),(0,5),(0,4),(0,3)] [[(0,5),(0,4),(0,3)]]
(.node [(6,5),(0,5),(0,3)] [[(0,5),(0,3)]]
(.node [(6,5),(0,5),(0,2),(2,5)] [[(0,5),(0,2),(2,5),(0,2)],[(0,5),(0,2),(2,5),(0,5)],[(0,5),(0,2),(2,5),(0,4)]]
(.node [(6,5),(0,5)] [[(0,5)]]
.empty
.empty)
.empty)
(.node [(6,5),(0,5),(0,4),(0,2)] [[(0,5),(0,4),(0,2),(2,5)]]
(.node [(6,5),(0,5),(0,3),(2,5)] [[(0,5),(0,3),(2,5),(0,2)],[(0,5),(0,3),(2,5),(0,5)],[(0,5),(0,3),(2,5),(0,4)]]
.empty
.empty)
.empty))
(.node [(6,5),(0,5),(0,5),(2,5)] [[(0,5),(0,5),(2,5),(0,2)],[(0,5),(0,5),(2,5),(0,5)],[(0,5),(0,5),(2,5),(0,4)]]
(.node [(6,5),(0,5),(0,5),(0,1)] [[(0,5),(0,5),(0,1),(0,2)],[(0,5),(0,5),(0,1)]]
(.node [(6,5),(0,5),(0,4),(0,5)] [[(0,5),(0,4),(0,5),(2,5)],[(0,5),(0,4),(0,5),(0,1)]]
.empty
.empty)
.empty)
(.node [(8,3),(2,4)] [[(2,4)]]
.empty
.empty)))
(.node [(8,5),(0,5)] [[(0,5)]]
(.node [(8,5),(0,4),(2,5),(0,4)] [[(0,4),(2,5),(0,4),(2,5)]]
(.node [(8,5),(0,4),(2,5),(0,2)] [[(0,4),(2,5),(0,2)]]
(.node [(8,5),(0,2)] [[(0,2)]]
.empty
.empty)
.empty)
(.node [(8,5),(0,4),(2,5),(0,5)] [[(0,4),(2,5),(0,5)],[(0,4),(2,5),(0,5),(0,2)],[(0,4),(2,5),(0,5),(0,5)],[(0,4),(2,5),(0,5),(0,3)]]
.empty
.empty))
(.node [(8,5),(0,5),(0,5),(0,1)] [[(0,5),(0,5),(0,1),(0,2)],[(0,5),(0,5),(0,1)]]
(.node [(8,5),(0,5),(0,3)] [[(0,5),(0,3)]]
(.node [(8,5),(0,5),(0,2),(2,5)] [[(0,5),(0,2),(2,5),(0,2)],[(0,5),(0,2),(2,5),(0,5)],[(0,5),(0,2),(2,5),(0,4)]]
.empty
.empty)
.empty)
(.node [(8,5),(0,5),(0,5),(2,5)] [[(0,5),(0,5),(2,5),(0,2)],[(0,5),(0,5),(2,5),(0,5)],[(0,5),(0,5),(2,5),(0,4)]]
.empty
.empty))))))))
  plans := (.node (0,[2],[(3,2),(2,5),(0,4)]) ⟨0,1,3,[0,4],[(2,5),(0,5),(0,1)],15⟩
(.node (0,[0],[(3,4),(0,3)]) ⟨0,1,3,[0,2],[(3,4)],11⟩
(.node (0,[],[(8,5),(0,5),(0,3)]) ⟨0,1,3,[2],[(2,2),(2,5),(0,5),(0,3)],20⟩
(.node (0,[],[(4,5),(0,5),(2,4)]) ⟨0,1,3,[2],[(3,5),(0,4),(2,4)],16⟩
(.node (0,[],[(4,3),(2,5),(0,4)]) ⟨0,1,3,[2],[(3,2),(2,5),(0,4)],16⟩
(.node (0,[],[(4,3)]) ⟨0,1,3,[2],[(3,2)],16⟩
(.node (0,[],[]) ⟨0,1,3,[2],[(2,2)],20⟩
.empty
.empty)
(.node (0,[],[(4,3),(2,3),(2,4)]) ⟨0,1,3,[2],[(3,2),(2,3),(2,4)],16⟩
.empty
.empty))
(.node (0,[],[(4,5),(0,2)]) ⟨0,1,3,[2],[(3,5),(0,1)],16⟩
(.node (0,[],[(4,3),(2,5),(0,5)]) ⟨0,1,3,[2],[(3,2),(2,5),(0,5)],16⟩
.empty
.empty)
(.node (0,[],[(4,5),(0,5),(0,5)]) ⟨0,1,3,[2],[(3,5),(0,5),(0,4)],16⟩
.empty
.empty)))
(.node (0,[],[(6,5),(0,5),(0,4)]) ⟨0,1,3,[2],[(2,5),(0,5),(0,5),(0,1)],20⟩
(.node (0,[],[(6,5),(0,2),(2,4)]) ⟨0,1,3,[2],[(2,5),(0,4),(2,4)],20⟩
(.node (0,[],[(6,4)]) ⟨0,1,3,[2],[(2,5),(0,1)],20⟩
.empty
.empty)
(.node (0,[],[(6,5),(0,5),(0,3)]) ⟨0,1,3,[2],[(2,5),(0,5),(0,5)],20⟩
.empty
.empty))
(.node (0,[],[(8,5),(0,4),(2,5)]) ⟨0,1,3,[2],[(2,2),(2,5),(0,4),(2,5)],20⟩
(.node (0,[],[(8,3),(2,4)]) ⟨0,1,3,[2],[(2,2),(2,3),(2,4)],20⟩
.empty
.empty)
(.node (0,[],[(8,5),(0,5),(0,2)]) ⟨0,1,3,[2],[(2,2),(2,5),(0,5),(0,2)],20⟩
.empty
.empty))))
(.node (0,[0],[(3,3)]) ⟨0,1,3,[0,2],[],11⟩
(.node (0,[0],[(2,5),(0,5),(0,1)]) ⟨0,1,3,[],[(2,5),(0,5),(0,2)],9⟩
(.node (0,[0],[]) ⟨0,1,3,[2],[(2,2)],20⟩
(.node (0,[],[(8,5),(0,5),(0,5)]) ⟨0,1,3,[2],[(2,2),(2,5),(0,5),(0,5)],20⟩
.empty
.empty)
(.node (0,[0],[(2,2)]) ⟨0,1,3,[],[(2,3)],9⟩
.empty
.empty))
(.node (0,[0],[(2,5),(2,4)]) ⟨0,1,3,[],[(2,5),(0,1),(2,4)],9⟩
(.node (0,[0],[(2,5),(0,5),(0,2)]) ⟨0,1,3,[],[(2,5),(0,5),(0,3)],9⟩
.empty
.empty)
(.node (0,[0],[(3,1)]) ⟨0,1,3,[2,0,2],[(2,2)],24⟩
.empty
.empty)))
(.node (0,[0],[(3,3),(2,5),(0,5)]) ⟨0,1,3,[0,2],[(5,5),(0,5)],11⟩
(.node (0,[0],[(3,3),(2,5),(0,2)]) ⟨0,1,3,[0,2],[(5,5),(0,2)],11⟩
(.node (0,[0],[(3,3),(2,4)]) ⟨0,1,3,[0,2],[(5,4)],11⟩
.empty
.empty)
(.node (0,[0],[(3,3),(2,5),(0,4)]) ⟨0,1,3,[0,2],[(5,5),(0,4)],11⟩
.empty
.empty))
(.node (0,[0],[(3,4),(0,2),(0,1)]) ⟨0,1,3,[0,2],[(3,4)],11⟩
(.node (0,[0],[(3,4)]) ⟨0,1,3,[0,2],[(3,1)],11⟩
.empty
.empty)
(.node (0,[0],[(3,4),(0,2),(2,5)]) ⟨0,1,3,[0,2],[(3,3),(2,5)],11⟩
.empty
.empty)))))
(.node (0,[0],[(5,5),(0,2)]) ⟨0,1,3,[2,2],[(3,4)],19⟩
(.node (0,[0],[(3,5),(0,2),(0,3)]) ⟨0,1,3,[0,2],[(3,5),(0,2)],11⟩
(.node (0,[0],[(3,5),(0,1),(2,4)]) ⟨0,1,3,[0,2],[(3,3),(2,4)],11⟩
(.node (0,[0],[(3,4),(0,5),(2,5)]) ⟨0,1,3,[0,2],[(3,5),(0,1),(2,5)],11⟩
(.node (0,[0],[(3,4),(0,5),(0,1)]) ⟨0,1,3,[0,2],[(3,5),(0,2)],11⟩
.empty
.empty)
(.node (0,[0],[(3,5),(0,1),(0,1)]) ⟨0,1,3,[0,2],[(3,4)],11⟩
.empty
.empty))
(.node (0,[0],[(3,5),(0,2)]) ⟨0,1,3,[0,2],[(3,4)],11⟩
(.node (0,[0],[(3,5),(0,1),(2,5)]) ⟨0,1,3,[0,2],[(3,3),(2,5)],11⟩
.empty
.empty)
(.node (0,[0],[(3,5),(0,2),(0,2)]) ⟨0,1,3,[0,2],[(3,5),(0,1)],11⟩
.empty
.empty)))
(.node (0,[0],[(3,5),(0,4),(2,5)]) ⟨0,1,3,[0,2],[(3,5),(0,1),(2,5)],11⟩
(.node (0,[0],[(3,5),(0,3),(0,1)]) ⟨0,1,3,[0,2],[(3,5),(0,1)],11⟩
(.node (0,[0],[(3,5),(0,2),(0,5)]) ⟨0,1,3,[0,2],[(3,5),(0,4)],11⟩
.empty
.empty)
(.node (0,[0],[(3,5),(0,4),(0,1)]) ⟨0,1,3,[0,2],[(3,5),(0,2)],11⟩
.empty
.empty))
(.node (0,[0],[(4,3)]) ⟨0,1,3,[2],[(3,2)],16⟩
(.node (0,[0],[(3,5),(0,5),(0,1)]) ⟨0,1,3,[0,2],[(3,5),(0,3)],11⟩
.empty
.empty)
(.node (0,[0],[(5,4)]) ⟨0,1,3,[2,2],[(3,1)],19⟩
.empty
.empty))))
(.node (0,[2],[(2,2),(2,5),(0,4)]) ⟨0,1,3,[],[(4,3),(2,5),(0,4)],11⟩
(.node (0,[0],[(5,5),(0,5),(0,3)]) ⟨0,1,3,[2,2],[(3,5),(0,5)],19⟩
(.node (0,[0],[(5,5),(0,5)]) ⟨0,1,3,[2,2],[(3,5),(0,2)],19⟩
(.node (0,[0],[(5,5),(0,4),(2,5)]) ⟨0,1,3,[2,2],[(3,5),(0,1),(2,5)],19⟩
.empty
.empty)
(.node (0,[0],[(5,5),(0,5),(0,2)]) ⟨0,1,3,[2,2],[(3,5),(0,4)],19⟩
.empty
.empty))
(.node (0,[2],[(2,2)]) ⟨0,1,3,[],[(4,3)],11⟩
(.node (0,[0],[(5,5),(0,5),(0,5)]) ⟨0,1,3,[2,2],[(3,5),(0,5),(0,2)],19⟩
.empty
.empty)
(.node (0,[2],[(2,2),(2,3),(2,4)]) ⟨0,1,3,[],[(4,3),(2,3),(2,4)],11⟩
.empty
.empty)))
(.node (0,[2],[(2,5),(0,5),(0,5)]) ⟨0,1,3,[],[(4,5),(0,5),(0,5),(0,1)],11⟩
(.node (0,[2],[(2,5),(0,1)]) ⟨0,1,3,[],[(4,5),(0,2)],11⟩
(.node (0,[2],[(2,2),(2,5),(0,5)]) ⟨0,1,3,[],[(4,3),(2,5),(0,5)],11⟩
.empty
.empty)
(.node (0,[2],[(2,5),(0,4),(2,4)]) ⟨0,1,3,[],[(4,5),(0,5),(2,4)],11⟩
.empty
.empty))
(.node (0,[2],[(3,2)]) ⟨0,1,3,[0,4],[(2,2)],15⟩
(.node (0,[2],[(3,1)]) ⟨0,1,3,[2,0,4],[(2,2)],24⟩
.empty
.empty)
(.node (0,[2],[(3,2),(2,3),(2,4)]) ⟨0,1,3,[0,4],[(2,5),(2,4)],15⟩
.empty
.empty))))))
(.node (0,[4],[(2,3)]) ⟨0,1,3,[],[(6,4)],13⟩
(.node (0,[2],[(6,5),(0,1),(2,5)]) ⟨0,1,3,[4],[(2,5),(0,3),(2,5)],20⟩
(.node (0,[2],[(3,5),(0,5)]) ⟨0,1,3,[0,4],[(3,5),(0,2)],11⟩
(.node (0,[2],[(3,5),(0,1),(2,5)]) ⟨0,1,3,[0,4],[(3,3),(2,5)],11⟩
(.node (0,[2],[(3,4)]) ⟨0,1,3,[0,4],[(3,1)],11⟩
(.node (0,[2],[(3,2),(2,5),(0,5)]) ⟨0,1,3,[0,4],[(2,5),(0,5),(0,2)],15⟩
.empty
.empty)
(.node (0,[2],[(3,5),(0,1)]) ⟨0,1,3,[0,4],[(3,3)],11⟩
.empty
.empty))
(.node (0,[2],[(3,5),(0,4),(2,4)]) ⟨0,1,3,[0,4],[(3,5),(0,1),(2,4)],11⟩
(.node (0,[2],[(3,5),(0,2)]) ⟨0,1,3,[0,4],[(3,4)],11⟩
.empty
.empty)
(.node (0,[2],[(3,5),(0,4),(2,5)]) ⟨0,1,3,[0,4],[(3,5),(0,1),(2,5)],11⟩
.empty
.empty)))
(.node (0,[2],[(6,3),(2,5),(0,2)]) ⟨0,1,3,[4],[(2,5),(2,5),(0,2)],20⟩
(.node (0,[2],[(3,5),(0,5),(0,4)]) ⟨0,1,3,[0,4],[(3,5),(0,5),(0,1)],11⟩
(.node (0,[2],[(3,5),(0,5),(0,2)]) ⟨0,1,3,[0,4],[(3,5),(0,4)],11⟩
.empty
.empty)
(.node (0,[2],[(4,3)]) ⟨0,1,3,[4],[(3,2)],16⟩
.empty
.empty))
(.node (0,[2],[(6,3),(2,5),(0,5)]) ⟨0,1,3,[4],[(2,5),(2,5),(0,5)],20⟩
(.node (0,[2],[(6,3),(2,5),(0,4)]) ⟨0,1,3,[4],[(2,5),(2,5),(0,4)],20⟩
.empty
.empty)
(.node (0,[2],[(6,4)]) ⟨0,1,3,[4],[(2,5),(0,1)],20⟩
.empty
.empty))))
(.node (0,[2],[(8,5),(0,4),(2,5)]) ⟨0,1,3,[4],[(2,2),(2,5),(0,4),(2,5)],20⟩
(.node (0,[2],[(6,5),(0,5),(0,2)]) ⟨0,1,3,[4],[(2,5),(0,5),(0,4)],20⟩
(.node (0,[2],[(6,5),(0,4),(2,5)]) ⟨0,1,3,[4],[(2,5),(0,5),(0,1),(2,5)],20⟩
(.node (0,[2],[(6,5),(0,2)]) ⟨0,1,3,[4],[(2,5),(0,4)],20⟩
.empty
.empty)
(.node (0,[2],[(6,5),(0,5)]) ⟨0,1,3,[4],[(2,5),(0,5),(0,2)],20⟩
.empty
.empty))
(.node (0,[2],[(6,5),(0,5),(0,5)]) ⟨0,1,3,[4],[(2,5),(0,5),(0,5),(0,2)],20⟩
(.node (0,[2],[(6,5),(0,5),(0,3)]) ⟨0,1,3,[4],[(2,5),(0,5),(0,5)],20⟩
.empty
.empty)
(.node (0,[2],[(8,5),(0,2)]) ⟨0,1,3,[4],[(2,2),(2,5),(0,2)],20⟩
.empty
.empty)))
(.node (0,[2],[(8,5),(0,5),(0,5)]) ⟨0,1,3,[4],[(2,2),(2,5),(0,5),(0,5)],20⟩
(.node (0,[2],[(8,5),(0,5),(0,2)]) ⟨0,1,3,[4],[(2,2),(2,5),(0,5),(0,2)],20⟩
(.node (0,[2],[(8,5),(0,5)]) ⟨0,1,3,[4],[(2,2),(2,5),(0,5)],20⟩
.empty
.empty)
(.node (0,[2],[(8,5),(0,5),(0,3)]) ⟨0,1,3,[4],[(2,2),(2,5),(0,5),(0,3)],20⟩
.empty
.empty))
(.node (0,[4],[(2,2),(2,5),(0,4)]) ⟨0,1,3,[],[(6,3),(2,5),(0,4)],13⟩
(.node (0,[4],[(2,2),(2,5),(0,2)]) ⟨0,1,3,[],[(6,3),(2,5),(0,2)],13⟩
.empty
.empty)
(.node (0,[4],[(2,2),(2,5),(0,5)]) ⟨0,1,3,[],[(6,3),(2,5),(0,5)],13⟩
.empty
.empty)))))
(.node (0,[4],[(6,5),(0,2)]) ⟨0,1,3,[6],[(2,5),(0,4)],20⟩
(.node (0,[4],[(2,5),(0,5),(0,4)]) ⟨0,1,3,[],[(6,5),(0,5),(0,5)],13⟩
(.node (0,[4],[(2,5),(0,4)]) ⟨0,1,3,[],[(6,5),(0,5)],13⟩
(.node (0,[4],[(2,5),(0,1),(2,4)]) ⟨0,1,3,[],[(6,5),(0,2),(2,4)],13⟩
(.node (0,[4],[(2,5),(0,1)]) ⟨0,1,3,[],[(6,5),(0,2)],13⟩
.empty
.empty)
(.node (0,[4],[(2,5),(0,3),(2,5)]) ⟨0,1,3,[],[(6,5),(0,4),(2,5)],13⟩
.empty
.empty))
(.node (0,[4],[(2,5),(0,5),(0,2)]) ⟨0,1,3,[],[(6,5),(0,5),(0,3)],13⟩
(.node (0,[4],[(2,5),(0,5),(0,1)]) ⟨0,1,3,[],[(6,5),(0,5),(0,2)],13⟩
.empty
.empty)
(.node (0,[4],[(2,5),(0,5),(0,3)]) ⟨0,1,3,[],[(6,5),(0,5),(0,4)],13⟩
.empty
.empty)))
(.node (0,[4],[(2,5),(2,5),(0,5)]) ⟨0,1,3,[],[(6,5),(0,1),(2,5),(0,5)],13⟩
(.node (0,[4],[(2,5),(2,5),(0,2)]) ⟨0,1,3,[],[(6,5),(0,1),(2,5),(0,2)],13⟩
(.node (0,[4],[(2,5),(0,5),(0,5)]) ⟨0,1,3,[],[(6,5),(0,5),(0,5),(0,1)],13⟩
.empty
.empty)
(.node (0,[4],[(2,5),(2,5),(0,4)]) ⟨0,1,3,[],[(6,5),(0,1),(2,5),(0,4)],13⟩
.empty
.empty))
(.node (0,[4],[(6,4)]) ⟨0,1,3,[6],[(2,5),(0,1)],20⟩
(.node (0,[4],[(3,2)]) ⟨0,1,3,[0,6],[(2,2)],15⟩
.empty
.empty)
(.node (0,[4],[(6,5),(0,1),(2,5)]) ⟨0,1,3,[6],[(2,5),(0,3),(2,5)],20⟩
.empty
.empty))))
(.node (0,[6],[(2,3)]) ⟨0,1,3,[],[(8,4)],15⟩
(.node (0,[4],[(6,5),(0,5),(0,3)]) ⟨0,1,3,[6],[(2,5),(0,5),(0,5)],20⟩
(.node (0,[4],[(6,5),(0,5)]) ⟨0,1,3,[6],[(2,5),(0,5),(0,2)],20⟩
(.node (0,[4],[(6,5),(0,4),(2,5)]) ⟨0,1,3,[6],[(2,5),(0,5),(0,1),(2,5)],20⟩
.empty
.empty)
(.node (0,[4],[(6,5),(0,5),(0,2)]) ⟨0,1,3,[6],[(2,5),(0,5),(0,4)],20⟩
.empty
.empty))
(.node (0,[4],[(8,4)]) ⟨0,1,3,[6],[(2,2),(2,4)],20⟩
(.node (0,[4],[(6,5),(0,5),(0,5)]) ⟨0,1,3,[6],[(2,5),(0,5),(0,5),(0,2)],20⟩
.empty
.empty)
(.node (0,[6],[(2,2),(2,4)]) ⟨0,1,3,[],[(8,3),(2,4)],15⟩
.empty
.empty)))
(.node (0,[6],[(2,5),(0,5),(0,1)]) ⟨0,1,3,[],[(8,5),(0,5),(0,2)],15⟩
(.node (0,[6],[(2,5),(0,3),(2,5)]) ⟨0,1,3,[],[(8,5),(0,4),(2,5)],15⟩
(.node (0,[6],[(2,5),(0,1)]) ⟨0,1,3,[],[(8,5),(0,2)],15⟩
.empty
.empty)
(.node (0,[6],[(2,5),(0,4)]) ⟨0,1,3,[],[(8,5),(0,5)],15⟩
.empty
.empty))
(.node (0,[6],[(2,5),(0,5),(0,4)]) ⟨0,1,3,[],[(8,5),(0,5),(0,5)],15⟩
(.node (0,[6],[(2,5),(0,5),(0,2)]) ⟨0,1,3,[],[(8,5),(0,5),(0,3)],15⟩
.empty
.empty)
(.node (0,[6],[(2,5),(0,5),(0,5)]) ⟨0,1,3,[],[(8,5),(0,5),(0,5),(0,1)],15⟩
.empty
.empty)))))))
}
theorem part6_checked : part6.all (fun s _ => checkState cert s) = true := by decide
theorem part7_checked : part7.all (fun s _ => checkState cert s) = true := by decide
theorem part5_key : checkState cert (0,[],[(4,5),(0,5),(0,5),(0,1)]) = true := by decide
theorem part5_checked : part5.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[],[(4,5),(0,5),(0,5),(0,1)]) () part6 part7 part5_key part6_checked part7_checked
theorem part9_checked : part9.all (fun s _ => checkState cert s) = true := by decide
theorem part10_checked : part10.all (fun s _ => checkState cert s) = true := by decide
theorem part8_key : checkState cert (0,[0,2,2,2],[(3,3),(2,5),(0,4),(2,5)]) = true := by decide
theorem part8_checked : part8.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,2,2],[(3,3),(2,5),(0,4),(2,5)]) () part9 part10 part8_key part9_checked part10_checked
theorem part4_key : checkState cert (0,[],[(8,5),(0,4),(2,5),(0,2)]) = true := by decide
theorem part4_checked : part4.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[],[(8,5),(0,4),(2,5),(0,2)]) () part5 part8 part4_key part5_checked part8_checked
theorem part13_checked : part13.all (fun s _ => checkState cert s) = true := by decide
theorem part14_checked : part14.all (fun s _ => checkState cert s) = true := by decide
theorem part12_key : checkState cert (0,[0,2,2,2],[(3,4),(0,5),(2,5),(0,5)]) = true := by decide
theorem part12_checked : part12.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,2,2],[(3,4),(0,5),(2,5),(0,5)]) () part13 part14 part12_key part13_checked part14_checked
theorem part16_checked : part16.all (fun s _ => checkState cert s) = true := by decide
theorem part17_checked : part17.all (fun s _ => checkState cert s) = true := by decide
theorem part15_key : checkState cert (0,[0,2,2,2],[(3,5),(0,4),(2,5),(0,5)]) = true := by decide
theorem part15_checked : part15.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,2,2],[(3,5),(0,4),(2,5),(0,5)]) () part16 part17 part15_key part16_checked part17_checked
theorem part11_key : checkState cert (0,[0,2,2,2],[(3,5),(0,2),(0,3)]) = true := by decide
theorem part11_checked : part11.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,2,2],[(3,5),(0,2),(0,3)]) () part12 part15 part11_key part12_checked part15_checked
theorem part3_key : checkState cert (0,[0,2,2,2],[(3,4),(0,2),(2,5),(0,4)]) = true := by decide
theorem part3_checked : part3.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,2,2],[(3,4),(0,2),(2,5),(0,4)]) () part4 part11 part3_key part4_checked part11_checked
theorem part21_checked : part21.all (fun s _ => checkState cert s) = true := by decide
theorem part22_checked : part22.all (fun s _ => checkState cert s) = true := by decide
theorem part20_key : checkState cert (0,[0,2,2,4],[(3,4)]) = true := by decide
theorem part20_checked : part20.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,2,4],[(3,4)]) () part21 part22 part20_key part21_checked part22_checked
theorem part24_checked : part24.all (fun s _ => checkState cert s) = true := by decide
theorem part25_checked : part25.all (fun s _ => checkState cert s) = true := by decide
theorem part23_key : checkState cert (0,[0,2,2,4],[(5,5),(0,2)]) = true := by decide
theorem part23_checked : part23.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,2,4],[(5,5),(0,2)]) () part24 part25 part23_key part24_checked part25_checked
theorem part19_key : checkState cert (0,[0,2,2,4],[(3,5),(0,4),(0,1)]) = true := by decide
theorem part19_checked : part19.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,2,4],[(3,5),(0,4),(0,1)]) () part20 part23 part19_key part20_checked part23_checked
theorem part28_checked : part28.all (fun s _ => checkState cert s) = true := by decide
theorem part29_checked : part29.all (fun s _ => checkState cert s) = true := by decide
theorem part27_key : checkState cert (0,[0,2,4,2],[(3,3),(2,5),(0,5),(0,3)]) = true := by decide
theorem part27_checked : part27.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,4,2],[(3,3),(2,5),(0,5),(0,3)]) () part28 part29 part27_key part28_checked part29_checked
theorem part31_checked : part31.all (fun s _ => checkState cert s) = true := by decide
theorem part32_checked : part32.all (fun s _ => checkState cert s) = true := by decide
theorem part30_key : checkState cert (0,[0,2,4,2],[(5,5),(0,5),(0,2),(2,5)]) = true := by decide
theorem part30_checked : part30.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,4,2],[(5,5),(0,5),(0,2),(2,5)]) () part31 part32 part30_key part31_checked part32_checked
theorem part26_key : checkState cert (0,[0,2,4,2],[(3,5),(0,2),(0,3)]) = true := by decide
theorem part26_checked : part26.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,4,2],[(3,5),(0,2),(0,3)]) () part27 part30 part26_key part27_checked part30_checked
theorem part18_key : checkState cert (0,[0,2,4],[]) = true := by decide
theorem part18_checked : part18.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,4],[]) () part19 part26 part18_key part19_checked part26_checked
theorem part2_key : checkState cert (0,[0,2,2,2],[(5,5),(0,5),(0,5),(0,1)]) = true := by decide
theorem part2_checked : part2.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,2,2,2],[(5,5),(0,5),(0,5),(0,1)]) () part3 part18 part2_key part3_checked part18_checked
theorem part37_checked : part37.all (fun s _ => checkState cert s) = true := by decide
theorem part38_checked : part38.all (fun s _ => checkState cert s) = true := by decide
theorem part36_key : checkState cert (0,[0,4,2,2],[(3,3),(2,5),(0,5)]) = true := by decide
theorem part36_checked : part36.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,4,2,2],[(3,3),(2,5),(0,5)]) () part37 part38 part36_key part37_checked part38_checked
theorem part40_checked : part40.all (fun s _ => checkState cert s) = true := by decide
theorem part41_checked : part41.all (fun s _ => checkState cert s) = true := by decide
theorem part39_key : checkState cert (0,[0,4,4,2],[(2,2)]) = true := by decide
theorem part39_checked : part39.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,4,4,2],[(2,2)]) () part40 part41 part39_key part40_checked part41_checked
theorem part35_key : checkState cert (0,[0,4,2,2],[(3,5),(0,4),(0,1)]) = true := by decide
theorem part35_checked : part35.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,4,2,2],[(3,5),(0,4),(0,1)]) () part36 part39 part35_key part36_checked part39_checked
theorem part44_checked : part44.all (fun s _ => checkState cert s) = true := by decide
theorem part45_checked : part45.all (fun s _ => checkState cert s) = true := by decide
theorem part43_key : checkState cert (0,[2],[(3,5),(0,1)]) = true := by decide
theorem part43_checked : part43.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2],[(3,5),(0,1)]) () part44 part45 part43_key part44_checked part45_checked
theorem part47_checked : part47.all (fun s _ => checkState cert s) = true := by decide
theorem part48_checked : part48.all (fun s _ => checkState cert s) = true := by decide
theorem part46_key : checkState cert (0,[2,2,2,2],[(3,5),(0,5),(0,2),(2,5)]) = true := by decide
theorem part46_checked : part46.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2,2],[(3,5),(0,5),(0,2),(2,5)]) () part47 part48 part46_key part47_checked part48_checked
theorem part42_key : checkState cert (0,[2,2,2,2],[(3,5),(0,1),(2,5),(0,2)]) = true := by decide
theorem part42_checked : part42.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2,2],[(3,5),(0,1),(2,5),(0,2)]) () part43 part46 part42_key part43_checked part46_checked
theorem part34_key : checkState cert (0,[2],[(2,5),(0,4),(2,4)]) = true := by decide
theorem part34_checked : part34.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2],[(2,5),(0,4),(2,4)]) () part35 part42 part34_key part35_checked part42_checked
theorem part52_checked : part52.all (fun s _ => checkState cert s) = true := by decide
theorem part53_checked : part53.all (fun s _ => checkState cert s) = true := by decide
theorem part51_key : checkState cert (0,[2,2,2,2],[(6,5),(0,5),(0,3)]) = true := by decide
theorem part51_checked : part51.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2,2],[(6,5),(0,5),(0,3)]) () part52 part53 part51_key part52_checked part53_checked
theorem part55_checked : part55.all (fun s _ => checkState cert s) = true := by decide
theorem part56_checked : part56.all (fun s _ => checkState cert s) = true := by decide
theorem part54_key : checkState cert (0,[2,2,2,4],[(3,5),(0,4),(2,5),(0,2)]) = true := by decide
theorem part54_checked : part54.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2,4],[(3,5),(0,4),(2,5),(0,2)]) () part55 part56 part54_key part55_checked part56_checked
theorem part50_key : checkState cert (0,[2,2,2,2],[(8,5),(0,5),(0,3)]) = true := by decide
theorem part50_checked : part50.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2,2],[(8,5),(0,5),(0,3)]) () part51 part54 part50_key part51_checked part54_checked
theorem part59_checked : part59.all (fun s _ => checkState cert s) = true := by decide
theorem part60_checked : part60.all (fun s _ => checkState cert s) = true := by decide
theorem part58_key : checkState cert (0,[2,2,2,4],[(6,5),(0,4),(2,5),(0,4)]) = true := by decide
theorem part58_checked : part58.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2,4],[(6,5),(0,4),(2,5),(0,4)]) () part59 part60 part58_key part59_checked part60_checked
theorem part62_checked : part62.all (fun s _ => checkState cert s) = true := by decide
theorem part63_checked : part63.all (fun s _ => checkState cert s) = true := by decide
theorem part61_key : checkState cert (0,[2,2,4],[(6,3),(2,5),(0,4),(2,5)]) = true := by decide
theorem part61_checked : part61.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,4],[(6,3),(2,5),(0,4),(2,5)]) () part62 part63 part61_key part62_checked part63_checked
theorem part57_key : checkState cert (0,[2,2,2,4],[(8,5),(0,4),(2,5),(0,4)]) = true := by decide
theorem part57_checked : part57.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2,4],[(8,5),(0,4),(2,5),(0,4)]) () part58 part61 part57_key part58_checked part61_checked
theorem part49_key : checkState cert (0,[2,2,2,4],[(6,3),(2,5),(0,5),(0,2)]) = true := by decide
theorem part49_checked : part49.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2,4],[(6,3),(2,5),(0,5),(0,2)]) () part50 part57 part49_key part50_checked part57_checked
theorem part33_key : checkState cert (0,[2,2,2,2],[(6,5),(0,1),(2,5),(0,2)]) = true := by decide
theorem part33_checked : part33.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,2,2],[(6,5),(0,1),(2,5),(0,2)]) () part34 part49 part33_key part34_checked part49_checked
theorem part1_key : checkState cert (0,[0,4],[(2,5),(0,5),(0,2),(0,5)]) = true := by decide
theorem part1_checked : part1.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[0,4],[(2,5),(0,5),(0,2),(0,5)]) () part2 part33 part1_key part2_checked part33_checked
theorem part69_checked : part69.all (fun s _ => checkState cert s) = true := by decide
theorem part70_checked : part70.all (fun s _ => checkState cert s) = true := by decide
theorem part68_key : checkState cert (0,[2,2,4],[(6,5),(0,5),(0,5),(2,5)]) = true := by decide
theorem part68_checked : part68.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,4],[(6,5),(0,5),(0,5),(2,5)]) () part69 part70 part68_key part69_checked part70_checked
theorem part72_checked : part72.all (fun s _ => checkState cert s) = true := by decide
theorem part73_checked : part73.all (fun s _ => checkState cert s) = true := by decide
theorem part71_key : checkState cert (0,[2,2,4,2],[(6,5),(0,1),(2,5),(0,2)]) = true := by decide
theorem part71_checked : part71.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,4,2],[(6,5),(0,1),(2,5),(0,2)]) () part72 part73 part71_key part72_checked part73_checked
theorem part67_key : checkState cert (0,[2,2,4],[(8,5),(0,5),(0,5),(2,5)]) = true := by decide
theorem part67_checked : part67.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,4],[(8,5),(0,5),(0,5),(2,5)]) () part68 part71 part67_key part68_checked part71_checked
theorem part76_checked : part76.all (fun s _ => checkState cert s) = true := by decide
theorem part77_checked : part77.all (fun s _ => checkState cert s) = true := by decide
theorem part75_key : checkState cert (0,[2,2,4,2],[(8,5),(0,5),(0,3)]) = true := by decide
theorem part75_checked : part75.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,4,2],[(8,5),(0,5),(0,3)]) () part76 part77 part75_key part76_checked part77_checked
theorem part79_checked : part79.all (fun s _ => checkState cert s) = true := by decide
theorem part80_checked : part80.all (fun s _ => checkState cert s) = true := by decide
theorem part78_key : checkState cert (0,[2,4],[(6,5),(0,5),(0,2),(2,5)]) = true := by decide
theorem part78_checked : part78.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4],[(6,5),(0,5),(0,2),(2,5)]) () part79 part80 part78_key part79_checked part80_checked
theorem part74_key : checkState cert (0,[2,4],[(6,3),(2,5),(0,5),(0,5)]) = true := by decide
theorem part74_checked : part74.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4],[(6,3),(2,5),(0,5),(0,5)]) () part75 part78 part74_key part75_checked part78_checked
theorem part66_key : checkState cert (0,[2,2,4,2],[(6,5),(0,5),(0,3)]) = true := by decide
theorem part66_checked : part66.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,4,2],[(6,5),(0,5),(0,3)]) () part67 part74 part66_key part67_checked part74_checked
theorem part84_checked : part84.all (fun s _ => checkState cert s) = true := by decide
theorem part85_checked : part85.all (fun s _ => checkState cert s) = true := by decide
theorem part83_key : checkState cert (0,[2,4,2,2],[(6,5),(0,4),(2,5),(0,5)]) = true := by decide
theorem part83_checked : part83.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4,2,2],[(6,5),(0,4),(2,5),(0,5)]) () part84 part85 part83_key part84_checked part85_checked
theorem part87_checked : part87.all (fun s _ => checkState cert s) = true := by decide
theorem part88_checked : part88.all (fun s _ => checkState cert s) = true := by decide
theorem part86_key : checkState cert (0,[4],[(6,5),(0,5)]) = true := by decide
theorem part86_checked : part86.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4],[(6,5),(0,5)]) () part87 part88 part86_key part87_checked part88_checked
theorem part82_key : checkState cert (0,[4],[(2,5),(0,5),(0,3),(0,2)]) = true := by decide
theorem part82_checked : part82.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4],[(2,5),(0,5),(0,3),(0,2)]) () part83 part86 part82_key part83_checked part86_checked
theorem part91_checked : part91.all (fun s _ => checkState cert s) = true := by decide
theorem part92_checked : part92.all (fun s _ => checkState cert s) = true := by decide
theorem part90_key : checkState cert (0,[4,2,2,2],[(2,5),(0,5),(0,1),(2,5)]) = true := by decide
theorem part90_checked : part90.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,2,2],[(2,5),(0,5),(0,1),(2,5)]) () part91 part92 part90_key part91_checked part92_checked
theorem part94_checked : part94.all (fun s _ => checkState cert s) = true := by decide
theorem part95_checked : part95.all (fun s _ => checkState cert s) = true := by decide
theorem part93_key : checkState cert (0,[4,2,2,2],[(6,5),(0,4),(2,5),(0,5)]) = true := by decide
theorem part93_checked : part93.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,2,2],[(6,5),(0,4),(2,5),(0,5)]) () part94 part95 part93_key part94_checked part95_checked
theorem part89_key : checkState cert (0,[4,2,2,2],[(2,5),(2,5),(0,5),(0,3)]) = true := by decide
theorem part89_checked : part89.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,2,2],[(2,5),(2,5),(0,5),(0,3)]) () part90 part93 part89_key part90_checked part93_checked
theorem part81_key : checkState cert (0,[4,2,2,2],[(2,2),(2,5),(0,5),(0,2)]) = true := by decide
theorem part81_checked : part81.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,2,2],[(2,2),(2,5),(0,5),(0,2)]) () part82 part89 part81_key part82_checked part89_checked
theorem part65_key : checkState cert (0,[2,4,2,2],[(6,3),(2,5),(0,5),(0,3)]) = true := by decide
theorem part65_checked : part65.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,4,2,2],[(6,3),(2,5),(0,5),(0,3)]) () part66 part81 part65_key part66_checked part81_checked
theorem part100_checked : part100.all (fun s _ => checkState cert s) = true := by decide
theorem part101_checked : part101.all (fun s _ => checkState cert s) = true := by decide
theorem part99_key : checkState cert (0,[4,2,2,4],[(2,5),(0,4)]) = true := by decide
theorem part99_checked : part99.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,2,4],[(2,5),(0,4)]) () part100 part101 part99_key part100_checked part101_checked
theorem part103_checked : part103.all (fun s _ => checkState cert s) = true := by decide
theorem part104_checked : part104.all (fun s _ => checkState cert s) = true := by decide
theorem part102_key : checkState cert (0,[4,2,2,4],[(6,5),(0,4),(2,5),(0,4)]) = true := by decide
theorem part102_checked : part102.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,2,4],[(6,5),(0,4),(2,5),(0,4)]) () part103 part104 part102_key part103_checked part104_checked
theorem part98_key : checkState cert (0,[4,2,2,4],[(2,5),(2,5),(0,5),(0,2)]) = true := by decide
theorem part98_checked : part98.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,2,4],[(2,5),(2,5),(0,5),(0,2)]) () part99 part102 part98_key part99_checked part102_checked
theorem part107_checked : part107.all (fun s _ => checkState cert s) = true := by decide
theorem part108_checked : part108.all (fun s _ => checkState cert s) = true := by decide
theorem part106_key : checkState cert (0,[4,2,4],[(2,5),(0,5),(0,1),(2,5)]) = true := by decide
theorem part106_checked : part106.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,4],[(2,5),(0,5),(0,1),(2,5)]) () part107 part108 part106_key part107_checked part108_checked
theorem part110_checked : part110.all (fun s _ => checkState cert s) = true := by decide
theorem part111_checked : part111.all (fun s _ => checkState cert s) = true := by decide
theorem part109_key : checkState cert (0,[4,2,4,2],[(2,5),(0,1)]) = true := by decide
theorem part109_checked : part109.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,4,2],[(2,5),(0,1)]) () part110 part111 part109_key part110_checked part111_checked
theorem part105_key : checkState cert (0,[4,2,4],[(2,5),(2,5),(0,5),(0,3)]) = true := by decide
theorem part105_checked : part105.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,4],[(2,5),(2,5),(0,5),(0,3)]) () part106 part109 part105_key part106_checked part109_checked
theorem part97_key : checkState cert (0,[4,2,4],[(2,2),(2,5),(0,5)]) = true := by decide
theorem part97_checked : part97.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,4],[(2,2),(2,5),(0,5)]) () part98 part105 part97_key part98_checked part105_checked
theorem part115_checked : part115.all (fun s _ => checkState cert s) = true := by decide
theorem part116_checked : part116.all (fun s _ => checkState cert s) = true := by decide
theorem part114_key : checkState cert (0,[4,4],[(2,5),(0,3),(2,5),(0,4)]) = true := by decide
theorem part114_checked : part114.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,4],[(2,5),(0,3),(2,5),(0,4)]) () part115 part116 part114_key part115_checked part116_checked
theorem part118_checked : part118.all (fun s _ => checkState cert s) = true := by decide
theorem part119_checked : part119.all (fun s _ => checkState cert s) = true := by decide
theorem part117_key : checkState cert (0,[4,4,2,2],[(2,5),(0,3),(2,5),(0,4)]) = true := by decide
theorem part117_checked : part117.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,4,2,2],[(2,5),(0,3),(2,5),(0,4)]) () part118 part119 part117_key part118_checked part119_checked
theorem part113_key : checkState cert (0,[4,4],[(2,5),(2,5),(0,4),(2,5)]) = true := by decide
theorem part113_checked : part113.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,4],[(2,5),(2,5),(0,4),(2,5)]) () part114 part117 part113_key part114_checked part117_checked
theorem part122_checked : part122.all (fun s _ => checkState cert s) = true := by decide
theorem part123_checked : part123.all (fun s _ => checkState cert s) = true := by decide
theorem part121_key : checkState cert (0,[6],[(2,5),(0,5),(0,1),(2,5)]) = true := by decide
theorem part121_checked : part121.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[6],[(2,5),(0,5),(0,1),(2,5)]) () part122 part123 part121_key part122_checked part123_checked
theorem part125_checked : part125.all (fun s _ => checkState cert s) = true := by decide
theorem part126_checked : part126.all (fun s _ => checkState cert s) = true := by decide
theorem part124_key : checkState cert (0,[6,2,2,4],[(2,5),(0,3),(2,5),(0,5)]) = true := by decide
theorem part124_checked : part124.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[6,2,2,4],[(2,5),(0,3),(2,5),(0,5)]) () part125 part126 part124_key part125_checked part126_checked
theorem part120_key : checkState cert (0,[6,2,2,2],[(2,5),(0,4)]) = true := by decide
theorem part120_checked : part120.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[6,2,2,2],[(2,5),(0,4)]) () part121 part124 part120_key part121_checked part124_checked
theorem part112_key : checkState cert (0,[4,4,2,2],[(2,5),(2,5),(0,4),(2,5)]) = true := by decide
theorem part112_checked : part112.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,4,2,2],[(2,5),(2,5),(0,4),(2,5)]) () part113 part120 part112_key part113_checked part120_checked
theorem part96_key : checkState cert (0,[4,2,4,2],[(2,5),(0,5),(0,5)]) = true := by decide
theorem part96_checked : part96.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,4,2],[(2,5),(0,5),(0,5)]) () part97 part112 part96_key part97_checked part112_checked
theorem part64_key : checkState cert (0,[4,2,2,4],[(2,2),(2,5),(0,5)]) = true := by decide
theorem part64_checked : part64.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[4,2,2,4],[(2,2),(2,5),(0,5)]) () part65 part96 part64_key part65_checked part96_checked
theorem part0_key : checkState cert (0,[2,2,4],[(6,5),(0,1),(2,5),(0,5)]) = true := by decide
theorem part0_checked : part0.all (fun s _ => checkState cert s) = true :=
  Dict.all_node (fun s _ => checkState cert s) (0,[2,2,4],[(6,5),(0,1),(2,5),(0,5)]) () part1 part64 part0_key part1_checked part64_checked

theorem graph_checked : check cert = true :=
  check_from_parts cert (by decide) part0_checked
theorem local_checked : checkLocalAll chunkEncoding table cert = true := by decide
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,15,13,24,17,22,10,7,14,3]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert chunkEncoding table cert graph_checked local_checked m hm)
#print axioms cover
end BB6.Agent2Raw132LCFastBank.L10395
