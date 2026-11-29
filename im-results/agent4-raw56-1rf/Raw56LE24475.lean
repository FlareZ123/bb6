import Raw56LE24475Replay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE24475
open BB6Coverage BB6Coverage.Agent31Pump

-- Untrusted discovery data; each chunk is checked by replaySound using rfl.
def c0 : Words := ([],[(false,1),(true,3)])
def c1 : Words := ([(false,2),(true,1)],[(true,67)])
def acts0 : List Act := [
  .two Frame.root 2 none,
  .near3 (Frame.part [(true,3)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,4)],
  .long1 (Pop.part 4 []) 7 none,
  .large Pop.root [(false,1),(true,11)],
  .short1 Frame.root 4 [(true,9)],
  .two (Frame.part [(false,4),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,4),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,4),(true,1)],
  .long1 (Pop.part 11 [(false,4),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,3),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,1),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,2)],
  .long1 (Pop.part 2 []) 63 none,
  .near3 Frame.root [(true,66)]
]
theorem reach0 : Reach (cfg c0) (cfg c1) :=
  replaySound acts0 c0 c1 rfl

def c2 : Words := ([(false,14),(true,1),(false,96),(true,1)],[(true,11)])
def acts1 : List Act := [
  .repeatEnd 1 67 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 71 none,
  .two Frame.root 74 none,
  .near3 (Frame.part [(true,75)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,76)],
  .long1 (Pop.part 76 []) 7 none,
  .large Pop.root [(false,73),(true,11)],
  .repeatRoot 24 4 [(false,1),(true,11)],
  .short1 Frame.root 100 [(true,9)],
  .two (Frame.part [(false,100),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,100),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,100),(true,1)],
  .long1 (Pop.part 11 [(false,100),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,99),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,97),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,96),(true,1)]) 12 [(true,10)]
]
theorem reach1 : Reach (cfg c1) (cfg c2) :=
  replaySound acts1 c1 c2 rfl

def c3 : Words := ([(false,70),(true,1)],[(true,4),(false,369),(true,11)])
def acts2 : List Act := [
  .repeatEnd 13 11 [(false,1),(true,1),(false,96),(true,1)],
  .long1 (Pop.part 1 [(false,96),(true,1)]) 63 none,
  .two (Frame.part [(false,95),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,95),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,95),(true,1)],
  .long1 (Pop.part 68 [(false,95),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,94),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,73),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,72),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,72),(true,1)],
  .long1 (Pop.part 1 [(false,72),(true,1)]) 367 none,
  .two (Frame.part [(false,71),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,71),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,71),(true,1)],
  .long1 (Pop.part 372 [(false,71),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,70),(true,1)]) [(false,369),(true,11)]
]
theorem reach2 : Reach (cfg c2) (cfg c3) :=
  replaySound acts2 c2 c3 rfl

def c4 : Words := ([],[(false,2368),(true,11)])
def acts3 : List Act := [
  .repeatFinite 69 4 [(false,1),(true,1)] [(false,162),(true,11)],
  .long1 (Pop.part 1 []) 280 (some [(false,159),(true,11)]),
  .two Frame.root 283 (some [(false,155),(true,11)]),
  .near3 (Frame.part [(true,284)]) [(true,2),(false,155),(true,11)],
  .repeatFinite 1 3 [(false,1),(true,285)] [(false,152),(true,11)],
  .long1 (Pop.part 285 []) 7 (some [(false,149),(true,11)]),
  .large Pop.root [(false,282),(true,11),(false,149),(true,11)],
  .repeatRoot 94 4 [(true,11),(false,149),(true,11)],
  .repeatRoot 49 391 [(false,2),(true,11)],
  .short2 Frame.root 587 [(true,10)],
  .repeatEnd 588 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 2363 none,
  .two Frame.root 2366 none,
  .near3 (Frame.part [(true,2367)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,2368)],
  .long1 (Pop.part 2368 []) 7 none
]
theorem reach3 : Reach (cfg c3) (cfg c4) :=
  replaySound acts3 c3 c4 rfl

def c5 : Words := ([(false,3151),(true,1)],[(false,68),(true,11)])
def acts4 : List Act := [
  .large Pop.root [(false,2365),(true,11)],
  .repeatRoot 788 4 [(false,1),(true,11)],
  .short1 Frame.root 3156 [(true,9)],
  .two (Frame.part [(false,3156),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,3156),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,3156),(true,1)],
  .long1 (Pop.part 11 [(false,3156),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,3155),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,3153),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,3152),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,3152),(true,1)],
  .long1 (Pop.part 1 [(false,3152),(true,1)]) 63 none,
  .two (Frame.part [(false,3151),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,3151),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,3151),(true,1)],
  .long1 (Pop.part 68 [(false,3151),(true,1)]) 7 none
]
theorem reach4 : Reach (cfg c4) (cfg c5) :=
  replaySound acts4 c4 c5 rfl

def c6 : Words := ([(false,1),(true,12520)],[(true,7)])
def acts5 : List Act := [
  .large (Pop.part 0 [(false,3150),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,3129),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,3128),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,3128),(true,1)],
  .long1 (Pop.part 1 [(false,3128),(true,1)]) 367 none,
  .two (Frame.part [(false,3127),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,3127),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,3127),(true,1)],
  .long1 (Pop.part 372 [(false,3127),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,3126),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,3003),(true,1)] [(true,11)],
  .repeatEnd 3002 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 12515 none,
  .two Frame.root 12518 none,
  .near3 (Frame.part [(true,12519)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,12520)]
]
theorem reach5 : Reach (cfg c5) (cfg c6) :=
  replaySound acts5 c5 c6 rfl

def c7 : Words := ([(false,1),(true,68),(false,16687),(true,1)],[(true,7)])
def acts6 : List Act := [
  .long1 (Pop.part 12520 []) 7 none,
  .large Pop.root [(false,12517),(true,11)],
  .repeatRoot 4172 4 [(false,1),(true,11)],
  .short1 Frame.root 16692 [(true,9)],
  .two (Frame.part [(false,16692),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,16692),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,16692),(true,1)],
  .long1 (Pop.part 11 [(false,16692),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,16691),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,16689),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,16688),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,16688),(true,1)],
  .long1 (Pop.part 1 [(false,16688),(true,1)]) 63 none,
  .two (Frame.part [(false,16687),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,16687),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,16687),(true,1)]
]
theorem reach6 : Reach (cfg c6) (cfg c7) :=
  replaySound acts6 c6 c7 rfl

def c8 : Words := ([(false,2),(true,66664)],[(true,3)])
def acts7 : List Act := [
  .long1 (Pop.part 68 [(false,16687),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,16686),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,16665),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,16664),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,16664),(true,1)],
  .long1 (Pop.part 1 [(false,16664),(true,1)]) 367 none,
  .two (Frame.part [(false,16663),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,16663),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,16663),(true,1)],
  .long1 (Pop.part 372 [(false,16663),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,16662),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,16539),(true,1)] [(true,11)],
  .repeatEnd 16538 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 66659 none,
  .two Frame.root 66662 none,
  .near3 (Frame.part [(true,66663)]) [(true,2)]
]
theorem reach7 : Reach (cfg c7) (cfg c8) :=
  replaySound acts7 c7 c8 rfl

def c9 : Words := ([(false,2),(true,68),(false,88879),(true,1)],[(true,3)])
def acts8 : List Act := [
  .repeatEnd 1 3 [(false,1),(true,66664)],
  .long1 (Pop.part 66664 []) 7 none,
  .large Pop.root [(false,66661),(true,11)],
  .repeatRoot 22220 4 [(false,1),(true,11)],
  .short1 Frame.root 88884 [(true,9)],
  .two (Frame.part [(false,88884),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,88884),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,88884),(true,1)],
  .long1 (Pop.part 11 [(false,88884),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,88883),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,88881),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,88880),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,88880),(true,1)],
  .long1 (Pop.part 1 [(false,88880),(true,1)]) 63 none,
  .two (Frame.part [(false,88879),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,88879),(true,1)]) [(true,2)]
]
theorem reach8 : Reach (cfg c8) (cfg c9) :=
  replaySound acts8 c8 c9 rfl

def c10 : Words := ([(false,1),(true,355431)],[(false,2),(true,3)])
def acts9 : List Act := [
  .repeatEnd 1 3 [(false,1),(true,68),(false,88879),(true,1)],
  .long1 (Pop.part 68 [(false,88879),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,88878),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,88857),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,88856),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,88856),(true,1)],
  .long1 (Pop.part 1 [(false,88856),(true,1)]) 367 none,
  .two (Frame.part [(false,88855),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,88855),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,88855),(true,1)],
  .long1 (Pop.part 372 [(false,88855),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,88854),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,88731),(true,1)] [(true,11)],
  .repeatEnd 88730 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 355427 none,
  .two Frame.root 355430 none
]
theorem reach9 : Reach (cfg c9) (cfg c10) :=
  replaySound acts9 c9 c10 rfl

def c11 : Words := ([(false,1),(true,67),(false,473903),(true,1)],[(false,2),(true,3)])
def acts10 : List Act := [
  .near3 (Frame.part [(true,355431)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,355432)],
  .long1 (Pop.part 355432 []) 7 none,
  .large Pop.root [(false,355429),(true,11)],
  .repeatRoot 118476 4 [(false,1),(true,11)],
  .short1 Frame.root 473908 [(true,9)],
  .two (Frame.part [(false,473908),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,473908),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,473908),(true,1)],
  .long1 (Pop.part 11 [(false,473908),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,473907),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,473905),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,473904),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,473904),(true,1)],
  .long1 (Pop.part 1 [(false,473904),(true,1)]) 63 none,
  .two (Frame.part [(false,473903),(true,1)]) 66 none
]
theorem reach10 : Reach (cfg c10) (cfg c11) :=
  replaySound acts10 c10 c11 rfl

def c12 : Words := ([],[(false,1),(true,1895527)])
def acts11 : List Act := [
  .near3 (Frame.part [(true,67),(false,473903),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,473903),(true,1)],
  .long1 (Pop.part 68 [(false,473903),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,473902),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,473881),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,473880),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,473880),(true,1)],
  .long1 (Pop.part 1 [(false,473880),(true,1)]) 367 none,
  .two (Frame.part [(false,473879),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,473879),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,473879),(true,1)],
  .long1 (Pop.part 372 [(false,473879),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,473878),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,473755),(true,1)] [(true,11)],
  .repeatEnd 473754 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 1895523 none
]
theorem reach11 : Reach (cfg c11) (cfg c12) :=
  replaySound acts11 c11 c12 rfl

def c13 : Words := ([(false,13479322),(true,1)],[(true,11)])
def acts12 : List Act := [
  .two Frame.root 1895526 none,
  .near3 (Frame.part [(true,1895527)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,1895528)],
  .long1 (Pop.part 1895528 []) 7 none,
  .large Pop.root [(false,1895525),(true,11)],
  .repeatRoot 631841 4 [(false,2),(true,11)],
  .short2 Frame.root 2527368 [(true,10)],
  .repeatEnd 2527369 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 10109487 none,
  .two Frame.root 10109490 none,
  .near3 (Frame.part [(true,10109491)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,10109492)],
  .long1 (Pop.part 10109492 []) 7 none,
  .large Pop.root [(false,10109489),(true,11)],
  .repeatRoot 3369829 4 [(false,2),(true,11)],
  .short2 Frame.root 13479320 [(true,10)]
]
theorem reach12 : Reach (cfg c12) (cfg c13) :=
  replaySound acts12 c12 c13 rfl

def c14 : Words := ([(false,14),(true,1),(false,71889728),(true,1)],[(true,11)])
def acts13 : List Act := [
  .repeatEnd 13479321 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 53917295 none,
  .two Frame.root 53917298 none,
  .near3 (Frame.part [(true,53917299)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,53917300)],
  .long1 (Pop.part 53917300 []) 7 none,
  .large Pop.root [(false,53917297),(true,11)],
  .repeatRoot 17972432 4 [(false,1),(true,11)],
  .short1 Frame.root 71889732 [(true,9)],
  .two (Frame.part [(false,71889732),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,71889732),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,71889732),(true,1)],
  .long1 (Pop.part 11 [(false,71889732),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,71889731),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,71889729),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,71889728),(true,1)]) 12 [(true,10)]
]
theorem reach13 : Reach (cfg c13) (cfg c14) :=
  replaySound acts13 c13 c14 rfl

def c15 : Words := ([(false,71889702),(true,1)],[(true,4),(false,369),(true,11)])
def acts14 : List Act := [
  .repeatEnd 13 11 [(false,1),(true,1),(false,71889728),(true,1)],
  .long1 (Pop.part 1 [(false,71889728),(true,1)]) 63 none,
  .two (Frame.part [(false,71889727),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,71889727),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,71889727),(true,1)],
  .long1 (Pop.part 68 [(false,71889727),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,71889726),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,71889705),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,71889704),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,71889704),(true,1)],
  .long1 (Pop.part 1 [(false,71889704),(true,1)]) 367 none,
  .two (Frame.part [(false,71889703),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,71889703),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,71889703),(true,1)],
  .long1 (Pop.part 372 [(false,71889703),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,71889702),(true,1)]) [(false,369),(true,11)]
]
theorem reach14 : Reach (cfg c14) (cfg c15) :=
  replaySound acts14 c14 c15 rfl

def c16 : Words := ([(false,383411761),(true,1)],[(true,12),(false,2),(true,11)])
def acts15 : List Act := [
  .repeatFinite 123 4 [(false,71889579),(true,1)] [(true,11)],
  .repeatEnd 71889578 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 287558819 none,
  .two Frame.root 287558822 none,
  .near3 (Frame.part [(true,287558823)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,287558824)],
  .long1 (Pop.part 287558824 []) 7 none,
  .large Pop.root [(false,287558821),(true,11)],
  .repeatRoot 95852940 4 [(false,1),(true,11)],
  .short1 Frame.root 383411764 [(true,9)],
  .two (Frame.part [(false,383411764),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,383411764),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,383411764),(true,1)],
  .long1 (Pop.part 11 [(false,383411764),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,383411763),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,383411761),(true,1)] [(false,2),(true,11)]
]
theorem reach15 : Reach (cfg c15) (cfg c16) :=
  replaySound acts15 c15 c16 rfl

def c17 : Words := ([(false,383411735),(true,1)],[(false,372),(true,11)])
def acts16 : List Act := [
  .short2 (Frame.part [(false,383411760),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,383411760),(true,1)],
  .long1 (Pop.part 1 [(false,383411760),(true,1)]) 63 none,
  .two (Frame.part [(false,383411759),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,383411759),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,383411759),(true,1)],
  .long1 (Pop.part 68 [(false,383411759),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,383411758),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,383411737),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,383411736),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,383411736),(true,1)],
  .long1 (Pop.part 1 [(false,383411736),(true,1)]) 367 none,
  .two (Frame.part [(false,383411735),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,383411735),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,383411735),(true,1)],
  .long1 (Pop.part 372 [(false,383411735),(true,1)]) 7 none
]
theorem reach16 : Reach (cfg c16) (cfg c17) :=
  replaySound acts16 c16 c17 rfl

def c18 : Words := ([(false,1),(true,8179450420)],[(true,7)])
def acts17 : List Act := [
  .large (Pop.part 0 [(false,383411734),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,383411611),(true,1)] [(true,11)],
  .repeatEnd 383411610 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 1533646947 none,
  .two Frame.root 1533646950 none,
  .near3 (Frame.part [(true,1533646951)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,1533646952)],
  .long1 (Pop.part 1533646952 []) 7 none,
  .large Pop.root [(false,1533646949),(true,11)],
  .repeatRoot 511215649 4 [(false,2),(true,11)],
  .short2 Frame.root 2044862600 [(true,10)],
  .repeatEnd 2044862601 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 8179450415 none,
  .two Frame.root 8179450418 none,
  .near3 (Frame.part [(true,8179450419)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,8179450420)]
]
theorem reach17 : Reach (cfg c17) (cfg c18) :=
  replaySound acts17 c17 c18 rfl

def c19 : Words := ([(false,1),(true,68),(false,10905933887),(true,1)],[(true,7)])
def acts18 : List Act := [
  .long1 (Pop.part 8179450420 []) 7 none,
  .large Pop.root [(false,8179450417),(true,11)],
  .repeatRoot 2726483472 4 [(false,1),(true,11)],
  .short1 Frame.root 10905933892 [(true,9)],
  .two (Frame.part [(false,10905933892),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,10905933892),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,10905933892),(true,1)],
  .long1 (Pop.part 11 [(false,10905933892),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,10905933891),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,10905933889),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,10905933888),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,10905933888),(true,1)],
  .long1 (Pop.part 1 [(false,10905933888),(true,1)]) 63 none,
  .two (Frame.part [(false,10905933887),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,10905933887),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,10905933887),(true,1)]
]
theorem reach18 : Reach (cfg c18) (cfg c19) :=
  replaySound acts18 c18 c19 rfl

def c20 : Words := ([(false,2),(true,43623735464)],[(true,3)])
def acts19 : List Act := [
  .long1 (Pop.part 68 [(false,10905933887),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,10905933886),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,10905933865),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,10905933864),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,10905933864),(true,1)],
  .long1 (Pop.part 1 [(false,10905933864),(true,1)]) 367 none,
  .two (Frame.part [(false,10905933863),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,10905933863),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,10905933863),(true,1)],
  .long1 (Pop.part 372 [(false,10905933863),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,10905933862),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,10905933739),(true,1)] [(true,11)],
  .repeatEnd 10905933738 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 43623735459 none,
  .two Frame.root 43623735462 none,
  .near3 (Frame.part [(true,43623735463)]) [(true,2)]
]
theorem reach19 : Reach (cfg c19) (cfg c20) :=
  replaySound acts19 c19 c20 rfl

def c21 : Words := ([],[(false,1),(true,1240852919923)])
def acts20 : List Act := [
  .repeatEnd 1 3 [(false,1),(true,43623735464)],
  .long1 (Pop.part 43623735464 []) 7 none,
  .large Pop.root [(false,43623735461),(true,11)],
  .repeatRoot 14541245153 4 [(false,2),(true,11)],
  .short2 Frame.root 58164980616 [(true,10)],
  .repeatEnd 58164980617 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 232659922479 none,
  .two Frame.root 232659922482 none,
  .near3 (Frame.part [(true,232659922483)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,232659922484)],
  .long1 (Pop.part 232659922484 []) 7 none,
  .large Pop.root [(false,232659922481),(true,11)],
  .repeatRoot 77553307493 4 [(false,2),(true,11)],
  .short2 Frame.root 310213229976 [(true,10)],
  .repeatEnd 310213229977 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 1240852919919 none
]
theorem reach20 : Reach (cfg c20) (cfg c21) :=
  replaySound acts20 c20 c21 rfl

def c22 : Words := ([(false,8823842986138),(true,1)],[(true,11)])
def acts21 : List Act := [
  .two Frame.root 1240852919922 none,
  .near3 (Frame.part [(true,1240852919923)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,1240852919924)],
  .long1 (Pop.part 1240852919924 []) 7 none,
  .large Pop.root [(false,1240852919921),(true,11)],
  .repeatRoot 413617639973 4 [(false,2),(true,11)],
  .short2 Frame.root 1654470559896 [(true,10)],
  .repeatEnd 1654470559897 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 6617882239599 none,
  .two Frame.root 6617882239602 none,
  .near3 (Frame.part [(true,6617882239603)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,6617882239604)],
  .long1 (Pop.part 6617882239604 []) 7 none,
  .large Pop.root [(false,6617882239601),(true,11)],
  .repeatRoot 2205960746533 4 [(false,2),(true,11)],
  .short2 Frame.root 8823842986136 [(true,10)]
]
theorem reach21 : Reach (cfg c21) (cfg c22) :=
  replaySound acts21 c21 c22 rfl

def c23 : Words := ([(false,14),(true,1),(false,47060495926080),(true,1)],[(true,11)])
def acts22 : List Act := [
  .repeatEnd 8823842986137 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 35295371944559 none,
  .two Frame.root 35295371944562 none,
  .near3 (Frame.part [(true,35295371944563)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,35295371944564)],
  .long1 (Pop.part 35295371944564 []) 7 none,
  .large Pop.root [(false,35295371944561),(true,11)],
  .repeatRoot 11765123981520 4 [(false,1),(true,11)],
  .short1 Frame.root 47060495926084 [(true,9)],
  .two (Frame.part [(false,47060495926084),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,47060495926084),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,47060495926084),(true,1)],
  .long1 (Pop.part 11 [(false,47060495926084),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,47060495926083),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,47060495926081),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,47060495926080),(true,1)]) 12 [(true,10)]
]
theorem reach22 : Reach (cfg c22) (cfg c23) :=
  replaySound acts22 c22 c23 rfl

def c24 : Words := ([(false,47060495926054),(true,1)],[(true,4),(false,369),(true,11)])
def acts23 : List Act := [
  .repeatEnd 13 11 [(false,1),(true,1),(false,47060495926080),(true,1)],
  .long1 (Pop.part 1 [(false,47060495926080),(true,1)]) 63 none,
  .two (Frame.part [(false,47060495926079),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,47060495926079),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,47060495926079),(true,1)],
  .long1 (Pop.part 68 [(false,47060495926079),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,47060495926078),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,47060495926057),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,47060495926056),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,47060495926056),(true,1)],
  .long1 (Pop.part 1 [(false,47060495926056),(true,1)]) 367 none,
  .two (Frame.part [(false,47060495926055),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,47060495926055),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,47060495926055),(true,1)],
  .long1 (Pop.part 372 [(false,47060495926055),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,47060495926054),(true,1)]) [(false,369),(true,11)]
]
theorem reach23 : Reach (cfg c23) (cfg c24) :=
  replaySound acts23 c23 c24 rfl

def c25 : Words := ([],[(false,1003957246422580),(true,11)])
def acts24 : List Act := [
  .repeatFinite 123 4 [(false,47060495925931),(true,1)] [(true,11)],
  .repeatEnd 47060495925930 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 188241983704227 none,
  .two Frame.root 188241983704230 none,
  .near3 (Frame.part [(true,188241983704231)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,188241983704232)],
  .long1 (Pop.part 188241983704232 []) 7 none,
  .large Pop.root [(false,188241983704229),(true,11)],
  .repeatRoot 62747327901409 4 [(false,2),(true,11)],
  .short2 Frame.root 250989311605640 [(true,10)],
  .repeatEnd 250989311605641 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 1003957246422575 none,
  .two Frame.root 1003957246422578 none,
  .near3 (Frame.part [(true,1003957246422579)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,1003957246422580)],
  .long1 (Pop.part 1003957246422580 []) 7 none
]
theorem reach24 : Reach (cfg c24) (cfg c25) :=
  replaySound acts24 c24 c25 rfl

def c26 : Words := ([(false,1338609661896767),(true,1)],[(false,68),(true,11)])
def acts25 : List Act := [
  .large Pop.root [(false,1003957246422577),(true,11)],
  .repeatRoot 334652415474192 4 [(false,1),(true,11)],
  .short1 Frame.root 1338609661896772 [(true,9)],
  .two (Frame.part [(false,1338609661896772),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,1338609661896772),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,1338609661896772),(true,1)],
  .long1 (Pop.part 11 [(false,1338609661896772),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,1338609661896771),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,1338609661896769),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,1338609661896768),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,1338609661896768),(true,1)],
  .long1 (Pop.part 1 [(false,1338609661896768),(true,1)]) 63 none,
  .two (Frame.part [(false,1338609661896767),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,1338609661896767),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,1338609661896767),(true,1)],
  .long1 (Pop.part 68 [(false,1338609661896767),(true,1)]) 7 none
]
theorem reach25 : Reach (cfg c25) (cfg c26) :=
  replaySound acts25 c25 c26 rfl

def c27 : Words := ([(false,1),(true,5354438647586984)],[(true,7)])
def acts26 : List Act := [
  .large (Pop.part 0 [(false,1338609661896766),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,1338609661896745),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,1338609661896744),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,1338609661896744),(true,1)],
  .long1 (Pop.part 1 [(false,1338609661896744),(true,1)]) 367 none,
  .two (Frame.part [(false,1338609661896743),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,1338609661896743),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,1338609661896743),(true,1)],
  .long1 (Pop.part 372 [(false,1338609661896743),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,1338609661896742),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,1338609661896619),(true,1)] [(true,11)],
  .repeatEnd 1338609661896618 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 5354438647586979 none,
  .two Frame.root 5354438647586982 none,
  .near3 (Frame.part [(true,5354438647586983)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,5354438647586984)]
]
theorem reach26 : Reach (cfg c26) (cfg c27) :=
  replaySound acts26 c26 c27 rfl

def c28 : Words := ([(false,1),(true,11),(false,38076008160618564),(true,1)],[(true,7)])
def acts27 : List Act := [
  .long1 (Pop.part 5354438647586984 []) 7 none,
  .large Pop.root [(false,5354438647586981),(true,11)],
  .repeatRoot 1784812882528993 4 [(false,2),(true,11)],
  .short2 Frame.root 7139251530115976 [(true,10)],
  .repeatEnd 7139251530115977 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 28557006120463919 none,
  .two Frame.root 28557006120463922 none,
  .near3 (Frame.part [(true,28557006120463923)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,28557006120463924)],
  .long1 (Pop.part 28557006120463924 []) 7 none,
  .large Pop.root [(false,28557006120463921),(true,11)],
  .repeatRoot 9519002040154640 4 [(false,1),(true,11)],
  .short1 Frame.root 38076008160618564 [(true,9)],
  .two (Frame.part [(false,38076008160618564),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,38076008160618564),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,38076008160618564),(true,1)]
]
theorem reach27 : Reach (cfg c27) (cfg c28) :=
  replaySound acts27 c27 c28 rfl

def c29 : Words := ([(false,1),(true,371),(false,38076008160618535),(true,1)],[(false,2),(true,3)])
def acts28 : List Act := [
  .long1 (Pop.part 11 [(false,38076008160618564),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,38076008160618563),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,38076008160618561),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,38076008160618560),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,38076008160618560),(true,1)],
  .long1 (Pop.part 1 [(false,38076008160618560),(true,1)]) 63 none,
  .two (Frame.part [(false,38076008160618559),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,38076008160618559),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,38076008160618559),(true,1)],
  .long1 (Pop.part 68 [(false,38076008160618559),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,38076008160618558),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,38076008160618537),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,38076008160618536),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,38076008160618536),(true,1)],
  .long1 (Pop.part 1 [(false,38076008160618536),(true,1)]) 367 none,
  .two (Frame.part [(false,38076008160618535),(true,1)]) 370 none
]
theorem reach28 : Reach (cfg c28) (cfg c29) :=
  replaySound acts28 c28 c29 rfl

def c30 : Words := ([(false,2),(true,11),(false,203072043523298868),(true,1)],[(true,3)])
def acts29 : List Act := [
  .near3 (Frame.part [(true,371),(false,38076008160618535),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,38076008160618535),(true,1)],
  .long1 (Pop.part 372 [(false,38076008160618535),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,38076008160618534),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,38076008160618411),(true,1)] [(true,11)],
  .repeatEnd 38076008160618410 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 152304032642474147 none,
  .two Frame.root 152304032642474150 none,
  .near3 (Frame.part [(true,152304032642474151)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,152304032642474152)],
  .long1 (Pop.part 152304032642474152 []) 7 none,
  .large Pop.root [(false,152304032642474149),(true,11)],
  .repeatRoot 50768010880824716 4 [(false,1),(true,11)],
  .short1 Frame.root 203072043523298868 [(true,9)],
  .two (Frame.part [(false,203072043523298868),(true,1)]) 9 none,
  .near3 (Frame.part [(true,10),(false,203072043523298868),(true,1)]) [(true,2)]
]
theorem reach29 : Reach (cfg c29) (cfg c30) :=
  replaySound acts29 c29 c30 rfl

def c31 : Words := ([(false,203072043523298840),(true,1)],[(false,1),(true,371)])
def acts30 : List Act := [
  .repeatEnd 1 3 [(false,1),(true,11),(false,203072043523298868),(true,1)],
  .long1 (Pop.part 11 [(false,203072043523298868),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,203072043523298867),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,203072043523298865),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,203072043523298864),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,203072043523298864),(true,1)],
  .long1 (Pop.part 1 [(false,203072043523298864),(true,1)]) 63 none,
  .two (Frame.part [(false,203072043523298863),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,203072043523298863),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,203072043523298863),(true,1)],
  .long1 (Pop.part 68 [(false,203072043523298863),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,203072043523298862),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,203072043523298841),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,203072043523298840),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,203072043523298840),(true,1)],
  .long1 (Pop.part 1 [(false,203072043523298840),(true,1)]) 367 none
]
theorem reach30 : Reach (cfg c30) (cfg c31) :=
  replaySound acts30 c30 c31 rfl

def c32 : Words := ([(false,1),(true,10),(false,1083050898790927156),(true,1)],[(false,2),(true,3)])
def acts31 : List Act := [
  .two (Frame.part [(false,203072043523298839),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,203072043523298839),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,203072043523298839),(true,1)],
  .long1 (Pop.part 372 [(false,203072043523298839),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,203072043523298838),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,203072043523298715),(true,1)] [(true,11)],
  .repeatEnd 203072043523298714 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 812288174093195363 none,
  .two Frame.root 812288174093195366 none,
  .near3 (Frame.part [(true,812288174093195367)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,812288174093195368)],
  .long1 (Pop.part 812288174093195368 []) 7 none,
  .large Pop.root [(false,812288174093195365),(true,11)],
  .repeatRoot 270762724697731788 4 [(false,1),(true,11)],
  .short1 Frame.root 1083050898790927156 [(true,9)],
  .two (Frame.part [(false,1083050898790927156),(true,1)]) 9 none
]
theorem reach31 : Reach (cfg c31) (cfg c32) :=
  replaySound acts31 c31 c32 rfl

def c33 : Words := ([(false,1),(true,1),(false,1083050898790927128),(true,1)],[(true,367)])
def acts32 : List Act := [
  .near3 (Frame.part [(true,10),(false,1083050898790927156),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,11),(false,1083050898790927156),(true,1)],
  .long1 (Pop.part 11 [(false,1083050898790927156),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,1083050898790927155),(true,1)]) [(false,8),(true,11)],
  .repeatFinite 2 4 [(false,1083050898790927153),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,1083050898790927152),(true,1)]) 12 [(true,10)],
  .repeatEnd 13 11 [(false,1),(true,1),(false,1083050898790927152),(true,1)],
  .long1 (Pop.part 1 [(false,1083050898790927152),(true,1)]) 63 none,
  .two (Frame.part [(false,1083050898790927151),(true,1)]) 66 none,
  .near3 (Frame.part [(true,67),(false,1083050898790927151),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,68),(false,1083050898790927151),(true,1)],
  .long1 (Pop.part 68 [(false,1083050898790927151),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,1083050898790927150),(true,1)]) [(false,65),(true,11)],
  .repeatFinite 21 4 [(false,1083050898790927129),(true,1)] [(false,2),(true,11)],
  .short2 (Frame.part [(false,1083050898790927128),(true,1)]) 88 [(true,10)],
  .repeatEnd 89 11 [(false,1),(true,1),(false,1083050898790927128),(true,1)]
]
theorem reach32 : Reach (cfg c32) (cfg c33) :=
  replaySound acts32 c32 c33 rfl

def c34 : Words := ([(false,5776271460218278026),(true,1)],[(true,11)])
def acts33 : List Act := [
  .long1 (Pop.part 1 [(false,1083050898790927128),(true,1)]) 367 none,
  .two (Frame.part [(false,1083050898790927127),(true,1)]) 370 none,
  .near3 (Frame.part [(true,371),(false,1083050898790927127),(true,1)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,372),(false,1083050898790927127),(true,1)],
  .long1 (Pop.part 372 [(false,1083050898790927127),(true,1)]) 7 none,
  .large (Pop.part 0 [(false,1083050898790927126),(true,1)]) [(false,369),(true,11)],
  .repeatFinite 123 4 [(false,1083050898790927003),(true,1)] [(true,11)],
  .repeatEnd 1083050898790927002 507 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 4332203595163708515 none,
  .two Frame.root 4332203595163708518 none,
  .near3 (Frame.part [(true,4332203595163708519)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,4332203595163708520)],
  .long1 (Pop.part 4332203595163708520 []) 7 none,
  .large Pop.root [(false,4332203595163708517),(true,11)],
  .repeatRoot 1444067865054569505 4 [(false,2),(true,11)],
  .short2 Frame.root 5776271460218278024 [(true,10)]
]
theorem reach33 : Reach (cfg c33) (cfg c34) :=
  replaySound acts33 c33 c34 rfl

def c35 : Words := ([],[(true,30806781121164149499)])
def acts34 : List Act := [
  .repeatEnd 5776271460218278025 11 [(false,1),(true,1)],
  .long1 (Pop.part 1 []) 23105085840873112111 none,
  .two Frame.root 23105085840873112114 none,
  .near3 (Frame.part [(true,23105085840873112115)]) [(true,2)],
  .repeatEnd 1 3 [(false,1),(true,23105085840873112116)],
  .long1 (Pop.part 23105085840873112116 []) 7 none,
  .large Pop.root [(false,23105085840873112113),(true,11)],
  .repeatRoot 7701695280291037371 4 [(true,11)]
]
theorem reach34 : Reach (cfg c34) (cfg c35) :=
  replaySound acts34 c34 c35 rfl

theorem rootReach : Reach ⟨0,[],[]⟩ (E [] (T 30806781121164149499)) := by
  have h0 : Reach ⟨0,[],[]⟩ (cfg c0) := ofRun entry7
  have h1 := reachTrans h0 reach0
  have h2 := reachTrans h1 reach1
  have h3 := reachTrans h2 reach2
  have h4 := reachTrans h3 reach3
  have h5 := reachTrans h4 reach4
  have h6 := reachTrans h5 reach5
  have h7 := reachTrans h6 reach6
  have h8 := reachTrans h7 reach7
  have h9 := reachTrans h8 reach8
  have h10 := reachTrans h9 reach9
  have h11 := reachTrans h10 reach10
  have h12 := reachTrans h11 reach11
  have h13 := reachTrans h12 reach12
  have h14 := reachTrans h13 reach13
  have h15 := reachTrans h14 reach14
  have h16 := reachTrans h15 reach15
  have h17 := reachTrans h16 reach16
  have h18 := reachTrans h17 reach17
  have h19 := reachTrans h18 reach18
  have h20 := reachTrans h19 reach19
  have h21 := reachTrans h20 reach20
  have h22 := reachTrans h21 reach21
  have h23 := reachTrans h22 reach22
  have h24 := reachTrans h23 reach23
  have h25 := reachTrans h24 reach24
  have h26 := reachTrans h25 reach25
  have h27 := reachTrans h26 reach26
  have h28 := reachTrans h27 reach27
  have h29 := reachTrans h28 reach28
  have h30 := reachTrans h29 reach29
  have h31 := reachTrans h30 reach30
  have h32 := reachTrans h31 reach31
  have h33 := reachTrans h32 reach32
  have h34 := reachTrans h33 reach33
  have h35 := reachTrans h34 reach34
  have he : cfg c35 = E [] (T 30806781121164149499) := by
    change E [] (T 30806781121164149499 ++ []) = _
    rw [List.append_nil]
  rw [he] at h35
  exact h35

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  neverFromRoot 30806781121164149499 rootReach m hm

#print axioms rootReach
#print axioms never
end BB6.Agent4Raw56.LE24475
