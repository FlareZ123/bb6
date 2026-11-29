import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0120
def tree : Cut := .split 13 (3,true) (byCutMove [
.closed (.cycle 0 14 true (0)),
.closed (.cycle 1 13 true (1)),
.closed (.cycle 2 12 true (2)),
.closed (.cycle 3 11 true (3)),
.closed (.cycle 27 16 false (1)),
.closed (.cycle 25 5 false (1)),
.closed (.cycle 0 14 true (0)),
.closed (.cycle 1 13 true (1)),
.closed (.cycle 2 12 true (2)),
.closed (.cycle 3 11 true (3)),
.closed (.cycle 11 10 true (3)),
.closed (.cycle 11 9 true (3)),
.closed (.cycle 23 12 false (1)),
.split 15 (2,true) (byCutMove [
.closed (.last 16 (0,true)),
.closed (.cycle 25 7 false (1)),
.closed (.cycle 2 16 true (2)),
.closed (.cycle 23 12 false (1)),
.closed (.cycle 23 12 false (1)),
.closed (.last 17 (0,true)),
.closed (.cycle 0 16 true (0)),
.closed (.cycle 1 15 true (1)),
.closed (.cycle 2 14 true (2)),
.closed (.cycle 3 13 true (3)),
.closed (.cycle 11 12 true (3)),
.closed (.cycle 35 13 false (3)),
.closed (.last 16 (0,true)),
.closed (.cycle 25 7 false (1)),
.closed (.cycle 23 5 false (1)),
.closed (.cycle 23 12 false (1)),
.closed (.cycle 23 12 false (1)),
.closed (.last 17 (0,true)),
.closed (.cycle 0 16 true (0)),
.closed (.cycle 1 15 true (1)),
.closed (.cycle 2 14 true (2)),
.closed (.cycle 3 13 true (3)),
.closed (.cycle 39 18 false (3)),
.closed (.cycle 28 9 false (2))]),
.closed (.cycle 12 2 true (4)),
.closed (.cycle 1 15 true (1)),
.closed (.cycle 25 14 false (1)),
.closed (.cycle 25 5 false (1)),
.closed (.cycle 0 14 true (0)),
.closed (.cycle 1 13 true (1)),
.closed (.cycle 2 12 true (2)),
.closed (.cycle 3 11 true (3)),
.closed (.cycle 39 20 false (3)),
.closed (.cycle 11 5 true (3))])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 18, 13, 24, 17, 24, 21, 4, 18, 2] 6 10 (⟨⟨4,25,1⟩,(4)⟩ : H) tree = true := by
  decide
end Raw132RFLELATree0120
end BB6.Agent20Raw132RFLELA
