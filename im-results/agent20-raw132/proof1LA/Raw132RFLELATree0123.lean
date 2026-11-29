import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0123
def tree : Cut := .split 11 (2,true) (byCutMove [
.closed (.cycle 0 12 true (0)),
.closed (.cycle 1 11 true (1)),
.closed (.cycle 2 10 true (2)),
.closed (.cycle 3 9 true (3)),
.closed (.cycle 4 8 true (4)),
.closed (.cycle 31 7 false (1)),
.closed (.cycle 0 12 true (0)),
.closed (.cycle 1 11 true (1)),
.closed (.cycle 2 10 true (2)),
.closed (.cycle 3 9 true (3)),
.closed (.cycle 4 8 true (4)),
.closed (.cycle 6 7 true (4)),
.closed (.cycle 8 4 true (4)),
.closed (.cycle 37 9 false (1)),
.split 13 (3,true) (byCutMove [
.closed (.cycle 0 14 true (0)),
.closed (.cycle 1 13 true (1)),
.closed (.cycle 2 12 true (2)),
.closed (.cycle 3 11 true (3)),
.closed (.cycle 4 10 true (4)),
.closed (.cycle 39 9 false (1)),
.closed (.cycle 0 14 true (0)),
.closed (.cycle 1 13 true (1)),
.closed (.cycle 2 12 true (2)),
.closed (.cycle 3 11 true (3)),
.closed (.cycle 4 10 true (4)),
.closed (.cycle 6 9 true (4)),
.closed (.cycle 8 6 true (4)),
.closed (.cycle 27 5 false (1)),
.closed (.cycle 12 2 true (4)),
.closed (.cycle 2 14 true (2)),
.closed (.cycle 6 8 true (4)),
.closed (.cycle 39 9 false (1)),
.closed (.cycle 0 14 true (0)),
.closed (.cycle 1 13 true (1)),
.closed (.cycle 2 12 true (2)),
.closed (.cycle 3 11 true (3)),
.closed (.cycle 4 10 true (4)),
.closed (.cycle 10 5 true (4))]),
.closed (.cycle 2 12 true (2)),
.closed (.cycle 6 6 true (4)),
.closed (.cycle 31 7 false (1)),
.closed (.cycle 0 12 true (0)),
.closed (.cycle 1 11 true (1)),
.closed (.cycle 2 10 true (2)),
.closed (.cycle 3 9 true (3)),
.closed (.cycle 4 8 true (4)),
.closed (.cycle 10 3 true (4))])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 18, 13, 24, 17, 24, 21, 9, 18, 2] 6 10 (⟨⟨4,25,1⟩,(4)⟩ : H) tree = true := by
  decide
end Raw132RFLELATree0123
end BB6.Agent20Raw132RFLELA
