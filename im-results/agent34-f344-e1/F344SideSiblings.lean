import F344RootedGraftExtension

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent34F344SideSiblings

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent31FourHoleFrontier
open BB6.Agent31FourHoleRoster
open BB6.Agent45Raw0FARPaths
open BB6.Agent47RootZero
open BB6.Agent39F344RootedGraft
open BB6.Agent50F344GraftExtension
open BB6.Agent50TNFPilot

/-! Sixteen disjoint new side-cycle closures along the authentic Raw0 path.
Each witness is checked on the actual partial table, so all completions
have the same infinitely iterable translated retained half-line. -/

def c0_0LB : Move := ⟨false, false, 1⟩

def c0_0LB_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p1 3 c0_0LB) 6 :=
  closeByWitness f344_path1 3 c0_0LB f344_run3 f344_hole3
    (.side 0 5 false 1) (by decide +kernel)

theorem c0_0LB_bound : ∀ m, compatible (stepAt f344_p1 3 c0_0LB) m →
    WeightedBound 7014 m := c0_0LB_certificate.sound

def c0_0RA : Move := ⟨false, true, 0⟩

def c0_0RA_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p1 3 c0_0RA) 6 :=
  closeByWitness f344_path1 3 c0_0RA f344_run3 f344_hole3
    (.side 0 4 true 0) (by decide +kernel)

theorem c0_0RA_bound : ∀ m, compatible (stepAt f344_p1 3 c0_0RA) m →
    WeightedBound 7014 m := c0_0RA_certificate.sound

def c0_0RB : Move := ⟨false, true, 1⟩

def c0_0RB_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p1 3 c0_0RB) 6 :=
  closeByWitness f344_path1 3 c0_0RB f344_run3 f344_hole3
    (.side 0 5 true 0) (by decide +kernel)

theorem c0_0RB_bound : ∀ m, compatible (stepAt f344_p1 3 c0_0RB) m →
    WeightedBound 7014 m := c0_0RB_certificate.sound

def c0_1LB : Move := ⟨true, false, 1⟩

def c0_1LB_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p1 3 c0_1LB) 6 :=
  closeByWitness f344_path1 3 c0_1LB f344_run3 f344_hole3
    (.side 0 5 false 1) (by decide +kernel)

theorem c0_1LB_bound : ∀ m, compatible (stepAt f344_p1 3 c0_1LB) m →
    WeightedBound 7014 m := c0_1LB_certificate.sound

def c0_1RA : Move := ⟨true, true, 0⟩

def c0_1RA_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p1 3 c0_1RA) 6 :=
  closeByWitness f344_path1 3 c0_1RA f344_run3 f344_hole3
    (.side 0 4 true 0) (by decide +kernel)

theorem c0_1RA_bound : ∀ m, compatible (stepAt f344_p1 3 c0_1RA) m →
    WeightedBound 7014 m := c0_1RA_certificate.sound

def c0_1RB : Move := ⟨true, true, 1⟩

def c0_1RB_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p1 3 c0_1RB) 6 :=
  closeByWitness f344_path1 3 c0_1RB f344_run3 f344_hole3
    (.side 1 3 true 0) (by decide +kernel)

theorem c0_1RB_bound : ∀ m, compatible (stepAt f344_p1 3 c0_1RB) m →
    WeightedBound 7014 m := c0_1RB_certificate.sound

def c0ClosedFor (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p1 3 actual) 6) :=
  if h : actual = c0_0LB then
    some (by subst actual; exact c0_0LB_certificate)
  else if h : actual = c0_0RA then
    some (by subst actual; exact c0_0RA_certificate)
  else if h : actual = c0_0RB then
    some (by subst actual; exact c0_0RB_certificate)
  else if h : actual = c0_1LB then
    some (by subst actual; exact c0_1LB_certificate)
  else if h : actual = c0_1RA then
    some (by subst actual; exact c0_1RA_certificate)
  else if h : actual = c0_1RB then
    some (by subst actual; exact c0_1RB_certificate)
  else f344_c0_closedFor actual

def d0_0LA : Move := ⟨false, false, 0⟩

def d0_0LA_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p2 4 d0_0LA) 6 :=
  closeByWitness f344_path2 4 d0_0LA f344_run4 f344_hole4
    (.side 0 5 false 1) (by decide +kernel)

theorem d0_0LA_bound : ∀ m, compatible (stepAt f344_p2 4 d0_0LA) m →
    WeightedBound 7014 m := d0_0LA_certificate.sound

def d0_0LB : Move := ⟨false, false, 1⟩

def d0_0LB_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p2 4 d0_0LB) 6 :=
  closeByWitness f344_path2 4 d0_0LB f344_run4 f344_hole4
    (.side 0 6 false 1) (by decide +kernel)

theorem d0_0LB_bound : ∀ m, compatible (stepAt f344_p2 4 d0_0LB) m →
    WeightedBound 7014 m := d0_0LB_certificate.sound

def d0_0RA : Move := ⟨false, true, 0⟩

def d0_0RA_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p2 4 d0_0RA) 6 :=
  closeByWitness f344_path2 4 d0_0RA f344_run4 f344_hole4
    (.side 2 3 true 0) (by decide +kernel)

theorem d0_0RA_bound : ∀ m, compatible (stepAt f344_p2 4 d0_0RA) m →
    WeightedBound 7014 m := d0_0RA_certificate.sound

def d0_1LB : Move := ⟨true, false, 1⟩

def d0_1LB_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p2 4 d0_1LB) 6 :=
  closeByWitness f344_path2 4 d0_1LB f344_run4 f344_hole4
    (.side 0 6 false 1) (by decide +kernel)

theorem d0_1LB_bound : ∀ m, compatible (stepAt f344_p2 4 d0_1LB) m →
    WeightedBound 7014 m := d0_1LB_certificate.sound

def d0_1RA : Move := ⟨true, true, 0⟩

def d0_1RA_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p2 4 d0_1RA) 6 :=
  closeByWitness f344_path2 4 d0_1RA f344_run4 f344_hole4
    (.side 2 3 true 0) (by decide +kernel)

theorem d0_1RA_bound : ∀ m, compatible (stepAt f344_p2 4 d0_1RA) m →
    WeightedBound 7014 m := d0_1RA_certificate.sound

def d0ClosedFor (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p2 4 actual) 6) :=
  if h : actual = d0_0LA then
    some (by subst actual; exact d0_0LA_certificate)
  else if h : actual = d0_0LB then
    some (by subst actual; exact d0_0LB_certificate)
  else if h : actual = d0_0RA then
    some (by subst actual; exact d0_0RA_certificate)
  else if h : actual = d0_1LB then
    some (by subst actual; exact d0_1LB_certificate)
  else if h : actual = d0_1RA then
    some (by subst actual; exact d0_1RA_certificate)
  else f344_d0_closedFor actual

def e0_0LA : Move := ⟨false, false, 0⟩

def e0_0LA_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p3 5 e0_0LA) 6 :=
  closeByWitness f344_path3 5 e0_0LA f344_run5 f344_hole5
    (.side 0 6 false 1) (by decide +kernel)

theorem e0_0LA_bound : ∀ m, compatible (stepAt f344_p3 5 e0_0LA) m →
    WeightedBound 7014 m := e0_0LA_certificate.sound

def e0_0LB : Move := ⟨false, false, 1⟩

def e0_0LB_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p3 5 e0_0LB) 6 :=
  closeByWitness f344_path3 5 e0_0LB f344_run5 f344_hole5
    (.side 0 7 false 1) (by decide +kernel)

theorem e0_0LB_bound : ∀ m, compatible (stepAt f344_p3 5 e0_0LB) m →
    WeightedBound 7014 m := e0_0LB_certificate.sound

def e0_1LB : Move := ⟨true, false, 1⟩

def e0_1LB_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p3 5 e0_1LB) 6 :=
  closeByWitness f344_path3 5 e0_1LB f344_run5 f344_hole5
    (.side 0 7 false 1) (by decide +kernel)

theorem e0_1LB_bound : ∀ m, compatible (stepAt f344_p3 5 e0_1LB) m →
    WeightedBound 7014 m := e0_1LB_certificate.sound

def e0ClosedFor (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p3 5 actual) 6) :=
  if h : actual = e0_0LA then
    some (by subst actual; exact e0_0LA_certificate)
  else if h : actual = e0_0LB then
    some (by subst actual; exact e0_0LB_certificate)
  else if h : actual = e0_1LB then
    some (by subst actual; exact e0_1LB_certificate)
  else f344_e0_closedFor actual

def f1_0LA : Move := ⟨false, false, 0⟩

def f1_0LA_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p4 6 f1_0LA) 6 :=
  closeByWitness f344_path4 6 f1_0LA f344_run6 f344_hole6
    (.side 2 5 false 1) (by decide +kernel)

theorem f1_0LA_bound : ∀ m, compatible (stepAt f344_p4 6 f1_0LA) m →
    WeightedBound 7014 m := f1_0LA_certificate.sound

def f1_0RA : Move := ⟨false, true, 0⟩

def f1_0RA_certificate : WeightedTNFCertificate 7014
    (stepAt f344_p4 6 f1_0RA) 6 :=
  closeByWitness f344_path4 6 f1_0RA f344_run6 f344_hole6
    (.side 2 5 true (-1)) (by decide +kernel)

theorem f1_0RA_bound : ∀ m, compatible (stepAt f344_p4 6 f1_0RA) m →
    WeightedBound 7014 m := f1_0RA_certificate.sound

def f1ClosedFor (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p4 6 actual) 6) :=
  if h : actual = f1_0LA then
    some (by subst actual; exact f1_0LA_certificate)
  else if h : actual = f1_0RA then
    some (by subst actual; exact f1_0RA_certificate)
  else none

#print axioms c0_0LB_bound
#print axioms c0_0RA_bound
#print axioms c0_0RB_bound
#print axioms c0_1LB_bound
#print axioms c0_1RA_bound
#print axioms c0_1RB_bound
#print axioms d0_0LA_bound
#print axioms d0_0LB_bound
#print axioms d0_0RA_bound
#print axioms d0_1LB_bound
#print axioms d0_1RA_bound
#print axioms e0_0LA_bound
#print axioms e0_0LB_bound
#print axioms e0_1LB_bound
#print axioms f1_0LA_bound
#print axioms f1_0RA_bound

end BB6.Agent34F344SideSiblings
