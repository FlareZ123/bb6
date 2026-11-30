import Box33SourceBridge
import Box33D18V22M2Language

namespace BB6.Agent13.Box33D18V22M2
open C9Pair
open Box33BinaryCounter (zeros)
open Box33D18V22M2Language (Path good padding)
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

inductive V where | m2 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | .m2,.A,false => some (right .B true c)
  | .m2,.A,true => some (left .C false c)
  | .m2,.B,false => some (left .C true c)
  | .m2,.B,true => some (right .E true c)
  | .m2,.C,false => some (left .A false c)
  | .m2,.C,true => some (left .D false c)
  | .m2,.D,false => some (right .E false c)
  | .m2,.D,true => some (left .C true c)
  | .m2,.E,false => some (right .F false c)
  | .m2,.E,true => none
  | .m2,.F,false => some (right .A true c)
  | .m2,.F,true => some (right .F true c)
def run (v : V) : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (step v c).bind (run v n)

theorem run_add (v : V) (m n : Nat) (c : Config) :
    run v (m+n) c = (run v m c).bind (run v n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [run]
    cases h : step v c <;> simp [ih]

def pre : List Bool → Stream → Stream
  | [],s => s
  | b::w,s => push b (pre w s)

def bits (w : List Bool) : Stream := pre w zeros

theorem pre_append (u v : List Bool) (s : Stream) :
    pre (u++v) s = pre u (pre v s) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [pre,ih]

theorem bits_pad (w : List Bool) : bits (w++padding) = bits w := by
  unfold bits
  rw [pre_append]
  have h : pre padding zeros = zeros := by simp [padding,pre,Box33BinaryCounter.zero_push]
  rw [h]

-- Each boundary history is represented as a list of completed excursions.
-- The intermediate streams are independent of the untouched exterior stream.
def atR (q : Q) (l w : Stream) : Config := ⟨q,l,w 0,pop w⟩
def atL (q : Q) (w r : Stream) : Config := ⟨q,pop w,w 0,r⟩

def RChain (x : V) : List (Q × Q) → Stream → Stream → Prop
  | [], w,z => w = z
  | (a,b)::ps,w,z =>
    ∃ mid n, 0 < n ∧
      (∀ l : Stream, run x n (atR a l w) = some ⟨b,pop l,l 0,mid⟩) ∧
      RChain x ps mid z

def LChain (x : V) : List (Q × Q) → Stream → Stream → Prop
  | [], w,z => w = z
  | (a,b)::ps,w,z =>
    ∃ mid n, 0 < n ∧
      (∀ r : Stream, run x n (atL a w r) = some ⟨b,mid,r 0,pop r⟩) ∧
      LChain x ps mid z

theorem join (x : V) {n m : Nat} {a b c : Config}
    (h : run x n a = some b) (k : run x m b = some c) :
    run x (n+m) a = some c := by rw [run_add,h,Option.bind_some,k]

def pairs : Nat → List (Q × Q)
  | 0 => []
  | 1 => [(.B,.C)]
  | 2 => [(.B,.C),(.F,.C),(.F,.C),(.F,.D),(.E,.A)]
  | 3 => [(.D,.E),(.A,.B),(.C,.F),(.D,.E)]
  | 4 => [(.F,.D),(.F,.D),(.F,.C),(.F,.C)]
  | 5 => [(.F,.C),(.A,.C),(.A,.D),(.F,.D)]
  | 6 => [(.A,.D),(.B,.C),(.A,.C)]
  | 7 => [(.D,.E)]
  | 8 => [(.F,.C)]
  | 9 => [(.E,.A)]
  | 10 => [(.F,.D)]
  | 11 => [(.A,.D)]
  | 12 => [(.A,.C)]
  | 13 => [(.E,.D)]
  | 14 => [(.F,.D),(.E,.A),(.B,.C)]
  | 15 => [(.F,.C),(.F,.C)]
  | 16 => [(.A,.D),(.F,.D)]
  | 17 => [(.B,.C),(.A,.C)]
  | _ => []

theorem edge_1_0_0 (x : V) (w z : Stream) (h : RChain x (pairs 0) w z) :
    RChain x (pairs 1) (push false w) (push true z) := by
  change RChain x [] w z at h
  change w = z at h
  subst z
  change RChain x [(.B,.C)] (push false w) (push true w)
  refine ⟨push true w, 1, by omega, ?_, rfl⟩
  · intro l
    exact (by cases x <;> rfl)

theorem edge_1_9_1 (x : V) (w z : Stream) (h : RChain x (pairs 9) w z) :
    RChain x (pairs 1) (push true w) (push false z) := by
  change RChain x [(.E,.A)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.B,.C)] (push true w) (push false s1)
  refine ⟨push false s1, 1+(n1+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .E (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.A,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))

theorem edge_1_13_1 (x : V) (w z : Stream) (h : RChain x (pairs 13) w z) :
    RChain x (pairs 1) (push true w) (push true z) := by
  change RChain x [(.E,.D)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.B,.C)] (push true w) (push true s1)
  refine ⟨push true s1, 1+(n1+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .E (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))

theorem edge_2_4_0 (x : V) (w z : Stream) (h : RChain x (pairs 4) w z) :
    RChain x (pairs 2) (push false w) (push false z) := by
  change RChain x [(.F,.D),(.F,.D),(.F,.C),(.F,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  rcases h with ⟨s2,n2,p2,e2,h⟩
  rcases h with ⟨s3,n3,p3,e3,h⟩
  rcases h with ⟨s4,n4,p4,e4,h⟩
  change s4 = z at h
  subst z
  change RChain x [(.B,.C),(.F,.C),(.F,.C),(.F,.D),(.E,.A)] (push false w) (push false s4)
  refine ⟨push true w, 1, by omega, ?_, push true s1, 1+(n1+(1)), by omega, ?_, push true s2, 1+(n2+(1)), by omega, ?_, push false s3, 1+(n3+(1)), by omega, ?_, push false s4, 1+(n4+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (by cases x <;> rfl)
  · intro l
    exact (join x (b := atR .F (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .F (push true l) s1) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s2⟩) (e2 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .F (push true l) s2) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s3⟩) (e3 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .F (push false l) s3) (by cases x <;> rfl) (join x (b := ⟨.C,l,false,s4⟩) (e4 (push false l)) (by cases x <;> rfl)))

theorem edge_4_5_1 (x : V) (w z : Stream) (h : RChain x (pairs 5) w z) :
    RChain x (pairs 4) (push true w) (push true z) := by
  change RChain x [(.F,.C),(.A,.C),(.A,.D),(.F,.D)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  rcases h with ⟨s2,n2,p2,e2,h⟩
  rcases h with ⟨s3,n3,p3,e3,h⟩
  rcases h with ⟨s4,n4,p4,e4,h⟩
  change s4 = z at h
  subst z
  change RChain x [(.F,.D),(.F,.D),(.F,.C),(.F,.C)] (push true w) (push true s4)
  refine ⟨push false s1, 1+(n1+(1)), by omega, ?_, push false s2, 1+(n2+(1)), by omega, ?_, push true s3, 1+(n3+(1)), by omega, ?_, push true s4, 1+(n4+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .F (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .A (push true l) s1) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s2⟩) (e2 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .A (push true l) s2) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s3⟩) (e3 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .F (push true l) s3) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s4⟩) (e4 (push true l)) (by cases x <;> rfl)))

theorem edge_5_6_0 (x : V) (w z : Stream) (h : RChain x (pairs 6) w z) :
    RChain x (pairs 5) (push false w) (push false z) := by
  change RChain x [(.A,.D),(.B,.C),(.A,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  rcases h with ⟨s2,n2,p2,e2,h⟩
  rcases h with ⟨s3,n3,p3,e3,h⟩
  change s3 = z at h
  subst z
  change RChain x [(.F,.C),(.A,.C),(.A,.D),(.F,.D)] (push false w) (push false s3)
  refine ⟨push true s1, 1+(n1+(1)), by omega, ?_, push false s1, 1, by omega, ?_, push false s2, 1+(n2+(1)), by omega, ?_, push false s3, 1+(n3+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .A (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (by cases x <;> rfl)
  · intro l
    exact (join x (b := atR .B (push true l) s1) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s2⟩) (e2 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .A (push true l) s2) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s3⟩) (e3 (push true l)) (by cases x <;> rfl)))

theorem edge_6_1_0 (x : V) (w z : Stream) (h : RChain x (pairs 1) w z) :
    RChain x (pairs 6) (push false w) (push false z) := by
  change RChain x [(.B,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.A,.D),(.B,.C),(.A,.C)] (push false w) (push false s1)
  refine ⟨push false s1, 1+(n1+(1)), by omega, ?_, push true s1, 1, by omega, ?_, push false s1, 1, by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .B (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (by cases x <;> rfl)
  · intro l
    exact (by cases x <;> rfl)

theorem edge_8_10_1 (x : V) (w z : Stream) (h : RChain x (pairs 10) w z) :
    RChain x (pairs 8) (push true w) (push true z) := by
  change RChain x [(.F,.D)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.F,.C)] (push true w) (push true s1)
  refine ⟨push true s1, 1+(n1+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .F (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))

theorem edge_8_11_0 (x : V) (w z : Stream) (h : RChain x (pairs 11) w z) :
    RChain x (pairs 8) (push false w) (push true z) := by
  change RChain x [(.A,.D)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.F,.C)] (push false w) (push true s1)
  refine ⟨push true s1, 1+(n1+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .A (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))

theorem edge_9_8_0 (x : V) (w z : Stream) (h : RChain x (pairs 8) w z) :
    RChain x (pairs 9) (push false w) (push false z) := by
  change RChain x [(.F,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.E,.A)] (push false w) (push false s1)
  refine ⟨push false s1, 1+(n1+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .F (push false l) w) (by cases x <;> rfl) (join x (b := ⟨.C,l,false,s1⟩) (e1 (push false l)) (by cases x <;> rfl)))

theorem edge_10_8_1 (x : V) (w z : Stream) (h : RChain x (pairs 8) w z) :
    RChain x (pairs 10) (push true w) (push false z) := by
  change RChain x [(.F,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.F,.D)] (push true w) (push false s1)
  refine ⟨push false s1, 1+(n1+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .F (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))

theorem edge_10_12_0 (x : V) (w z : Stream) (h : RChain x (pairs 12) w z) :
    RChain x (pairs 10) (push false w) (push false z) := by
  change RChain x [(.A,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.F,.D)] (push false w) (push false s1)
  refine ⟨push false s1, 1+(n1+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .A (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))

theorem edge_11_1_0 (x : V) (w z : Stream) (h : RChain x (pairs 1) w z) :
    RChain x (pairs 11) (push false w) (push false z) := by
  change RChain x [(.B,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.A,.D)] (push false w) (push false s1)
  refine ⟨push false s1, 1+(n1+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .B (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))

theorem edge_12_0_1 (x : V) (w z : Stream) (h : RChain x (pairs 0) w z) :
    RChain x (pairs 12) (push true w) (push false z) := by
  change RChain x [] w z at h
  change w = z at h
  subst z
  change RChain x [(.A,.C)] (push true w) (push false w)
  refine ⟨push false w, 1, by omega, ?_, rfl⟩
  · intro l
    exact (by cases x <;> rfl)

theorem edge_13_14_0 (x : V) (w z : Stream) (h : RChain x (pairs 14) w z) :
    RChain x (pairs 13) (push false w) (push false z) := by
  change RChain x [(.F,.D),(.E,.A),(.B,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  rcases h with ⟨s2,n2,p2,e2,h⟩
  rcases h with ⟨s3,n3,p3,e3,h⟩
  change s3 = z at h
  subst z
  change RChain x [(.E,.D)] (push false w) (push false s3)
  refine ⟨push false s3, 1+(n1+(1+(n2+(1+(n3+(1)))))), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .F (push false l) w) (by cases x <;> rfl) (join x (b := ⟨.D,l,false,s1⟩) (e1 (push false l)) (join x (b := atR .E (push false l) s1) (by cases x <;> rfl) (join x (b := ⟨.A,l,false,s2⟩) (e2 (push false l)) (join x (b := atR .B (push true l) s2) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s3⟩) (e3 (push true l)) (by cases x <;> rfl)))))))

theorem edge_14_15_1 (x : V) (w z : Stream) (h : RChain x (pairs 15) w z) :
    RChain x (pairs 14) (push true w) (push true z) := by
  change RChain x [(.F,.C),(.F,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  rcases h with ⟨s2,n2,p2,e2,h⟩
  change s2 = z at h
  subst z
  change RChain x [(.F,.D),(.E,.A),(.B,.C)] (push true w) (push true s2)
  refine ⟨push false s1, 1+(n1+(1)), by omega, ?_, push false s2, 1+(n2+(1)), by omega, ?_, push true s2, 1, by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .F (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .F (push false l) s1) (by cases x <;> rfl) (join x (b := ⟨.C,l,false,s2⟩) (e2 (push false l)) (by cases x <;> rfl)))
  · intro l
    exact (by cases x <;> rfl)

theorem edge_15_16_0 (x : V) (w z : Stream) (h : RChain x (pairs 16) w z) :
    RChain x (pairs 15) (push false w) (push true z) := by
  change RChain x [(.A,.D),(.F,.D)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  rcases h with ⟨s2,n2,p2,e2,h⟩
  change s2 = z at h
  subst z
  change RChain x [(.F,.C),(.F,.C)] (push false w) (push true s2)
  refine ⟨push true s1, 1+(n1+(1)), by omega, ?_, push true s2, 1+(n2+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .A (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .F (push true l) s1) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s2⟩) (e2 (push true l)) (by cases x <;> rfl)))

theorem edge_16_17_0 (x : V) (w z : Stream) (h : RChain x (pairs 17) w z) :
    RChain x (pairs 16) (push false w) (push false z) := by
  change RChain x [(.B,.C),(.A,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  rcases h with ⟨s2,n2,p2,e2,h⟩
  change s2 = z at h
  subst z
  change RChain x [(.A,.D),(.F,.D)] (push false w) (push false s2)
  refine ⟨push false s1, 1+(n1+(1)), by omega, ?_, push false s2, 1+(n2+(1)), by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .B (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (join x (b := atR .A (push true l) s1) (by cases x <;> rfl) (join x (b := ⟨.C,l,true,s2⟩) (e2 (push true l)) (by cases x <;> rfl)))

theorem edge_17_0_0 (x : V) (w z : Stream) (h : RChain x (pairs 0) w z) :
    RChain x (pairs 17) (push false w) (push false z) := by
  change RChain x [] w z at h
  change w = z at h
  subst z
  change RChain x [(.B,.C),(.A,.C)] (push false w) (push false w)
  refine ⟨push true w, 1, by omega, ?_, push false w, 1, by omega, ?_, rfl⟩
  · intro l
    exact (by cases x <;> rfl)
  · intro l
    exact (by cases x <;> rfl)

theorem edge_17_13_1 (x : V) (w z : Stream) (h : RChain x (pairs 13) w z) :
    RChain x (pairs 17) (push true w) (push false z) := by
  change RChain x [(.E,.D)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change RChain x [(.B,.C),(.A,.C)] (push true w) (push false s1)
  refine ⟨push true s1, 1+(n1+(1)), by omega, ?_, push false s1, 1, by omega, ?_, rfl⟩
  · intro l
    exact (join x (b := atR .E (push true l) w) (by cases x <;> rfl) (join x (b := ⟨.D,l,true,s1⟩) (e1 (push true l)) (by cases x <;> rfl)))
  · intro l
    exact (by cases x <;> rfl)

theorem edge_left7 (x : V) (w z : Stream) (h : LChain x (pairs 0) w z) :
    LChain x (pairs 7) (push false w) (push false z) := by
  change LChain x [] w z at h
  change w = z at h
  subst z
  change LChain x [(.D,.E)] (push false w) (push false w)
  refine ⟨push false w, 1, by omega, ?_, rfl⟩
  · intro l
    exact (by cases x <;> rfl)

theorem edge_left3 (x : V) (w z : Stream) (h : LChain x (pairs 7) w z) :
    LChain x (pairs 3) (push false w) (push false z) := by
  change LChain x [(.D,.E)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  change s1 = z at h
  subst z
  change LChain x [(.D,.E),(.A,.B),(.C,.F),(.D,.E)] (push false w) (push false s1)
  refine ⟨push false w, 1, by omega, ?_, push true w, 1, by omega, ?_, push false s1, 1+(n1+(1)), by omega, ?_, push false s1, 1, by omega, ?_, rfl⟩
  · intro l
    exact (by cases x <;> rfl)
  · intro l
    exact (by cases x <;> rfl)
  · intro l
    exact (join x (b := atL .D w (push false l)) (by cases x <;> rfl) (join x (b := ⟨.E,s1,false,l⟩) (e1 (push false l)) (by cases x <;> rfl)))
  · intro l
    exact (by cases x <;> rfl)

theorem edge_sound (x : V) (t u : Nat) (b c : Bool) (w z : Stream)
    (he : (u,c) ∈ Box33D18V22M2Language.tstep t b)
    (h : RChain x (pairs u) w z) :
    RChain x (pairs t) (push b w) (push c z) := by
  -- The finite edge table is split by concrete crossing-history index.
  have ht : t < 18 := by
    by_contra hn
    have hz : Box33D18V22M2Language.tstep t b = [] := by
      unfold Box33D18V22M2Language.tstep
      split <;> omega
    rw [hz] at he
    simp at he
  have hts : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases hts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    simp [Box33D18V22M2Language.tstep] at he
  · rcases he with ⟨rfl,rfl⟩
    change w = z at h; subst z; rfl
  · rcases he with ⟨rfl,rfl⟩
    change w = z at h; subst z; rfl
  · rcases he with ⟨rfl,rfl⟩
    exact edge_1_0_0 x w z h
  · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge_1_9_1 x w z h
    · exact edge_1_13_1 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_2_4_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_4_5_1 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_5_6_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_6_1_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_8_11_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_8_10_1 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_9_8_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_10_12_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_10_8_1 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_11_1_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_12_0_1 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_13_14_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_14_15_1 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_15_16_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_16_17_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_17_0_0 x w z h
  · rcases he with ⟨rfl,rfl⟩
    exact edge_17_13_1 x w z h

theorem path_sound (x : V) {t u : Nat} {w z : List Bool}
    (h : Path t u w z) (ht : RChain x (pairs u) zeros zeros) :
    RChain x (pairs t) (bits w) (bits z) := by
  induction h with
  | nil t => exact ht
  | cons he hp ih =>
    exact edge_sound x _ _ _ _ _ _ he (ih ht)

def root (w : List Bool) : Config :=
  ⟨.A,push false (push false zeros),false,pre [false,true,false] (bits w)⟩

theorem root_run (x : V) (w z : List Bool)
    (h : RChain x (pairs 6) (bits w) (bits z)) :
    ∃ n, 0 < n ∧ run x n (root w) = some (root z) := by
  have h := edge_5_6_0 x _ _ h
  have h := edge_4_5_1 x _ _ h
  have h := edge_2_4_0 x _ _ h
  have hl0 : LChain x (pairs 0) zeros zeros := rfl
  have hl1 := edge_left7 x _ _ hl0
  have hl := edge_left3 x _ _ hl1
  change RChain x [(.B,.C),(.F,.C),(.F,.C),(.F,.D),(.E,.A)] (pre [false,true,false] (bits w)) (pre [false,true,false] (bits z)) at h
  rcases h with ⟨rs1,rn1,rp1,re1,h⟩
  rcases h with ⟨rs2,rn2,rp2,re2,h⟩
  rcases h with ⟨rs3,rn3,rp3,re3,h⟩
  rcases h with ⟨rs4,rn4,rp4,re4,h⟩
  rcases h with ⟨rs5,rn5,rp5,re5,h⟩
  change rs5 = (pre [false,true,false] (bits z)) at h
  subst rs5
  change LChain x [(.D,.E),(.A,.B),(.C,.F),(.D,.E)] (push false (push false zeros)) (push false (push false zeros)) at hl
  rcases hl with ⟨ls1,ln1,lp1,le1,hl⟩
  rcases hl with ⟨ls2,ln2,lp2,le2,hl⟩
  rcases hl with ⟨ls3,ln3,lp3,le3,hl⟩
  rcases hl with ⟨ls4,ln4,lp4,le4,hl⟩
  change ls4 = (push false (push false zeros)) at hl
  subst ls4
  refine ⟨1+(rn1+(1+(ln1+(1+(rn2+(1+(ln2+(1+(ln3+(1+(rn3+(1+(ln4+(1+(rn4+(1+(rn5))))))))))))))))), by omega, ?_⟩
  exact (join x (b := atR .B (push true (push false (push false zeros))) (pre [false,true,false] (bits w))) (by cases x <;> rfl) (join x (b := ⟨.C,(push false (push false zeros)),true,rs1⟩) (re1 (push true (push false (push false zeros)))) (join x (b := atL .D (push false (push false zeros)) (push false rs1)) (by cases x <;> rfl) (join x (b := ⟨.E,ls1,false,rs1⟩) (le1 (push false rs1)) (join x (b := atR .F (push false ls1) rs1) (by cases x <;> rfl) (join x (b := ⟨.C,ls1,false,rs2⟩) (re2 (push false ls1)) (join x (b := atL .A ls1 (push false rs2)) (by cases x <;> rfl) (join x (b := ⟨.B,ls2,false,rs2⟩) (le2 (push false rs2)) (join x (b := atL .C ls2 (push true rs2)) (by cases x <;> rfl) (join x (b := ⟨.F,ls3,true,rs2⟩) (le3 (push true rs2)) (join x (b := atR .F (push true ls3) rs2) (by cases x <;> rfl) (join x (b := ⟨.C,ls3,true,rs3⟩) (re3 (push true ls3)) (join x (b := atL .D ls3 (push false rs3)) (by cases x <;> rfl) (join x (b := ⟨.E,(push false (push false zeros)),false,rs3⟩) (le4 (push false rs3)) (join x (b := atR .F (push false (push false (push false zeros))) rs3) (by cases x <;> rfl) (join x (b := ⟨.D,(push false (push false zeros)),false,rs4⟩) (re4 (push false (push false (push false zeros)))) (join x (b := atR .E (push false (push false (push false zeros))) rs4) (by cases x <;> rfl) (re5 (push false (push false (push false zeros)))))))))))))))))))))


theorem progress (x : V) (w : List Bool) (hw : good w) :
    ∃ n z, 0 < n ∧ good z ∧ run x n (root w) = some (root z) := by
  obtain ⟨z,hz,hp⟩ := Box33D18V22M2Language.good_progress w hw
  have h := path_sound x hp (by rfl)
  rw [bits_pad] at h
  obtain ⟨n,hn,hr⟩ := root_run x w z h
  exact ⟨n,z,hn,hz,hr⟩

def blank : Config := ⟨.A,zeros,false,zeros⟩
theorem entry (x : V) : run x 20 blank = some (root []) := by
  cases x
  simp [run,step,root,blank,bits,pre,right,left,Box33BinaryCounter.zero_push]

theorem never_root (x : V) (n : Nat) (w : List Bool) (hw : good w) :
    run x n (root w) ≠ none := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    obtain ⟨k,z,hk,hz,hr⟩ := progress x w hw
    intro hn
    by_cases hlt : n < k
    · have he := run_add x n (k-n) (root w)
      rw [show n+(k-n)=k by omega,hr,hn] at he
      contradiction
    · have he := run_add x k (n-k) (root w)
      rw [show k+(n-k)=n by omega,hn,hr] at he
      exact ih (n-k) (by omega) z hz he.symm

theorem never_blank (x : V) (n : Nat) : run x n blank ≠ none := by
  intro hn
  have hr := entry x
  by_cases hlt : n < 20
  · have he := run_add x n (20-n) blank
    rw [show n+(20-n)=20 by omega,hr,hn] at he
    contradiction
  · have he := run_add x 20 (n-20) blank
    rw [show 20+(n-20)=n by omega,hn,hr] at he
    exact never_root x (n-20) [] Box33D18V22M2Language.seed_good he.symm

open BB6Coverage

def table (v : V) : Machine := fun s => match v,s with
  | .m2,(0,false) => some ⟨true,true,1⟩
  | .m2,(0,true) => some ⟨false,false,2⟩
  | .m2,(1,false) => some ⟨true,false,2⟩
  | .m2,(1,true) => some ⟨true,true,4⟩
  | .m2,(2,false) => some ⟨false,false,0⟩
  | .m2,(2,true) => some ⟨false,false,3⟩
  | .m2,(3,false) => some ⟨false,true,4⟩
  | .m2,(3,true) => some ⟨true,false,2⟩
  | .m2,(4,false) => some ⟨false,true,5⟩
  | .m2,(4,true) => none
  | .m2,(5,false) => some ⟨true,true,0⟩
  | .m2,(5,true) => some ⟨true,true,5⟩
  | _,_ => none
def partialTable (v : V) : PartialMachine := fun s => some (table v s)
abbrev project := Box33Source.project false

theorem map_step (m : Machine) (z : BB6Coverage.Config) :
    (rawStep m z).map project =
      match m (readSlot z) with
      | none => none
      | some mv => some (if mv.right then C9Pair.right (Box33Source.q false mv.next) mv.write (project z)
                         else C9Pair.left (Box33Source.q false mv.next) mv.write (project z)) := by
  unfold rawStep
  cases h : m (readSlot z) with
  | none => rfl
  | some mv => simp only [Option.map_some, project, Box33Source.project_applyMove]

theorem project_step (v : V) (z : BB6Coverage.Config) :
    (rawStep (table v) z).map project = step v (project z) := by
  rw [map_step]
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;> cases v <;>
    simp only [readSlot,project,Box33Source.project,hb] <;> rfl

theorem project_run (v : V) (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run (table v) n z).map project = run v n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add v n 1,← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run (table v) n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (v : V) (m : Machine) (hm : compatible (partialTable v) m) : NeverHalts m := by
  have he : m = table v := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run v n BB6Coverage.blank
  have hblank : project BB6Coverage.blank = blank := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run (table v) n BB6Coverage.blank with
  | none => exact False.elim (never_blank v n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V22M2
