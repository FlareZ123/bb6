import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B4EightSymbols
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive Z where | z1 | z2 | z4 | z5 deriving DecidableEq, Repr
inductive N where | n2 | n4 | n6 deriving DecidableEq, Repr
abbrev Pair := Z × N
open Z N
def zc : Z → Nat | z1 => 1 | z2 => 2 | z4 => 4 | z5 => 5
def nc : N → Nat | n2 => 2 | n4 => 4 | n6 => 6
def zeros (z : Z) := List.replicate (zc z) false
def ones (n : N) := List.replicate (nc n) true
def encOne (x : Pair) : List Bool := zeros x.1 ++ ones x.2
def enc : List Pair → List Bool
  | [] => [false]
  | x::xs => encOne x ++ enc xs
def valid : Pair → Bool
  | (z1,n2) | (z1,n6) | (z2,n4) | (z2,n6) | (z4,n2) | (z4,n6) | (z5,n4) | (z5,n6) => true
  | _ => false
def small : Pair → Bool
  | (z1,_) | (z2,_) => true
  | _ => false
def nextZ : Pair → Z
  | (z1,n2) => z1 | (z1,n6) => z5
  | (z2,n4) => z2 | (z2,n6) => z4
  | _ => z1
def outLen (x : Pair) : N := if x.1 = z1 then n2 else n4
def shrink : Pair → Pair
  | (z4,n) => (z1,n)
  | (z5,n) => (z2,n)
  | x => x
def first : Pair → Bool
  | (z1,n2) | (z1,n6) => true
  | _ => false
def last : Pair → Bool
  | (z1,n6) | (z2,n6) | (z4,n6) | (z5,n6) => true
  | _ => false
def edge : Pair → Pair → Bool
  | (z1,n2), (z5,n6) => true
  | (z1,n2), (z1,n6) => true
  | (z1,n6), (z2,n6) => true
  | (z1,n2), (z1,n2) => true
  | (z1,n2), (z5,n4) => true
  | (z5,n4), (z4,n6) => true
  | (z1,n6), (z2,n4) => true
  | (z2,n4), (z4,n6) => true
  | (z5,n4), (z2,n6) => true
  | (z2,n6), (z1,n6) => true
  | (z2,n4), (z2,n6) => true
  | (z5,n4), (z2,n4) => true
  | (z2,n4), (z4,n2) => true
  | (z4,n2), (z5,n6) => true
  | (z2,n4), (z2,n4) => true
  | (z2,n6), (z1,n2) => true
  | (z4,n2), (z1,n6) => true
  | (z4,n2), (z1,n2) => true
  | (z5,n4), (z4,n2) => true
  | (z4,n2), (z5,n4) => true
  | _,_ => false

def tailOK (x : Pair) : List Pair → Bool
  | [] => last x
  | y::ys => edge x y && tailOK y ys
def path : List Pair → Bool
  | [] => true
  | x::xs => tailOK x xs
def good : List Pair → Bool
  | [] => true
  | x::xs => first x && tailOK x xs

def headOut (z : Z) : List Pair → Pair
  | [] => (z,n6)
  | x::_ => if small x then (z,outLen x) else (z,n6)
def upd (z : Z) : List Pair → List Pair
  | [] => [(z,n6)]
  | x::xs => if small x then (z,outLen x)::upd (nextZ x) xs else (z,n6)::shrink x::xs

-- All graph conditions are finite, exact kernel-checked implications.
theorem edgeValid (p q : Pair) : edge p q = true → valid p = true ∧ valid q = true := by
  rcases p with ⟨p,a⟩; rcases q with ⟨q,b⟩
  cases p <;> cases a <;> cases q <;> cases b <;> decide
theorem lastValid (p : Pair) : last p = true → valid p = true := by
  rcases p with ⟨p,a⟩; cases p <;> cases a <;> decide
theorem firstSmall (p : Pair) : first p = true → small p = true := by
  rcases p with ⟨p,a⟩; cases p <;> cases a <;> decide
theorem firstOut (p : Pair) : first p = true → first (z1,outLen p) = true := by
  rcases p with ⟨p,a⟩; cases p <;> cases a <;> decide
theorem lastOut (p : Pair) : small p = true → last p = true → last (nextZ p,n6) = true := by
  rcases p with ⟨p,a⟩; cases p <;> cases a <;> decide
theorem firstLastEdge (p : Pair) : first p = true → last p = true →
    edge (z1,outLen p) (nextZ p,n6) = true := by
  rcases p with ⟨p,a⟩; cases p <;> cases a <;> decide
theorem firstNextEdge (p q : Pair) : first p = true → edge p q = true →
    edge (z1,outLen p) (headOut (nextZ p) [q]) = true := by
  rcases p with ⟨p,a⟩; rcases q with ⟨q,b⟩
  cases p <;> cases a <;> cases q <;> cases b <;> decide
theorem lastEdge (p q : Pair) : small p = true → edge p q = true → small q = true → last q = true →
    edge (nextZ p,outLen q) (nextZ q,n6) = true := by
  rcases p with ⟨p,a⟩; rcases q with ⟨q,b⟩
  cases p <;> cases a <;> cases q <;> cases b <;> decide
theorem nextEdge (p q r : Pair) : small p = true → edge p q = true → small q = true → edge q r = true →
    edge (nextZ p,outLen q) (headOut (nextZ q) [r]) = true := by
  rcases p with ⟨p,a⟩; rcases q with ⟨q,b⟩; rcases r with ⟨r,c⟩
  cases p <;> cases a <;> cases q <;> cases b <;> cases r <;> cases c <;> decide
theorem stopEdge (p q : Pair) : small p = true → edge p q = true → small q = false →
    edge (nextZ p,n6) (shrink q) = true := by
  rcases p with ⟨p,a⟩; rcases q with ⟨q,b⟩
  cases p <;> cases a <;> cases q <;> cases b <;> decide
theorem shrinkEdge (p q : Pair) : small p = false → edge p q = true →
    edge (shrink p) q = true := by
  rcases p with ⟨p,a⟩; rcases q with ⟨q,b⟩
  cases p <;> cases a <;> cases q <;> cases b <;> decide
theorem shrinkLast (p : Pair) : small p = false → last p = true → last (shrink p) = true := by
  rcases p with ⟨p,a⟩; cases p <;> cases a <;> decide

theorem andTrue {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
theorem falseOfNotTrue {a : Bool} (h : ¬ a = true) : a = false := by cases a <;> simp_all

theorem updDecomp (z : Z) (xs : List Pair) : ∃ ys, upd z xs = headOut z xs :: ys := by
  cases xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs =>
    by_cases h : small x = true
    · exact ⟨upd (nextZ x) xs,by simp [upd,headOut,h]⟩
    · exact ⟨shrink x::xs,by simp [upd,headOut,h]⟩

theorem pathPrepend (p : Pair) (z : Z) (xs : List Pair)
    (he : edge p (headOut z xs) = true) (hp : path (upd z xs) = true) :
    path (p::upd z xs) = true := by
  obtain ⟨ys,h⟩ := updDecomp z xs
  rw [h] at hp ⊢
  simp only [path,tailOK,he,Bool.true_and] at hp ⊢
  exact hp

theorem tailShrunk (p : Pair) (xs : List Pair) (hs : small p = false)
    (ht : tailOK p xs = true) : tailOK (shrink p) xs = true := by
  cases xs with
  | nil => exact shrinkLast p hs ht
  | cons q qs =>
    have H := andTrue.mp ht
    exact andTrue.mpr ⟨shrinkEdge p q hs H.1,H.2⟩

theorem preserveTail (p : Pair) (xs : List Pair) (hs : small p = true)
    (ht : tailOK p xs = true) : path (upd (nextZ p) xs) = true := by
  induction xs generalizing p with
  | nil => exact lastOut p hs ht
  | cons q qs ih =>
    have H := andTrue.mp ht
    by_cases hq : small q = true
    · have hlink : edge (nextZ p,outLen q) (headOut (nextZ q) qs) = true := by
        cases qs with
        | nil => exact lastEdge p q hs H.1 hq H.2
        | cons r rs => exact nextEdge p q r hs H.1 hq (andTrue.mp H.2).1
      have hh := pathPrepend (nextZ p,outLen q) (nextZ q) qs hlink (ih q hq H.2)
      simpa only [upd,hq,ite_true] using hh
    · have hf : small q = false := falseOfNotTrue hq
      have hh := stopEdge p q hs H.1 hf
      have hk := tailShrunk q qs hf H.2
      simp [upd,hq,path,tailOK,hh,hk]

theorem preserveGood (xs : List Pair) (h : good xs = true) : good (upd z1 xs) = true := by
  cases xs with
  | nil => rfl
  | cons p ps =>
    have H := andTrue.mp h
    have hs := firstSmall p H.1
    have hf := firstOut p H.1
    have hlink : edge (z1,outLen p) (headOut (nextZ p) ps) = true := by
      cases ps with
      | nil => exact firstLastEdge p H.1 H.2
      | cons q qs => exact firstNextEdge p q H.1 (andTrue.mp H.2).1
    have hp := pathPrepend (z1,outLen p) (nextZ p) ps hlink (preserveTail p ps hs H.2)
    simp only [upd,hs,ite_true]
    change first (z1,outLen p) && path ((z1,outLen p)::upd (nextZ p) ps) = true
    rw [hf,hp]
    rfl

theorem pathValid (xs : List Pair) (h : path xs = true) : ∀ p ∈ xs, valid p = true := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil =>
      intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      subst q
      exact lastValid p h
    | cons q qs =>
      have H := andTrue.mp h
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact (edgeValid _ _ H.1).1
      · exact ih H.2 r (by simpa only [List.mem_cons] using hr)

theorem goodValid (xs : List Pair) (h : good xs = true) : ∀ p ∈ xs, valid p = true := by
  apply pathValid
  cases xs with
  | nil => rfl
  | cons p ps => exact (andTrue.mp h).2

-- Exact one-pass machine semantics, with arbitrary tape tails.
def table (u v : Bool) : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,0⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨true,true,if u then 3 else 1⟩)
  | 5,true => some (some ⟨true,true,if v then 5 else 0⟩)
  | _,_ => none
def A (l r : List Bool) : Z0 := ⟨0,l,r⟩
def F (l r : List Bool) : Z0 := ⟨5,l,r⟩
def frag (x : Pair) : List Bool :=
  if x.1 = z1 then ones x.2 ++ [false]
  else List.replicate (nc x.2 - 1) true ++ [false,true,false]
def chunk (x : Pair) : List Bool :=
  (if x.1 = z1 then [] else [true,true]) ++ zeros (nextZ x) ++ [true,true]
def payload : List Pair → List Bool
  | [] => [true,true,true,true,false]
  | x::xs => if small x then chunk x ++ payload xs else [true,true,true,true] ++ enc (shrink x::xs)
def base (xs : List Pair) : Z0 := A ([false,true,true,true,true] ++ enc xs) []
def Reach (u v : Bool) (x y : Z0) : Prop := ∃ t, run0 (table u v) t x = some y
theorem reachJoin {u v : Bool} {a b c : Z0} (h : Reach u v a b) (g : Reach u v b c) : Reach u v a c := by
  obtain ⟨n,hn⟩ := h; obtain ⟨k,hk⟩ := g
  exact ⟨n+k,join0 hn hk⟩

theorem startPass (u v : Bool) (L : List Bool) :
    run0 (table u v) 19 (A ([false,true,true,true,true]++L) []) =
      some (F L [false,false,true,true,true,true]) := by cases u <;> cases v <;> rfl
theorem endPass (u v : Bool) (L : List Bool) :
    run0 (table u v) 15 (A (false::L) [true,true,true,true]) =
      some (A ([false,true,true,true,true,false,true,true]++L) []) := by cases u <;> cases v <;> rfl
theorem rightTurn (u v : Bool) (L R : List Bool) :
    run0 (table u v) 4 (A (false::L) ([true,false,true,false]++R)) =
      some (A ([false,true,true,true,true]++L) R) := by cases u <;> cases v <;> rfl
theorem leftEnd (u v : Bool) (R : List Bool) :
    run0 (table u v) 6 (F [false] ([false,false]++R)) =
      some (A [false,false] ([true,false,true,false]++R)) := by cases u <;> cases v <;> rfl
def leftCost (x : Pair) := if x.1 = z1 then 4+5*(nc x.2-1) else 6+5*(nc x.2-2)
theorem leftOne (u v : Bool) (x : Pair) (L R : List Bool) (hs : small x = true) (hv : valid x = true) :
    run0 (table u v) (leftCost x) (F (encOne x++L) ([false,false]++R)) =
      some (F L ([false,false]++frag x++R)) := by
  rcases x with ⟨z,n⟩
  cases z <;> cases n <;> cases u <;> cases v <;>
    first | contradiction | rfl
theorem rightOne (u v : Bool) (x : Pair) (L R : List Bool) (hs : small x = true) (hv : valid x = true) :
    run0 (table u v) (frag x).length (A (false::L) (frag x++R)) =
      some (A (false::(chunk x++L)) R) := by
  rcases x with ⟨z,n⟩
  cases z <;> cases n <;> cases u <;> cases v <;>
    first | contradiction | rfl
theorem leftStop (u v : Bool) (x : Pair) (L R : List Bool) (hs : small x = false) (hv : valid x = true) :
    run0 (table u v) 6 (F (encOne x++L) ([false,false]++R)) =
      some (A (false::(encOne (shrink x)++L)) ([true,false,true,false]++R)) := by
  rcases x with ⟨z,n⟩
  cases z <;> cases n <;> cases u <;> cases v <;>
    first | contradiction | rfl

theorem bounce (u v : Bool) (xs : List Pair) (R : List Bool) (hv : ∀ x ∈ xs, valid x = true) :
    Reach u v (F (enc xs) ([false,false]++R)) (A (false::payload xs) R) := by
  induction xs generalizing R with
  | nil =>
    exact ⟨10,join0 (leftEnd u v R) (rightTurn u v [false] R)⟩
  | cons x xs ih =>
    have hx := hv x (by simp)
    have hxs : ∀ y ∈ xs, valid y = true := fun y hy => hv y (by simp [hy])
    by_cases hs : small x = true
    · have h0 := leftOne u v x (enc xs) R hs hx
      have h1 := ih (frag x++R) hxs
      have h2 := rightOne u v x (payload xs) R hs hx
      have h0' : Reach u v (F (enc (x::xs)) ([false,false]++R)) (F (enc xs) ([false,false]++(frag x++R))) := by
        exact ⟨leftCost x,by simpa only [enc,List.append_assoc] using h0⟩
      have h := reachJoin (reachJoin h0' h1) ⟨_,h2⟩
      simpa only [payload,hs,ite_true] using h
    · have hf : small x = false := falseOfNotTrue hs
      have h0 := leftStop u v x (enc xs) R hf hx
      have h1 := rightTurn u v (enc (shrink x::xs)) R
      refine ⟨10,?_⟩
      have H := join0 h0 h1
      simpa [enc,payload,hf] using H

theorem encodeUpd (z : Z) (xs : List Pair) :
    enc (upd z xs) = zeros z ++ [true,true] ++ payload xs := by
  induction xs generalizing z with
  | nil => cases z <;> rfl
  | cons x xs ih =>
    rcases x with ⟨q,n⟩
    cases z <;> cases q <;> cases n <;>
      simp only [upd,small,ite_true,ite_false,enc,payload,encOne,ih,chunk,outLen,nextZ,zeros,ones,zc,nc,
        List.replicate,List.append_assoc,List.cons_append,List.nil_append] <;> rfl

theorem grow (u v : Bool) (xs : List Pair) (hg : good xs = true) :
    ∃ t, 0<t ∧ run0 (table u v) t (base xs) = some (base (upd z1 xs)) := by
  have h0 := startPass u v (enc xs)
  obtain ⟨t,h1⟩ := bounce u v xs [true,true,true,true] (goodValid xs hg)
  have h2 := endPass u v (payload xs)
  refine ⟨19+t+15,by omega,?_⟩
  have H := join0 (join0 h0 h1) h2
  rw [base,base,encodeUpd]
  simpa only [zeros,zc,List.replicate,List.append_assoc,List.cons_append,List.nil_append] using H

theorem seed (u v : Bool) : run0 (table u v) 10 ⟨0,[],[]⟩ = some (base []) := by cases u <;> cases v <;> rfl
theorem table_eq (u v : Bool) : table u v = fromCodes #[8,2,11,4,17,13,11,21,2,25,if u then 16 else 8,if v then 24 else 4] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> cases u <;> cases v <;> rfl

theorem never (u v : Bool) (m : Machine)
    (hm : compatible (fromCodes #[8,2,11,4,17,13,11,21,2,25,if u then 16 else 8,if v then 24 else 4]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  have arbitrary : ∀ k, ∃ t xs, k ≤ t ∧ good xs = true ∧ run0 (table u v) t ⟨0,[],[]⟩ = some (base xs) := by
    intro k
    induction k with
    | zero => exact ⟨10,[],by omega,rfl,seed u v⟩
    | succ k ih =>
      obtain ⟨t,xs,ht,hg,hr⟩ := ih
      obtain ⟨w,hw,hn⟩ := grow u v xs hg
      exact ⟨t+w,upd z1 xs,by omega,preserveGood xs hg,join0 hr hn⟩
  intro n
  obtain ⟨t,xs,ht,hg,hr⟩ := arbitrary n
  have hz : (zrun (table u v) t start).map project = some (base xs) :=
    (run_project (table u v) t start).trans hr
  cases h : zrun (table u v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table u v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n BB6Coverage.blank).bind (run m (t-n)) = some (embed z) at H
    cases he : run m n BB6Coverage.blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

#print axioms preserveGood
#print axioms grow
#print axioms never
end BB6.Agent48E2B4EightSymbols
