import CorrelatedSectionCore

/-! Exact finite certificate for a synchronized unbounded macro family.
Unlike a fixed-width local rewrite table, arbitrary repetitions of
source/target token pairs are checked by a finite inductive product relation. -/
namespace BB6.CorrelatedLoop
open BB6.CorrelatedSection
abbrev WordPair := List Sym × List Sym
abbrev StatePair (n : Nat) := Fin n × Fin n

def advance {n : Nat} (d : DFA n) (qr : StatePair n) (t : WordPair) : StatePair n :=
  (run d qr.1 t.1, run d qr.2 t.2)

def runPairs {n : Nat} (d : DFA n) (qr : StatePair n) : List WordPair → StatePair n
  | [] => qr
  | t::ts => runPairs d (advance d qr t) ts

def loopsOK {n : Nat} (d : DFA n) (pairs : List (StatePair n)) (tokens : List WordPair) : Bool :=
  pairs.all (fun qr => tokens.all (fun t => pairs.contains (advance d qr t)))

theorem loop_mem {n : Nat} (d : DFA n) (pairs : List (StatePair n))
    (tokens : List WordPair) (h : loopsOK d pairs tokens = true)
    (qr : StatePair n) (hq : qr ∈ pairs) (ts : List WordPair)
    (ht : ∀ t ∈ ts, t ∈ tokens) : runPairs d qr ts ∈ pairs := by
  induction ts generalizing qr with
  | nil => exact hq
  | cons t ts ih =>
    have hrow := List.all_eq_true.mp h qr hq
    have hn := List.contains_iff_mem.mp (List.all_eq_true.mp hrow t (ht t (by simp)))
    exact ih _ hn (fun t' ht' => ht t' (by simp [ht']))

def sourceWord : List WordPair → List Sym
  | [] => []
  | t::ts => t.1 ++ sourceWord ts

def targetWord : List WordPair → List Sym
  | [] => []
  | t::ts => t.2 ++ targetWord ts

theorem runPairs_words {n : Nat} (d : DFA n) (qr : StatePair n) (ts : List WordPair) :
    runPairs d qr ts = (run d qr.1 (sourceWord ts), run d qr.2 (targetWord ts)) := by
  induction ts generalizing qr with
  | nil => cases qr; rfl
  | cons t ts ih =>
    simp only [runPairs, sourceWord,targetWord,run_append]
    rw [ih]
    rfl

structure Cap where
  src : List Sym
  dst : List Sym
  safe : Bool

def startsOK {n : Nat} (d : DFA n) (c : Cert n)
    (pairs : List (StatePair n)) (base : WordPair) : Bool :=
  (List.finRange n).all (fun q => !c.pre q || pairs.contains (advance d (q,q) base))

def capsOK {n : Nat} (d : DFA n) (c : Cert n)
    (pairs : List (StatePair n)) (caps : List Cap) : Bool :=
  pairs.all (fun qr => caps.all (fun cap =>
    let xy := advance d qr (cap.src,cap.dst)
    c.dead xy.1 || (cap.safe && c.good xy.1 xy.2)))

/-- All arbitrary binary contexts and all finite words of synchronized loop
tokens are covered by these finite checks. No bound on repeat count. -/
theorem rewrite {n : Nat} (d : DFA n) (c : Cert n)
    (hp : preOK d c = true) (hd : deadOK d c = true) (hg : goodOK d c = true)
    (pairs : List (StatePair n)) (tokens : List WordPair)
    (base : WordPair) (caps : List Cap)
    (hs : startsOK d c pairs base = true)
    (hl : loopsOK d pairs tokens = true) (hc : capsOK d c pairs caps = true)
    (p r : List Bool) (ts : List WordPair) (ht : ∀ t ∈ ts, t ∈ tokens)
    (cap : Cap) (hcap : cap ∈ caps)
    (ha : accepts d (bits p ++ base.1 ++ sourceWord ts ++ cap.src ++ bits r ++ [.stop]) = true) :
    cap.safe = true ∧
      accepts d (bits p ++ base.2 ++ targetWord ts ++ cap.dst ++ bits r ++ [.stop]) = true := by
  let q := run d d.start (bits p)
  let qr := advance d (q,q) base
  have hpre : c.pre q = true := pre_run d c hp p
  have hstart := List.all_eq_true.mp hs q (List.mem_finRange q)
  have hqr : qr ∈ pairs := by
    apply List.contains_iff_mem.mp
    simpa [qr,hpre] using hstart
  let xy := runPairs d qr ts
  have hxy : xy ∈ pairs := loop_mem d pairs tokens hl qr hqr ts ht
  let uv := advance d xy (cap.src,cap.dst)
  have hrow := List.all_eq_true.mp hc xy hxy
  have hcheck : c.dead uv.1 || (cap.safe && c.good uv.1 uv.2) = true :=
    List.all_eq_true.mp hrow cap hcap
  have ha' : terminal d (run d uv.1 (bits r)) = true := by
    simpa [uv,xy,runPairs_words,qr,q,advance,accepts,terminal,run_append,run] using ha
  have hnd : c.dead uv.1 = false := by
    cases he : c.dead uv.1 with
    | false => rfl
    | true =>
      have bad := dead_sound d c hd uv.1 he r
      rw [ha'] at bad
      contradiction
  have hh : cap.safe = true ∧ c.good uv.1 uv.2 = true := by
    simpa [hnd,Bool.and_eq_true_iff] using hcheck
  refine ⟨hh.1,?_⟩
  have hout := good_sound d c hg uv.1 uv.2 hh.2 r ha'
  simpa [uv,xy,runPairs_words,qr,q,advance,accepts,terminal,run_append,run] using hout

#print axioms loop_mem
#print axioms runPairs_words
#print axioms rewrite
end BB6.CorrelatedLoop
