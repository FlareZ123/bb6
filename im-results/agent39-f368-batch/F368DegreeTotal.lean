import F368Degree
import F368GrammarTotal
import F368Polynomial
import F368ValuationHazard
namespace F368.Degree
open Grammar
open NestedFatal (U V B C A X Y word)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A source return or a genuine halt, with a specified output shape.
    Unlike evalCert, this interface has no fuel parameter. -/
def ShapedCert (p : Scan) (s : List Tok) (shape : List Tok → Prop) : Prop :=
  (∃ n, ∀ r, run n (entry p s r) = none) ∨
  (∃ g n, shape g ∧ ∀ r, run n (entry p s r) = some (a (gTape g) r))

theorem lift_shaped {p q : Scan} {w u : List Tok} {n m : Nat}
    (child : Cert q u) (R : Tape → Tape) (out : List Tok → List Tok)
    (front : ∀ r, run n (entry p w r) = some (entry q u (R r)))
    (back : ∀ g r, run m (a (gTape g) (R r)) = some (a (gTape (out g)) r))
    (shape : List Tok → Prop) (hs : ∀ g, shape (out g)) : ShapedCert p w shape := by
  rcases child with ⟨t,ht⟩ | ⟨g,t,_,ht⟩
  · exact Or.inl ⟨n+t,fun r => by rw [run_add,front r]; exact ht (R r)⟩
  · exact Or.inr ⟨out g,n+t+m,hs g,fun r =>
      run_comp (run_comp (front r) (ht (R r))) (back g r)⟩

theorem clean_total (s : List Tok) (hn : uvLead s = false) :
    ShapedCert .D s (CleanShape s) := by
  cases s with
  | nil =>
    exact Or.inr ⟨[.v],23,by simp [CleanShape,uvLead],fun r => dZ r⟩
  | cons x s =>
    cases x with
    | u => simp [uvLead] at hn
    | v => simp [uvLead] at hn
    | capB =>
      exact lift_shaped (p:=.D) (w:=.capB::s) (certify .E s) (fun r => pre Y r) (fun g => .v::g)
        (n:=10) (m:=6) (fun r => dB (gTape s) r)
        (fun g r => restoreV (gTape g) r) _
        (fun g => by simp [CleanShape,uvLead])
    | c =>
      exact Or.inr ⟨.u::s,19,by simp [CleanShape,uvLead],fun r => dC (gTape s) r⟩
    | b =>
      exact Or.inr ⟨.c::s,7,by simp [CleanShape,bHead],fun r => db (gTape s) r⟩

theorem pending_total (s : List Tok) (hn : uvLead s = false) :
    ShapedCert .P s (PendingShape s) := by
  cases s with
  | nil =>
    exact Or.inr ⟨[.u,.capB],79,⟨[.capB],rfl,by simp [bHead]⟩,fun r => pZ r⟩
  | cons x s =>
    cases x with
    | u => simp [uvLead] at hn
    | v => simp [uvLead] at hn
    | capB =>
      exact lift_shaped (p:=.P) (w:=.capB::s) (certify .D s) (fun r => pre rawUB r) (fun g => .u::.capB::g)
        (n:=56) (m:=14) (fun r => pB (gTape s) r)
        (fun g r => restoreUB (gTape g) r) _
        (fun g => ⟨.capB::g,rfl,by simp [bHead]⟩)
    | b =>
      exact lift_shaped (p:=.P) (w:=.b::s) (certify .D s) (fun r => pre rawUb r) (fun g => .u::.b::g)
        (n:=32) (m:=10) (fun r => pb (gTape s) r)
        (fun g r => restoreUb (gTape g) r) _
        (fun g => ⟨.b::g,rfl,by simp [bHead]⟩)
    | c =>
      rcases certify .E s with ⟨t,ht⟩ | ⟨h,t,hgood,ht⟩
      · refine Or.inl ⟨39+t,?_⟩
        intro r
        rw [run_add]
        change (run 39 (d (pre V (pre C (gTape s))) r)).bind (run t) = none
        rw [pC (gTape s) r]
        exact ht (pre oddCarry r)
      · rcases certify .D h with ⟨n,hn⟩ | ⟨g,n,hgg,hn⟩
        · refine Or.inl ⟨39+t+2+n,?_⟩
          intro r
          have h0 := run_comp (run_comp (pC (gTape s) r) (ht (pre oddCarry r))) (carryOddExit (gTape h) r)
          rw [run_add]
          simp only [entry,gTape,bits] at h0 ⊢
          rw [h0]
          exact hn (pre rawA4 r)
        · have hb : bLead g = true := hgg.leading hgood.leading
          refine Or.inr ⟨addFour g,39+t+2+n+8,addFour_pending_shape _ _ hb,?_⟩
          intro r
          rw [(addFour_props g hb).1]
          exact run_comp (run_comp (run_comp (run_comp (pC (gTape s) r)
            (ht (pre oddCarry r))) (carryOddExit (gTape h) r))
            (hn (pre rawA4 r))) (restoreA4 (gTape g) r)

theorem shaped_cert (p : Bool) (s : List Tok) (hn : uvLead s = false) :
    ShapedCert (scanPhase p) s (if p then PendingShape s else CleanShape s) := by
  cases p
  · exact clean_total s hn
  · exact pending_total s hn

def atReturn (w : List Bool) (s : List Tok) : Config := a (word w (gTape s)) blank

/-- Every normalized source section either halts or makes an actual positive-time
    return satisfying the strict degree rank. No arithmetic safety assumption
    or finite suffix-state closure is needed for this dichotomy. -/
theorem total_source_step (w : List Bool) (s : List Tok) (hn : uvLead s = false) :
    (∃ n, run n (atReturn w s) = none) ∨
    (∃ n v t, 0 < n ∧ Step (w,s) (v,t) ∧
        run n (atReturn w s) = some (atReturn v t)) := by
  let p := (blockScan false w).phase
  rcases shaped_cert p s hn with ⟨n,hh⟩ | ⟨g,n,hg,hh⟩
  · have hscan := blockScan_sound false w (gTape s) blank
    have hfront := run_comp (ValuationHazard.Ablank (word w (gTape s))) hscan
    have hhalt := hh (emit (bitWords (blockScan false w).out) blank)
    rw [entry_phase,← gTape_raw] at hhalt
    refine Or.inl ⟨4+(blockScan false w).ticks+n,?_⟩
    unfold atReturn
    rw [run_add,hfront]
    exact hhalt
  · have hr : ∀ r, run n (d (blockLeft p (gTape s)) r) =
        some (a (word (splitBlocks g).1 (gTape (splitBlocks g).2)) r) := by
      intro r
      have hs := hh r
      rw [entry_phase,← gTape_raw,gTape_split g] at hs
      exact hs
    have hs := blockSuffixReturn w (gTape s)
      (word (splitBlocks g).1 (gTape (splitBlocks g).2)) blank n hr
    refine Or.inr ⟨4+((blockScan false w).ticks+n+2*(bitWords (blockScan false w).out).length),
      (blockScan false w).out ++ (splitBlocks g).1,(splitBlocks g).2,by omega,⟨g,by cases hp : (blockScan false w).phase <;> simpa [p,hp] using hg,rfl⟩,?_⟩
    have hc := run_comp (ValuationHazard.Ablank (word w (gTape s))) hs
    unfold atReturn word at *
    rw [bitWords_append,pairs_append]
    exact hc

/-- If a section does not halt, it admits an infinite sequence of strictly
    rank-increasing source returns. Every finite length is attained. -/
theorem source_path {w : List Bool} {s : List Tok} (hn : uvLead s = false)
    (hnh : ∀ n, (run n (atReturn w s)).isSome = true) (k : Nat) :
    ∃ n v t, k ≤ n ∧ Path k (w,s) (v,t) ∧
      uvLead t = false ∧ run n (atReturn w s) = some (atReturn v t) := by
  induction k generalizing w s with
  | zero =>
    exact ⟨0,w,s,by omega,rfl,hn,rfl⟩
  | succ k ih =>
    rcases total_source_step w s hn with ⟨n,hh⟩ | ⟨n,v,t,hpos,hstep,hr⟩
    · have h := hnh n
      rw [hh] at h
      contradiction
    · have hn' := (step_growth hstep).2.2
      have hnh' : ∀ m, (run m (atReturn v t)).isSome = true := by
        intro m
        have h := hnh (n+m)
        rw [run_add,hr] at h
        exact h
      obtain ⟨m,u,z,hm,hpath,hz,hr'⟩ := ih hn' hnh'
      exact ⟨n+m,u,z,by omega,⟨(v,t),hstep,hpath⟩,hz,run_comp hr hr'⟩

/-- The authentic nonhalting blank orbit must reach every regular-prefix
    degree threshold after at most a quadratic number of certified sections. -/
theorem blank_unbounded_degree (hnh : ∀ n, (run n (a blank blank)).isSome = true)
    (D : Nat) : ∃ n w s, D < w.length ∧
      run n (a blank blank) = some (atReturn w s) := by
  have hstart : run 11 (a blank blank) = some (atReturn [] []) :=
    run_comp (ValuationHazard.Ablank blank) (ValuationHazard.blankReturn blank)
  have hnh' : ∀ n, (run n (atReturn [] [])).isSome = true := by
    intro n
    have h := hnh (11+n)
    rw [run_add,hstart] at h
    exact h
  let k := D*(D+1)+2*D+1
  obtain ⟨n,w,s,_,hp,_,hr⟩ := source_path (w:=[]) (s:=[]) rfl hnh' k
  have hb := root_bound hp
  have hd : D < w.length := by
    by_cases he : D < w.length
    · exact he
    have hh := Nat.le_of_not_gt he
    have hm := Nat.mul_le_mul hh (show w.length+1 ≤ D+1 by omega)
    dsimp [k] at hb
    omega
  exact ⟨11+n,w,s,hd,run_comp hstart hr⟩

#print axioms total_source_step
#print axioms source_path
#print axioms blank_unbounded_degree
end F368.Degree
