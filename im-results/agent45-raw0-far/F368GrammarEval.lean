import F368GrammarTotal
namespace F368
namespace Grammar
open NestedFatal (U V B C A X Y word)
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

/-- Computable successful-return certificate. Failure is deliberately
    represented by none, not a claim of a halt. -/
structure CertifiedReturn (p : Scan) (w : List Tok) where
  ticks : Nat
  out : List Tok
  sound : ∀ r, run ticks (entry p w r) = some (a (gTape out) r)

def liftReturn {p q : Scan} {w u : List Tok} (n m : Nat)
    (child : CertifiedReturn q u) (R : Tape → Tape) (out : List Tok → List Tok)
    (front : ∀ r, run n (entry p w r) = some (entry q u (R r)))
    (back : ∀ g r, run m (a (gTape g) (R r)) = some (a (gTape (out g)) r)) :
    CertifiedReturn p w :=
  ⟨n+child.ticks+m,out child.out,fun r =>
    run_comp (run_comp (front r) (child.sound (R r))) (back child.out r)⟩

def evalCert : (fuel : Nat) → (p : Scan) → (w : List Tok) → Option (CertifiedReturn p w)
  | 0,_,_ => none
  | f+1,p,w =>
    match p,w with
    | .D,[] => some ⟨23,[.v],fun r => dZ r⟩
    | .D,.u::w => do
      let h ← evalCert f (.D) w
      return liftReturn (8) (6) h (fun r => pre Y r) (fun g => .v::g)
        (fun r => dU (gTape w) r) (fun g r => restoreV (gTape g) r)
    | .D,.v::w => do
      let h ← evalCert f (.P) w
      return liftReturn (0) (0) h (id) (id)
        (fun r => rfl) (fun g r => rfl)
    | .D,.capB::w => do
      let h ← evalCert f (.E) w
      return liftReturn (10) (6) h (fun r => pre Y r) (fun g => .v::g)
        (fun r => dB (gTape w) r) (fun g r => restoreV (gTape g) r)
    | .D,.c::w => some ⟨19,.u::w,fun r => dC (gTape w) r⟩
    | .D,.b::w => some ⟨7,.c::w,fun r => db (gTape w) r⟩
    | .E,[] => some ⟨21,[.v],fun r => eZ r⟩
    | .E,.u::w => do
      let h ← evalCert f (.E) w
      return liftReturn (8) (6) h (fun r => pre Y r) (fun g => .v::g)
        (fun r => eU (gTape w) r) (fun g r => restoreV (gTape g) r)
    | .E,.v::w => do
      let h ← evalCert f (.E) w
      return liftReturn (10) (6) h (fun r => pre Y r) (fun g => .v::g)
        (fun r => eV (gTape w) r) (fun g r => restoreV (gTape g) r)
    | .E,.capB::w => some ⟨21,.v::.c::w,fun r => eB (gTape w) r⟩
    | .E,.c::w => do
      let h ← evalCert f (.M 0) w
      return liftReturn (8) (0) h (id) (id)
        (fun r => eC (gTape w) r) (fun g r => rfl)
    | .E,.b::w => do
      let h ← evalCert f (.P) w
      return liftReturn (0) (0) h (id) (id)
        (fun r => rfl) (fun g r => rfl)
    | .P,[] => some ⟨79,[.u,.capB],fun r => pZ r⟩
    | .P,.u::w => do
      let h ← evalCert f (.P) w
      return liftReturn (36) (6) h (fun r => pre rawU r) (fun g => .u::g)
        (fun r => pU (gTape w) r) (fun g r => restoreU (gTape g) r)
    | .P,.v::w => do
      let h ← evalCert f (.D) w
      return liftReturn (44) (12) h (fun r => pre rawUV r) (fun g => .u::.v::g)
        (fun r => pV (gTape w) r) (fun g r => restoreUV (gTape g) r)
    | .P,.capB::w => do
      let h ← evalCert f (.D) w
      return liftReturn (56) (14) h (fun r => pre rawUB r) (fun g => .u::.capB::g)
        (fun r => pB (gTape w) r) (fun g r => restoreUB (gTape g) r)
    | .P,.b::w => do
      let h ← evalCert f (.D) w
      return liftReturn (32) (10) h (fun r => pre rawUb r) (fun g => .u::.b::g)
        (fun r => pb (gTape w) r) (fun g r => restoreUb (gTape g) r)
    | .M k,[] => some ⟨73+22*k,List.replicate (k+2) Tok.v ++ [.c],fun r => by rw [tape_vs]; exact mZ k r⟩
    | .M k,.u::w => do
      let h ← evalCert f (.M (k+1)) w
      return liftReturn (8) (0) h (id) (id)
        (fun r => by rw [entry,entry,NestedFatal.pre_repeat_succ]; exact NestedFatal.markedU (gTape w) (pre (repeats X k) (pre Y r))) (fun g r => rfl)
    | .M k,.v::w => do
      let h ← evalCert f (.M 0) w
      return liftReturn (24+16*k) (6*(k+1)) h (fun r => pre (repeats Y (k+1)) r) (fun g => List.replicate (k+1) Tok.v ++ g)
        (fun r => by
              rw [show 24+16*k = 14+6*k+2+10*k+8 by omega]
              change run _ (d (cons true (pre V (gTape w))) (pre (repeats X k) (pre Y r))) =
                some (d (cons true (gTape w)) (pre Y (pre (repeats Y (k+1)) r)))
              rw [← NestedFatal.pre_repeat_succ_right Y k r]
              exact NestedFatal.markedV_flush k (gTape w) r) (fun g r => by rw [tape_vs]; exact restoreVs (k+1) (gTape g) r)
    | .M k,.c::w => none
    | .P,.c::w => do
      let h ← evalCert f .E w
      let g ← evalCert f .D h.out
      if hb : bLead g.out = true then
        return ⟨39+h.ticks+2+g.ticks+8,addFour g.out,fun r => by
          rw [(addFour_props g.out hb).1]
          exact run_comp (run_comp (run_comp (run_comp (pC (gTape w) r)
            (h.sound (pre oddCarry r))) (carryOddExit (gTape h.out) r))
            (g.sound (pre rawA4 r))) (restoreA4 (gTape g.out) r)⟩
      else none
    | .M k,.capB::w => do
      let h ← evalCert f .P w
      let g ← evalCert f .E h.out
      return ⟨5+h.ticks+(4+16*k)+g.ticks+6*(k+1),List.replicate (k+1) Tok.v ++ g.out,fun r => by
        rw [tape_vs]
        exact run_comp (run_comp (run_comp (run_comp (mB (gTape w) (pre (repeats X k) (pre Y r)))
          (h.sound (pre [false,true,true] (pre (repeats X k) (pre Y r)))))
          (markedOddExit k (gTape h.out) r)) (g.sound (pre (repeats Y (k+1)) r)))
          (restoreVs (k+1) (gTape g.out) r)⟩
    | .M k,.b::w => do
      let h ← evalCert f .E w
      let g ← evalCert f .E h.out
      return ⟨7+h.ticks+(4+16*k)+g.ticks+6*(k+1),List.replicate (k+1) Tok.v ++ g.out,fun r => by
        rw [tape_vs]
        exact run_comp (run_comp (run_comp (run_comp (mb (gTape w) (pre (repeats X k) (pre Y r)))
          (h.sound (pre [false,true,true] (pre (repeats X k) (pre Y r)))))
          (markedOddExit k (gTape h.out) r)) (g.sound (pre (repeats Y (k+1)) r)))
          (restoreVs (k+1) (gTape g.out) r)⟩

def evalData (fuel : Nat) (p : Scan) (w : List Tok) : Option (Nat × List Tok) :=
  (evalCert fuel p w).map fun h => (h.ticks,h.out)

theorem evalData_sound (fuel : Nat) (p : Scan) (w g : List Tok) (n : Nat)
    (h : evalData fuel p w = some (n,g)) :
    ∀ r, run n (entry p w r) = some (a (gTape g) r) := by
  unfold evalData at h
  cases e : evalCert fuel p w with
  | none => simp [e] at h
  | some c =>
    simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨hn,hg⟩
    rw [← hn,← hg]
    exact c.sound

#print axioms evalData_sound
end Grammar
end F368
