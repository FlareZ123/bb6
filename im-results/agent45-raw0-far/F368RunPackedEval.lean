import F368RunPackedLift
namespace F368.Grammar.RunPacked
open Rise
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def bitsRev : Nat → Nat → List Bool
  | 0,_ => []
  | n+1,p => p.testBit 0 :: bitsRev n (p >>> 1)

def Reg.decode (r : Reg) : List Bool := (bitsRev r.len r.code).reverse

theorem bitsRev_word (w : List Bool) : bitsRev w.length (polyWord w) = w.reverse := by
  induction w using F368.snocInduction with
  | h0 => rfl
  | h w b ih =>
    rw [List.length_append,polyWord_append,List.reverse_append]
    simp only [List.length_singleton,List.reverse_singleton]
    have hv : polyValue 0 [b] = b.toNat := by cases b <;> rfl
    rw [hv]
    change bitsRev (w.length+1) ((polyWord w <<< 1) ^^^ b.toNat) = [b] ++ w.reverse
    have hb : ((polyWord w <<< 1) ^^^ b.toNat).testBit 0 = b := by cases b <;> simp
    have hq : (((polyWord w <<< 1) ^^^ b.toNat) >>> 1) = polyWord w := by
      rw [Nat.shiftRight_xor_distrib,Nat.shiftLeft_shiftRight]
      cases b <;> simp
    rw [bitsRev,hb,hq,ih]
    rfl

theorem Reg.decode_rel {r : Reg} {w : List Bool} (hr : r.rel w) : r.decode=w := by
  obtain ⟨h1,h2⟩ := hr
  rw [Reg.decode,h1,h2,bitsRev_word,List.reverse_reverse]

inductive Anom where
  | B | C | b
  deriving DecidableEq, Repr

def Anom.tok : Anom → Tok
  | .B => .capB | .C => .c | .b => .b

inductive RW where
  | endRun (r : Reg)
  | seg (r : Reg) (x : Anom) (t : RW)
  deriving DecidableEq, Repr

def RW.empty : RW := .endRun Reg.empty
instance : Inhabited RW := ⟨RW.empty⟩

def RW.prefix : RW → Reg
  | .endRun r => r | .seg r _ _ => r

def RW.rest : RW → Option (Anom × RW)
  | .endRun _ => none | .seg _ x t => some (x,t)

def RW.prepend (r : Reg) : RW → RW
  | .endRun s => .endRun (r.append s)
  | .seg s x t => .seg (r.append s) x t

def RW.anom (x : Anom) (t : RW) : RW := .seg Reg.empty x t

def RW.decode : RW → List Tok
  | .endRun r => regTokens r.decode
  | .seg r x t => regTokens r.decode ++ x.tok :: t.decode

inductive Rep : RW → List Tok → Prop where
  | endRun : r.rel w → Rep (.endRun r) (regTokens w)
  | seg : r.rel w → Rep t u → Rep (.seg r x t) (regTokens w ++ x.tok::u)

theorem Rep.empty : Rep RW.empty [] := .endRun Reg.empty_rel

theorem Rep.decode {r : RW} {w : List Tok} (h : Rep r w) : r.decode=w := by
  induction h with
  | endRun hr => simp [RW.decode,Reg.decode_rel hr]
  | seg hr ht ih => simp [RW.decode,Reg.decode_rel hr,ih]

theorem regTokens_append (u v : List Bool) : regTokens (u++v) = regTokens u ++ regTokens v := by simp [regTokens]

theorem Rep.prepend {r : Reg} {v : List Bool} {w : RW} {t : List Tok} (hr : r.rel v) (hw : Rep w t) :
    Rep (w.prepend r) (regTokens v ++ t) := by
  cases hw with
  | endRun h =>
    rw [← regTokens_append]
    exact Rep.endRun (Reg.append_rel hr h)
  | seg h ht =>
    rw [← List.append_assoc,← regTokens_append]
    exact Rep.seg (Reg.append_rel hr h) ht

theorem Rep.anom {x : Anom} {w : RW} {t : List Tok} (h : Rep w t) : Rep (RW.anom x w) (x.tok::t) :=
  Rep.seg Reg.empty_rel h

def RW.cons (x : Tok) (t : RW) : RW :=
  match x with
  | .u => t.prepend (Reg.U 1)
  | .v => t.prepend (Reg.V 1)
  | .capB => RW.anom .B t
  | .c => RW.anom .C t
  | .b => RW.anom .b t

def encode : List Tok → RW
  | [] => RW.empty
  | x::w => (encode w).cons x

theorem encode_rep (w : List Tok) : Rep (encode w) w := by
  induction w with
  | nil => exact Rep.empty
  | cons x w ih =>
    cases x
    · exact Rep.prepend (Reg.U_rel 1) ih
    · exact Rep.prepend (Reg.V_rel 1) ih
    · exact Rep.anom (x:=.B) ih
    · exact Rep.anom (x:=.C) ih
    · exact Rep.anom (x:=.b) ih

def RW.normalize : RW → RW
  | .endRun _ => RW.empty
  | .seg _ x t => RW.anom x t

theorem split_reg (v : List Bool) (w : List Tok) :
    (splitBlocks (regTokens v ++ w)).2 = (splitBlocks w).2 := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simpa [regTokens,regTok,splitBlocks] using ih

theorem Rep.normalize {r : RW} {w : List Tok} (h : Rep r w) : Rep r.normalize (splitBlocks w).2 := by
  cases h with
  | endRun hr =>
    change Rep RW.empty (splitBlocks (regTokens _) ).2
    rw [← List.append_nil (regTokens _),split_reg]
    exact Rep.empty
  | seg hr ht =>
    rw [split_reg]
    rename_i r v t u x
    cases u <;> exact Rep.anom ht

def add4R (r : RW) : Option RW :=
  if bLead r.decode then some (encode (addFour r.decode)) else none

theorem add4R_sound {r g : RW} {w : List Tok} (hr : Rep r w) (h : add4R r = some g) :
    bLead w = true ∧ Rep g (addFour w) := by
  unfold add4R at h
  rw [hr.decode] at h
  split at h
  · rename_i hb
    simp only [Option.some.injEq] at h
    subst g
    exact ⟨hb,encode_rep _⟩
  · contradiction

inductive Core where
  | D | E | P | M
  deriving DecidableEq

def Core.scan : Core → Scan
  | .D => .D | .E => .E | .P => .P | .M => .M 0

def corePhase (p : Bool) : Core := if p then .P else .D

def base (rec : Core → RW → Option RW) (p : Core) : Option (Anom × RW) → Option RW
  | none => some (match p with
    | .D | .E => .endRun (Reg.V 1)
    | .P => (RW.anom .B RW.empty).prepend (Reg.U 1)
    | .M => (RW.anom .C RW.empty).prepend (Reg.V 2))
  | some (x,t) =>
    match p,x with
    | .D,.B => (rec .E t).map (RW.prepend (Reg.V 1))
    | .D,.C => some (t.prepend (Reg.U 1))
    | .D,.b => some (RW.anom .C t)
    | .E,.B => some ((RW.anom .C t).prepend (Reg.V 1))
    | .E,.C => rec .M t
    | .E,.b => rec .P t
    | .P,.B => (rec .D t).map (fun g => (RW.anom .B g).prepend (Reg.U 1))
    | .P,.b => (rec .D t).map (fun g => (RW.anom .b g).prepend (Reg.U 1))
    | .P,.C => do
      let h ← rec .E t
      let g ← rec .D h
      add4R g
    | .M,.B => do
      let h ← rec .P t
      (rec .E h).map (RW.prepend (Reg.V 1))
    | .M,.b => do
      let h ← rec .E t
      (rec .E h).map (RW.prepend (Reg.V 1))
    | .M,.C => none

def evalFast : Nat → Core → RW → Option RW
  | 0,_,_ => none
  | f+1,p,w =>
    match p with
    | .D | .P => do
      let (q,r) ← w.prefix.scan (p==.P)
      (base (evalFast f) (corePhase q) w.rest).map (RW.prepend r)
    | .E | .M => (base (evalFast f) p w.rest).map (RW.prepend (Reg.V w.prefix.len))

def RestRep : Option (Anom × RW) → List Tok → Prop
  | none,w => w=[]
  | some (x,t),w => ∃ u, w=x.tok::u ∧ Rep t u

theorem rep_split {r : RW} {w : List Tok} (h : Rep r w) :
    ∃ v t, r.prefix.rel v ∧ RestRep r.rest t ∧ w=regTokens v++t := by
  cases h with
  | endRun h => exact ⟨_,[],h,rfl,by simp⟩
  | seg h ht => exact ⟨_,_,h,⟨_,rfl,ht⟩,rfl⟩

theorem base_sound (rec : Core → RW → Option RW)
    (hrec : ∀ p r w g, Rep r w → rec p r = some g → ∃ v, Rep g v ∧ Out p.scan w v)
    {p : Core} {r : Option (Anom × RW)} {w : List Tok} {g : RW}
    (hr : RestRep r w) (h : base rec p r = some g) : ∃ v, Rep g v ∧ Out p.scan w v := by
  cases r with
  | none =>
    change w=[] at hr
    subst w
    cases p <;> simp only [base,Option.some.injEq] at h <;> subst g
    · exact ⟨_,Rep.endRun (Reg.V_rel 1),Out.dZ⟩
    · exact ⟨_,Rep.endRun (Reg.V_rel 1),Out.eZ⟩
    · exact ⟨_,Rep.prepend (Reg.U_rel 1) (Rep.anom (x:=.B) Rep.empty),Out.pZ⟩
    · exact ⟨_,Rep.prepend (Reg.V_rel 2) (Rep.anom (x:=.C) Rep.empty),Out.mZ⟩
  | some z =>
    obtain ⟨x,t⟩ := z
    obtain ⟨u,rfl,ht⟩ := hr
    cases p <;> cases x <;> simp only [base,Option.some.injEq,Option.map_eq_some_iff,bind,Option.bind_eq_some_iff] at h
    case D.B =>
      obtain ⟨a,ha,rfl⟩ := h
      obtain ⟨v,hv,ho⟩ := hrec .E t u a ht ha
      exact ⟨_,Rep.prepend (Reg.V_rel 1) hv,Out.dB ho⟩
    case D.C => subst g; exact ⟨_,Rep.prepend (Reg.U_rel 1) ht,Out.dC⟩
    case D.b => subst g; exact ⟨_,Rep.anom (x:=.C) ht,Out.db⟩
    case E.B => subst g; exact ⟨_,Rep.prepend (Reg.V_rel 1) (Rep.anom (x:=.C) ht),Out.eB⟩
    case E.C =>
      obtain ⟨v,hv,ho⟩ := hrec .M t u g ht h
      exact ⟨v,hv,Out.eC ho⟩
    case E.b =>
      obtain ⟨v,hv,ho⟩ := hrec .P t u g ht h
      exact ⟨v,hv,Out.eb ho⟩
    case P.B =>
      obtain ⟨a,ha,rfl⟩ := h
      obtain ⟨v,hv,ho⟩ := hrec .D t u a ht ha
      exact ⟨_,Rep.prepend (Reg.U_rel 1) (Rep.anom (x:=.B) hv),Out.pB ho⟩
    case P.b =>
      obtain ⟨a,ha,rfl⟩ := h
      obtain ⟨v,hv,ho⟩ := hrec .D t u a ht ha
      exact ⟨_,Rep.prepend (Reg.U_rel 1) (Rep.anom (x:=.b) hv),Out.pb ho⟩
    case P.C =>
      obtain ⟨a,ha,b,hb,hc⟩ := h
      obtain ⟨v,hv,ho⟩ := hrec .E t u a ht ha
      obtain ⟨z,hz,ho'⟩ := hrec .D a v b hv hb
      obtain ⟨hlead,hout⟩ := add4R_sound hz hc
      exact ⟨_,hout,Out.pC ho ho' hlead⟩
    case M.B =>
      obtain ⟨a,ha,b,hb,rfl⟩ := h
      obtain ⟨v,hv,ho⟩ := hrec .P t u a ht ha
      obtain ⟨z,hz,ho'⟩ := hrec .E a v b hv hb
      exact ⟨_,Rep.prepend (Reg.V_rel 1) hz,Out.mB ho ho'⟩
    case M.b =>
      obtain ⟨a,ha,b,hb,rfl⟩ := h
      obtain ⟨v,hv,ho⟩ := hrec .E t u a ht ha
      obtain ⟨z,hz,ho'⟩ := hrec .E a v b hv hb
      exact ⟨_,Rep.prepend (Reg.V_rel 1) hz,Out.mb ho ho'⟩
    case M.C => contradiction

theorem regTokens_V (n : Nat) : regTokens (List.replicate n true) = List.replicate n Tok.v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Tok.v :: regTokens (List.replicate n true) = Tok.v :: List.replicate n Tok.v
    rw [ih]

theorem evalFast_sound {f : Nat} {p : Core} {r g : RW} {w : List Tok}
    (hr : Rep r w) (he : evalFast f p r = some g) : ∃ v, Rep g v ∧ Out p.scan w v := by
  induction f generalizing p r g w with
  | zero => contradiction
  | succ f ih =>
    obtain ⟨u,t,hreg,hrest,rfl⟩ := rep_split hr
    have hrec : ∀ p r w g, Rep r w → evalFast f p r = some g → ∃ v, Rep g v ∧ Out p.scan w v := by
      intro p r w g h e; exact ih h e
    cases p
    case D =>
      simp only [evalFast,bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at he
      obtain ⟨⟨q,rr⟩,hscan,a,ha,rfl⟩ := he
      have hs : r.prefix.scan false = some (q,rr) := hscan
      obtain ⟨hq,hrr⟩ := Reg.scan_rel hreg hs
      obtain ⟨v,hv,ho⟩ := base_sound _ hrec hrest ha
      rw [hq] at ho
      have hphase : (corePhase (blockScan false u).phase).scan = scanPhase (blockScan false u).phase := by cases (blockScan false u).phase <;> rfl
      rw [hphase] at ho
      exact ⟨_,Rep.prepend hrr hv,out_regular false u t v ho⟩
    case P =>
      simp only [evalFast,bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at he
      obtain ⟨⟨q,rr⟩,hscan,a,ha,rfl⟩ := he
      have hs : r.prefix.scan true = some (q,rr) := hscan
      obtain ⟨hq,hrr⟩ := Reg.scan_rel hreg hs
      obtain ⟨v,hv,ho⟩ := base_sound _ hrec hrest ha
      rw [hq] at ho
      have hphase : (corePhase (blockScan true u).phase).scan = scanPhase (blockScan true u).phase := by cases (blockScan true u).phase <;> rfl
      rw [hphase] at ho
      exact ⟨_,Rep.prepend hrr hv,out_regular true u t v ho⟩
    case E =>
      simp only [evalFast,Option.map_eq_some_iff] at he
      obtain ⟨a,ha,rfl⟩ := he
      obtain ⟨v,hv,ho⟩ := base_sound _ hrec hrest ha
      have hp := Rep.prepend (Reg.V_rel r.prefix.len) hv
      rw [regTokens_V] at hp
      exact ⟨_,hp,by rw [hreg.1]; exact out_E_regular u t v ho⟩
    case M =>
      simp only [evalFast,Option.map_eq_some_iff] at he
      obtain ⟨a,ha,rfl⟩ := he
      obtain ⟨v,hv,ho⟩ := base_sound _ hrec hrest ha
      have hp := Rep.prepend (Reg.V_rel r.prefix.len) hv
      rw [regTokens_V] at hp
      exact ⟨_,hp,by rw [hreg.1]; simpa [Core.scan] using out_M_regular u t v 0 ho⟩

def nextFast (p : Bool) (w : RW) : Option RW := (evalFast 128 (corePhase p) w).map RW.normalize

theorem nextFast_sound {p : Bool} {r g : RW} {w : List Tok} (hr : Rep r w) (h : nextFast p r = some g) :
    ∃ v, Out (scanPhase p) w v ∧ Rep g (splitBlocks v).2 := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨v,hv,ho⟩ := evalFast_sound hr ha
  have hp : (corePhase p).scan = scanPhase p := by cases p <;> rfl
  rw [hp] at ho
  exact ⟨v,ho,hv.normalize⟩

#print axioms nextFast_sound
end F368.Grammar.RunPacked
