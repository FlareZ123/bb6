import Raw56LE17557Synchronization
import Raw56LE17557RankedTriads

/-! Source bridge for the all-level annotated epoch proof. Extra trailing
blank cells are semantically invisible, proved at the primitive-step level. -/
namespace BB6.Agent11Raw56.LE17557Source
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent1Raw56.LE17557Base
open BB6.Agent1Raw56.LE17557FrameSchedule
open BB6.Agent1Raw56.LE17557ActionGrammar
open BB6.Agent1Raw56.LE17557FrameMachine
open BB6.Agent1Raw56.LE17557LocalSweeps
open BB6.Agent1Raw56.LE17557RankedTriads
open BB6.Agent11Raw56.LE17557Synchronization

abbrev O (n : Nat) := rep [true] n
abbrev Zs (n : Nat) := rep [false] n

def TapeEq (a b : List Bool) : Prop := ∀ i, a.getD i false = b.getD i false

theorem TapeEq.refl (a : List Bool) : TapeEq a a := fun _ => rfl
theorem TapeEq.symm {a b : List Bool} (h : TapeEq a b) : TapeEq b a := fun i => (h i).symm
theorem TapeEq.trans {a b c : List Bool} (h : TapeEq a b) (g : TapeEq b c) : TapeEq a c :=
  fun i => (h i).trans (g i)
theorem TapeEq.cons (x : Bool) {a b : List Bool} (h : TapeEq a b) : TapeEq (x::a) (x::b) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

theorem TapeEq.prefix (v : List Bool) {a b : List Bool} (h : TapeEq a b) : TapeEq (v++a) (v++b) := by
  induction v with
  | nil => exact h
  | cons x v ih => exact ih.cons x

theorem TapeEq.head {a b : List Bool} (h : TapeEq a b) : a.headD false = b.headD false := by
  have hh := h 0
  cases a <;> cases b <;> exact hh

theorem TapeEq.tail {a b : List Bool} (h : TapeEq a b) : TapeEq a.tail b.tail := by
  intro i
  have hh := h (i+1)
  cases a <;> cases b <;> exact hh

theorem zeros_blank (n : Nat) : TapeEq (Zs n) [] := by
  induction n with
  | zero => exact TapeEq.refl _
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

def EqZ (a b : Z0) : Prop := a.q = b.q ∧ TapeEq a.l b.l ∧ TapeEq a.r b.r

theorem EqZ.refl (z : Z0) : EqZ z z := ⟨rfl,TapeEq.refl _,TapeEq.refl _⟩
theorem EqZ.symm {a b : Z0} (h : EqZ a b) : EqZ b a := ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
theorem EqZ.trans {a b c : Z0} (h : EqZ a b) (g : EqZ b c) : EqZ a c :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

theorem EqZ.move {a b : Z0} (h : EqZ a b) (mv : Move) : EqZ (move0 mv a) (move0 mv b) := by
  rcases h with ⟨hq,hl,hr⟩
  cases hm : mv.right with
  | false =>
    unfold move0
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl,hl.tail,hr.cons mv.write⟩
  | true =>
    have hh := hr.head
    unfold move0
    simp only [hm, ↓reduceIte]
    refine ⟨rfl,?_,hr.tail⟩
    rw [hh]
    exact (hl.tail.cons mv.write).cons _

theorem step_transfer (pm : PartialMachine) {a b a' : Z0}
    (he : EqZ a b) (h : step0 pm a = some a') :
    ∃ b', step0 pm b = some b' ∧ EqZ a' b' := by
  have hq := he.1
  have hh := he.2.1.head
  unfold step0 at h ⊢
  rw [← hq, ← hh]
  cases hm : (pm (a.q,a.l.headD false)).bind id with
  | none => rw [hm] at h; contradiction
  | some mv =>
    rw [hm] at h
    simp only [Option.map_some,Option.some.injEq] at h
    subst a'
    exact ⟨move0 mv b,rfl,he.move mv⟩

theorem run_transfer (pm : PartialMachine) (n : Nat) {a b a' : Z0}
    (he : EqZ a b) (h : run0 pm n a = some a') :
    ∃ b', run0 pm n b = some b' ∧ EqZ a' b' := by
  induction n generalizing a b a' with
  | zero =>
    simp [run0] at h
    subst a'
    exact ⟨b,rfl,he⟩
  | succ n ih =>
    cases hs : step0 pm a with
    | none => simp [run0,hs] at h
    | some c =>
      obtain ⟨d,hd,he'⟩ := step_transfer pm he hs
      have h' : run0 pm n c = some a' := by simpa [run0,hs] using h
      obtain ⟨b',hb',he''⟩ := ih he' h'
      exact ⟨b',by simpa [run0,hd] using hb',he''⟩

def encodeLeft : Left → List Bool
  | [] => []
  | .hits w :: l => Zs (lowCost w) ++ encodeLeft l
  | .ones n :: l => O (2*n) ++ encodeLeft l

def encodeTail : Tail → List Bool
  | [] => []
  | (g,c)::t => Zs (2*g+1) ++ O c ++ encodeTail t

def encodeRight (c : LE17557Synchronization.Config) : List Bool :=
  O (2*c.first) ++ [false] ++ O c.second ++ encodeTail c.tail

def encode (c : LE17557Synchronization.Config) : Z0 := ⟨0,false :: encodeLeft c.left,encodeRight c⟩

theorem encode_addHits (w : List Bool) (l : Left) :
    encodeLeft (addHits w l) = Zs (lowCost w) ++ encodeLeft l := by
  cases w <;> rfl

theorem carry_encode {l : Left} {d : Nat} {out : Left} (h : CarryLeft l d out) :
    encodeLeft l = O (2*d) ++ false :: encodeLeft out := by
  induction h with
  | hit w l =>
    rw [encode_addHits]
    simp only [encodeLeft,lowCost_cons,hitCost,Nat.mul_zero,rep_add]
    rfl
  | @ones n l d out h ih =>
    simp only [encodeLeft,ih,Nat.mul_add,rep_add,List.append_assoc]

theorem B_encode (w : List Bool) (l : Left) :
    false :: encodeLeft (.hits (true::w)::l) = Zs 8 ++ encodeLeft (addHits w l) := by
  rw [encode_addHits]
  simp only [encodeLeft,lowCost_cons,hitCost,rep_add]
  rfl

/-- Isolate the two zeros inspected by a macro. At a finite right gap
    this is an exact split; at the terminal run the zeros are implicit. -/
theorem tail_split (t : Tail) (hg : gapOK t) :
    ∃ z R, TapeEq (encodeTail t) (Zs (z+2) ++ R) ∧
      TapeEq (encodeTail (shrink t)) (Zs z ++ R) := by
  cases t with
  | nil => exact ⟨0,[],(zeros_blank 2).symm,TapeEq.refl _⟩
  | cons h t =>
    rcases h with ⟨g,c⟩
    have hg' : 1 ≤ g := hg
    let z := 2*g-1
    refine ⟨z,O c ++ encodeTail t,?_,?_⟩
    · have h : z+2 = 2*g+1 := by dsimp [z]; omega
      rw [h]
      simp only [encodeTail,List.append_assoc]
      exact TapeEq.refl _
    · have h : z = 2*(g-1)+1 := by dsimp [z]; omega
      rw [h]
      simp only [shrink,encodeTail,List.append_assoc]
      exact TapeEq.refl _

/-- A source macro executes from any equivalent input. The result is
    equivalent to the encoding of the successor, with a positive cost. -/
theorem step_sound {a : Action} {s t : LE17557Synchronization.Config} (h : Step a s t) {v : Z0}
    (he : EqZ v (encode s)) : ∃ n v', 0 < n ∧ run0 p n v = some v' ∧ EqZ v' (encode t) := by
  cases h with
  | normal r x c l t hx hc hg =>
    obtain ⟨z,R,hin,hout⟩ := tail_split t hg
    let A := 2*x-1
    let C := c-1
    have ha : A+1=2*x := by dsimp [A]; omega
    have ha' : A+3=2*(x+1) := by dsimp [A]; omega
    have hc' : C+1=c := by dsimp [C]; omega
    have hc'' : C+6=c+5 := by dsimp [C]; omega
    have hr := A_ranked_normal r A C z (encodeLeft l) R
    rw [ha,ha',hc',hc''] at hr
    have hinput : EqZ
        ⟨0,false::encodeLeft l,O (2*x) ++ [false] ++ O (normalB r) ++ [false] ++ O c ++ Zs (z+2) ++ R⟩
        (encode ⟨l,x,normalB r,(0,c)::t⟩) := by
      refine ⟨rfl,TapeEq.refl _,?_⟩
      simp only [encode,encodeRight,encodeTail,Nat.mul_zero,Nat.zero_add,List.append_assoc]
      simpa only [show Zs 1 = [false] by rfl,List.append_assoc] using hin.symm.prefix (O (2*x) ++ [false] ++ O (normalB r) ++ [false] ++ O c)
    obtain ⟨v',hv',he'⟩ := run_transfer p _ (hinput.trans he.symm) hr
    refine ⟨_,v',by omega,hv',he'.symm.trans ?_⟩
    refine ⟨rfl,?_,?_⟩
    · simp only [encode,encodeLeft,rep,List.append_assoc]
      exact TapeEq.refl _
    · simp only [encode,encodeRight,List.append_assoc]
      exact hout.symm.prefix ([true,true,false] ++ O (c+5))
  | b x b w l t hx hb hg =>
    obtain ⟨z,R,hin,hout⟩ := tail_split t hg
    let A := 2*x-2
    let B := b-1
    have ha : A+2=2*x := by dsimp [A]; omega
    have ha' : A+1=2*(x-1)+1 := by dsimp [A]; omega
    have hb' : B+1=b := by dsimp [B]; omega
    have hb'' : B+4=b+3 := by dsimp [B]; omega
    have hr := B_triad A B z (encodeLeft (addHits w l)) R
    rw [ha,ha',hb',hb''] at hr
    have hinput : EqZ
        ⟨0,Zs 8 ++ encodeLeft (addHits w l),O (2*x) ++ [false] ++ O b ++ Zs (z+2) ++ R⟩
        (encode ⟨.hits (true::w)::l,x,b,t⟩) := by
      refine ⟨rfl,?_,?_⟩
      · rw [← B_encode]; exact TapeEq.refl _
      · simp only [encode,encodeRight,List.append_assoc]
        simpa only [List.append_assoc] using hin.symm.prefix (O (2*x) ++ [false] ++ O b)
    obtain ⟨v',hv',he'⟩ := run_transfer p _ (hinput.trans he.symm) hr
    refine ⟨_,v',by omega,hv',he'.symm.trans ?_⟩
    refine ⟨rfl,TapeEq.refl _,?_⟩
    simp only [encode,encodeRight,encodeTail,List.append_assoc]
    simpa only [show O (2*1) = [true,true] by rfl,List.append_assoc,List.cons_append,List.nil_append] using hout.symm.prefix ([true,true,false] ++ O 5 ++ Zs (2*(x-1)+1) ++ O (b+3))
  | carry x c d l out t hx hc hg hl =>
    obtain ⟨z,R,hin,hout⟩ := tail_split t hg
    let A := 2*x-1
    let C := c-1
    have ha : A+1=2*x := by dsimp [A]; omega
    have ha' : A+2*d+5=2*(x+d+2) := by dsimp [A]; omega
    have hc' : C+1=c := by dsimp [C]; omega
    have hc'' : C+6=c+5 := by dsimp [C]; omega
    have hr := A_triad_carry A (2*d) C z (encodeLeft out) R
    rw [ha,ha',hc',hc''] at hr
    have hinput : EqZ
        ⟨0,false::O (2*d)++false::encodeLeft out,O (2*x) ++ [false] ++ O 5 ++ [false] ++ O c ++ Zs (z+2) ++ R⟩
        (encode ⟨l,x,5,(0,c)::t⟩) := by
      refine ⟨rfl,?_,?_⟩
      · simp only [encode,carry_encode hl]
        exact TapeEq.refl _
      · simp only [encode,encodeRight,encodeTail,Nat.mul_zero,Nat.zero_add,List.append_assoc]
        simpa only [show Zs 1 = [false] by rfl,List.append_assoc] using hin.symm.prefix (O (2*x) ++ [false] ++ O 5 ++ [false] ++ O c)
    obtain ⟨v',hv',he'⟩ := run_transfer p _ (hinput.trans he.symm) hr
    refine ⟨_,v',by omega,hv',he'.symm.trans ?_⟩
    refine ⟨rfl,TapeEq.refl _,?_⟩
    simp only [encode,encodeRight,List.append_assoc]
    simpa only [List.append_assoc] using hout.symm.prefix (O (2*(x+d+2)) ++ [false] ++ O (c+5))

theorem trace_sound {w : List Action} {s t : LE17557Synchronization.Config} (h : Trace w s t)
    {v : Z0} (he : EqZ v (encode s)) :
    ∃ n v', w.length ≤ n ∧ run0 p n v = some v' ∧ EqZ v' (encode t) := by
  induction h generalizing v with
  | nil => exact ⟨0,v,by simp,rfl,he⟩
  | cons hs ht ih =>
    obtain ⟨n,v',hn,hv',he'⟩ := step_sound hs he
    obtain ⟨k,v'',hk,hv'',he''⟩ := ih he'
    exact ⟨n+k,v'',by simp; omega,join0 hv' hv'',he''⟩

theorem start_encode (k : Nat) : EqZ (encode (LE17557Synchronization.start k)) (checkpoint (k+2)) := by
  have h : 2 ≤ 2^(k+1) := by
    have h' : 2^1 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h'
  have he : 2*(2^(k+1)-1) = 2^(k+2)-2 := by
    have hs : 2^(k+2) = 2^(k+1)*2 := Nat.pow_succ 2 (k+1)
    rw [hs]; omega
  refine ⟨rfl,?_,?_⟩
  · simp only [encode,LE17557Synchronization.start,encode_addHits,encodeLeft,List.append_nil]
    exact zeros_blank (lowCost (rootHits k)+1)
  · simp only [encode,encodeRight,LE17557Synchronization.start,checkpoint,encodeTail,he,ones,Nat.mul_zero,Nat.zero_add,List.append_nil,List.append_assoc]
    exact TapeEq.refl _

theorem finish_encode (k : Nat) : EqZ (encode (LE17557Synchronization.finish k)) (checkpoint (k+3)) := by
  have h : 2 ≤ 2^(k+2) := by
    have h' : 2^1 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h'
  have he : 2*(2^(k+2)-1) = 2^(k+3)-2 := by
    have hs : 2^(k+3) = 2^(k+2)*2 := Nat.pow_succ 2 (k+2)
    rw [hs]; omega
  refine ⟨rfl,zeros_blank 1,?_⟩
  simp only [encode,encodeRight,LE17557Synchronization.finish,checkpoint,encodeTail,he,ones,Nat.mul_zero,Nat.zero_add,List.append_nil,List.append_assoc]
  exact TapeEq.refl _

theorem epoch_grows (k : Nat) {v : Z0} (he : EqZ v (checkpoint (k+2))) :
    ∃ n v', 0 < n ∧ run0 p n v = some v' ∧ EqZ v' (checkpoint (k+3)) := by
  obtain ⟨n,v',hn,hv',he'⟩ := trace_sound (epoch_trace k) (he.trans (start_encode k).symm)
  rw [actionEpoch_length] at hn
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  exact ⟨n,v',by omega,hv',he'.trans (finish_encode k)⟩

theorem arbitrary_live (k : Nat) :
    ∃ n v, k ≤ n ∧ run0 p n ⟨0,[],[]⟩ = some v ∧ EqZ v (checkpoint (k+2)) := by
  induction k with
  | zero => exact ⟨59,checkpoint 2,by decide,entryC2,EqZ.refl _⟩
  | succ k ih =>
    obtain ⟨n,v,hn,hv,he⟩ := ih
    obtain ⟨d,v',hd,hv',he'⟩ := epoch_grows k he
    exact ⟨n+d,v',by omega,join0 hv hv',he'⟩

/-- Every compatible completion of the exact Raw56 leaf 17557 is nonhalting. -/
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,v,ht,hr,_⟩ := arbitrary_live n
  have hz : (Agent50Zipper.zrun p t BB6Coverage.Agent31Pump.start).map project = some v :=
    (run_project p t BB6Coverage.Agent31Pump.start).trans hr
  cases h : Agent50Zipper.zrun p t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := Agent50Zipper.zrun_sound p m hm t BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms run_transfer
#print axioms step_sound
#print axioms trace_sound
#print axioms epoch_grows
#print axioms never
end BB6.Agent11Raw56.LE17557Source
