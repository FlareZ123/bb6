import F22P111WordSafety
import F02CorrelatedProof
namespace BB6.Agent10F22P111WordMachine
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F22P111WordSafety
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent : PartialMachine := forgetHaltRows (literal [
    some ⟨true,true,1⟩, some ⟨false,false,5⟩,
    some ⟨true,true,2⟩, some ⟨false,true,1⟩,
    some ⟨false,true,3⟩, some ⟨false,true,5⟩,
    some ⟨true,false,4⟩, some ⟨true,false,5⟩,
    some ⟨false,false,0⟩, none,
    some ⟨true,false,0⟩, some ⟨true,true,4⟩])

def B (L R : W) : Z0 := ⟨1,R.headD false::true::L,R.tail⟩
def A (L R : W) : Z0 := ⟨0,true::L,R⟩

def frameLeft : Nat → W
  | 0 => [false,true,true]
  | 1 => [false,true,false,true]
  | 2 => [true,true]
  | 3 => [true,false,true]
  | 4 => [true]
  | 5 => [true,false,true,true]
  | 6 => [false,true,false,false,true]
  | 7 => [true,false,false,true]
  | 8 => [false,true]
  | 9 => [true,false,false,false,true]
  | _ => []

def stack : List Nat → W
  | [] => []
  | f::fs => frameLeft f ++ stack fs

def target (a : Act) (L R : W) : Z0 :=
  match a with
  | .ret out => A L (out++R)
  | .call out => B L (out++R)
  | .pushF out f => B (frameLeft f++L) (out++R)
  | .bad => B L R

theorem rule_live (r : Rule) (hr : r ∈ rules) (hn : r.2 ≠ .bad) (L R : W) :
    Live parent (B L (r.1++R)) (target r.2 L R) := by
  simp only [rules,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact live_exact _ (n:=7) (by decide) (by rfl)
  · exact live_exact _ (n:=7) (by decide) (by rfl)
  · exact live_exact _ (n:=4) (by decide) (by rfl)
  · exact live_exact _ (n:=9) (by decide) (by rfl)
  · exact live_exact _ (n:=7) (by decide) (by rfl)
  · exact live_exact _ (n:=7) (by decide) (by rfl)
  · exact live_exact _ (n:=5) (by decide) (by rfl)
  · exact live_exact _ (n:=9) (by decide) (by rfl)
  · exact live_exact _ (n:=9) (by decide) (by rfl)
  · exact live_exact _ (n:=9) (by decide) (by rfl)
  · exact live_exact _ (n:=6) (by decide) (by rfl)
  · exact live_exact _ (n:=11) (by decide) (by rfl)
  · exact live_exact _ (n:=10) (by decide) (by rfl)
  · exact live_exact _ (n:=10) (by decide) (by rfl)
  · exact live_exact _ (n:=7) (by decide) (by rfl)
  · exact live_exact _ (n:=12) (by decide) (by rfl)
  all_goals exact False.elim (hn rfl)

theorem rule_frame (r : Rule) (hr : r ∈ rules) :
    ∀ out f, r.2 = .pushF out f → f < 10 := by
  simp only [rules,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro out f he <;> cases he <;> decide

theorem ret_live (f : Nat) (hf : f<10) (L R : W) :
    Live parent (A (frameLeft f++L) R) (target (retAct f) L R) := by
  have hh : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact live_exact _ (n:=5) (by decide) (by rfl)
  · exact live_exact _ (n:=4) (by decide) (by rfl)
  · exact live_exact _ (n:=6) (by decide) (by rfl)
  · exact live_exact _ (n:=5) (by decide) (by rfl)
  · exact live_exact _ (n:=3) (by decide) (by rfl)
  · exact live_exact _ (n:=8) (by decide) (by rfl)
  · exact live_exact _ (n:=10) (by decide) (by rfl)
  · exact live_exact _ (n:=6) (by decide) (by rfl)
  · exact live_exact _ (n:=2) (by decide) (by rfl)
  · exact live_exact _ (n:=6) (by decide) (by rfl)

theorem ret_frame (f : Nat) (hf : f<10) :
    ∀ out g, retAct f = .pushF out g → g < 10 := by
  have hh : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro out g he <;> cases he <;> decide

theorem end_live (R : W) :
    Live parent (A [] R) (target (retAct 10) [] R) :=
  live_exact _ (n:=3) (by decide) (by rfl)

theorem all7 : ∀ a b c d e f g : Bool,
    rules.any (fun r => r.1.isPrefixOf [a,b,c,d,e,f,g]) = true := by decide +kernel

theorem selectRule (w : W) (hl : 7 ≤ w.length) :
    ∃ r ∈ rules, ∃ v, w = r.1++v := by
  match w with
  | a::b::c::d::e::f::g::R =>
    obtain ⟨r,hr,hp⟩ := List.any_eq_true.mp (all7 a b c d e f g)
    obtain ⟨u,hu⟩ := List.isPrefixOf_iff_prefix.mp hp
    exact ⟨r,hr,u++R,by rw [← List.append_assoc,hu]; rfl⟩
  | [] => simp at hl
  | [_] => simp at hl
  | [_,_] => simp at hl
  | [_,_,_] => simp at hl
  | [_,_,_,_] => simp at hl
  | [_,_,_,_,_] => simp at hl
  | [_,_,_,_,_,_] => simp at hl

theorem padB (L w : W) (n : Nat) :
    ZEq (B L w) (B L (w++List.replicate n false)) := by
  have h := stack_pad w n
  refine ⟨rfl,?_,stack_tail h⟩
  change StackEq (w.headD false::true::L) ((w++List.replicate n false).headD false::true::L)
  rw [stack_head h]
  exact stack_refl _

inductive Frames (c : Cert) : Nat → List Nat → Prop
  | nil : Frames c 0 []
  | cons {d e f fs} : Frames c d fs → e<c.size → (f,d) ∈ pop c e → f<10 → Frames c e (f::fs)

theorem frameBound {c : Cert} {d fs} (h : Frames c d fs) (h0 : 0<c.size) :
    d<c.size := by
  cases h <;> assumption

def config (mode : Bool) (L R : W) : Z0 := if mode then A L R else B L R

def Inv (c : Cert) (z : Z0) : Prop :=
  ∃ (mode : Bool) (d : Nat) (fs : List Nat) (w : W),
    Frames c d fs ∧ Accept c (3*d + if mode then 1 else 0) w ∧
    ZEq z (config mode (stack fs) w)

theorem actionInv {c : Cert} {d fs} {a : Act} {w : W}
    (hf : Frames c d fs) (ha : Post c d a w)
    (hframe : ∀ out f, a = .pushF out f → f<10) :
    Inv c (target a (stack fs) w) := by
  cases a with
  | ret out => exact ⟨true,d,fs,out++w,hf,ha,z_refl _⟩
  | call out => exact ⟨false,d,fs,out++w,hf,ha,z_refl _⟩
  | pushF out f =>
    obtain ⟨e,he,hp,hw⟩ := ha
    exact ⟨false,e,f::fs,out++w,Frames.cons hf he hp (hframe out f rfl),hw,z_refl _⟩
  | bad => exact False.elim ha

theorem progress_of_live {c : Cert} {z s t : Z0} (hI : Inv c t)
    (hl : Live parent s t) (he : ZEq z s) :
    ∃ k z', 0<k ∧ run0 parent k z = some z' ∧ Inv c z' := by
  obtain ⟨k,z',hk,hr,hz⟩ := live_source _ hl (z_symm he)
  obtain ⟨mode,d,fs,w,hf,ha,he'⟩ := hI
  exact ⟨k,z',hk,hr,mode,d,fs,w,hf,ha,z_trans hz he'⟩

theorem progress {c : Cert} (hc : Checked c) (hb : term c c.blank = true)
    (h0 : 0<c.size) (hend : (10,0) ∈ pop c 0) (z : Z0) (h : Inv c z) :
    ∃ k z', 0<k ∧ run0 parent k z = some z' ∧ Inv c z' := by
  obtain ⟨mode,d,fs,w,hf,ha,he⟩ := h
  have hd := frameBound hf h0
  cases mode with
  | false =>
    change Accept c (3*d) w at ha
    change ZEq z (B (stack fs) w) at he
    have hp := pad_accept hb ha 7
    have hlen : 7 ≤ (w++List.replicate 7 false).length := by simp
    obtain ⟨r,hr,v,hw⟩ := selectRule _ hlen
    rw [hw] at hp
    have ht := call_sound hc hd hr hp
    have hn : r.2 ≠ .bad := by
      intro hh
      rw [hh] at ht
      exact ht
    have hI := actionInv hf ht (rule_frame r hr)
    have hL := rule_live r hr hn (stack fs) v
    have hEq := z_trans he (padB (stack fs) w 7)
    rw [hw] at hEq
    exact progress_of_live hI hL hEq
  | true =>
    change Accept c (3*d+1) w at ha
    change ZEq z (A (stack fs) w) at he
    cases hf with
    | nil =>
      have ht := ret_sound hc hd hend ha
      have hI := actionInv (Frames.nil (c:=c)) ht (by intro out f h; cases h)
      exact progress_of_live hI (end_live w) he
    | @cons d e f fs hf he' hpop hframe =>
      have ht := ret_sound hc hd hpop ha
      have hI := actionInv hf ht (ret_frame f hframe)
      exact progress_of_live hI (ret_live f hframe (stack fs) w) he

theorem entry : run0 parent 11 ⟨0,[],[]⟩ =
    some (B [] [true,false,false,false,true]) := by rfl

theorem never_of_cert (c : Cert) (hc : Checked c)
    (hb : term c c.blank = true) (h0 : 0<c.size) (hend : (10,0) ∈ pop c 0)
    (hi : Accept c 0 [true,false,false,false,true])
    (m : Machine) (hm : compatible parent m) : NeverHalts m := by
  apply BB6.Agent10F02Correlated.never_of_section parent (Inv c) 11 _ entry ?_ (progress hc hb h0 hend) m hm
  exact ⟨false,0,[],_,Frames.nil,hi,z_refl _⟩

#print axioms rule_live
#print axioms ret_live
#print axioms never_of_cert
end BB6.Agent10F22P111WordMachine
