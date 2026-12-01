import H1142TemporalLanguage

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-- A temporal script can be cut at any completed near request. The
corresponding far cut is existential: its length need not equal the
near cut length. -/
theorem RCellPlan.cut {b c : Bool} {near far : List Pair} {n : Nat}
    (h : RCellPlan b near far c n) (u v : List Pair) (he : near = u ++ v) :
    ∃ f g d k m, far = f ++ g ∧
      RCellPlan b u f d k ∧ RCellPlan d v g c m := by
  induction h generalizing u v with
  | nil b =>
    cases u with
    | nil =>
      simp only [List.nil_append] at he
      subst v
      exact ⟨[],[],b,0,0,rfl,RCellPlan.nil b,RCellPlan.nil b⟩
    | cons x xs => simp at he
  | @near b c a z near far n ha hp ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at he
      subst v
      exact ⟨[],far,b,0,n+1,rfl,RCellPlan.nil b,RCellPlan.near ha hp⟩
    | cons x xs =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨hx,ht⟩ := he
      subst x
      obtain ⟨f,g,d,k,m,hfg,hf,hg⟩ := ih xs v ht
      exact ⟨f,g,d,k+1,m,hfg,RCellPlan.near ha hf,hg⟩
  | @far b c a z x y near far n ha hp ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at he
      subst v
      exact ⟨[],(x,y)::far,b,0,n+1,rfl,RCellPlan.nil b,RCellPlan.far ha hp⟩
    | cons t ts =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨ht,hs⟩ := he
      subst t
      obtain ⟨f,g,d,k,m,hfg,hf,hg⟩ := ih ((y,z)::ts) v (by simpa only [List.cons_append] using congrArg (List.cons (y,z)) hs)
      exact ⟨(x,y)::f,g,d,k+1,m,by simp only [List.cons_append,hfg],RCellPlan.far ha hf,hg⟩

/-- Block graph with a shift map. Vertices carry actual cell bits; an
edge label may be an arbitrarily long script, not just one pair. -/
structure TemporalBlockGraph (V : Type) where
  root : V
  bit : V → Bool
  edge : V → List Pair → V → Prop
  shift : V → V
  root_bit : bit root = false
  root_shift : shift root = root

inductive TemporalBlockGraph.Path {V : Type} (G : TemporalBlockGraph V) :
    V → List Pair → V → Prop where
  | nil (s : V) : Path G s [] s
  | cons {s t u : V} {w z : List Pair} :
      G.edge s w t → Path G t z u → Path G s (w++z) u

/-- Every block has a local witness and its output is a graph path
between the shifted vertices. This is an edge-local obligation, so
the size of the proof does not depend on the determinized language. -/
def TemporalBlockGraph.Closed {V : Type} (G : TemporalBlockGraph V) : Prop :=
  ∀ s w t, G.edge s w t →
    ∃ far n, G.Path (G.shift s) far (G.shift t) ∧
      RCellPlan (G.bit s) w far (G.bit t) n

theorem TemporalBlockGraph.Path.shifted {V : Type} {G : TemporalBlockGraph V}
    (hc : G.Closed) {s t : V} {w : List Pair} (h : G.Path s w t) :
    ∃ far n, G.Path (G.shift s) far (G.shift t) ∧
      RCellPlan (G.bit s) w far (G.bit t) n := by
  induction h with
  | nil s => exact ⟨[],0,TemporalBlockGraph.Path.nil _,RCellPlan.nil _⟩
  | @cons s t u w z he hp ih =>
    obtain ⟨f,n,hf,hplan⟩ := hc s w t he
    obtain ⟨g,m,hg,hrest⟩ := ih
    -- Concatenate the two shifted paths.
    have appendPath : ∀ {a b d : V} {x y : List Pair},
        G.Path a x b → G.Path b y d → G.Path a (x++y) d := by
      intro a b d x y h1 h2
      induction h1 with
      | nil a => simpa only [List.nil_append] using h2
      | @cons a b c x z he hp ih =>
        simpa only [List.append_assoc] using TemporalBlockGraph.Path.cons he (ih h2)
    exact ⟨f++g,n+m,appendPath hf hg,hplan.append hrest⟩

def TemporalBlockGraph.prefixLang {V : Type} (G : TemporalBlockGraph V) (w : List Pair) : Prop :=
  ∃ tail t, G.Path G.root (w++tail) t

theorem TemporalBlockGraph.blank_closed {V : Type} {G : TemporalBlockGraph V}
    (hc : G.Closed) : BlankClosed G.prefixLang := by
  intro near h
  obtain ⟨tail,t,hp⟩ := h
  obtain ⟨far,n,hf,hplan⟩ := hp.shifted hc
  obtain ⟨f,g,d,k,m,hfg,hpre,hrest⟩ := hplan.cut near tail rfl
  rw [G.root_shift,hfg] at hf
  rw [G.root_bit] at hpre
  exact ⟨f,d,k,⟨g,G.shift t,hf⟩,hpre⟩

#print axioms RCellPlan.cut
#print axioms TemporalBlockGraph.blank_closed
end BB6.Agent6H1142.Interaction
