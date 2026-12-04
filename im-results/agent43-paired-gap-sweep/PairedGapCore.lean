import PairedGapGraph
import PairedGapGraphEdges
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Each prefix emitted by the left initialization is itself the reverse
    output of a legal forward path starting at B. In particular the
    exceptional prefixes need no new right scan macros. -/
theorem init_output_path (i : LeftInit) :
    ∃ L n, LeftPath B i.state L i.out n := by
  cases i with
  | single => exact ⟨x,2,LeftPath.bx (LeftPath.nil B)⟩
  | double => exact ⟨y,3,LeftPath.byEdge (LeftPath.nil D)⟩
  | special =>
    exact ⟨y++x++y++x++x,12,
      LeftPath.byEdge (LeftPath.dx (LeftPath.fy (LeftPath.dx (LeftPath.fx (LeftPath.nil B)))))⟩
  | specialDouble =>
    exact ⟨y++x++y++x++y,13,
      LeftPath.byEdge (LeftPath.dx (LeftPath.fy (LeftPath.dx (LeftPath.fy (LeftPath.nil D)))))⟩

/-- Exactly the five reverse edge implications and one normalization.
    No extra exceptional-prefix cases remain at the graph interface. -/
structure RightCore (v : Variant) where
  P : Q → Q → List Bool → Prop
  startB : P B C x
  startD : P D (if v = .RD then A else C) (if v = .LB then xs 3 else x)
  startF : P F B [true,true]
  bx : ∀ p U, P B p U → ∃ t Z, Scan v p U x t Z ∧ P B t Z
  byEdge : ∀ p U, P D p U →
    ∃ t Z, Scan v p U [false,false,true] t Z ∧ P B t Z
  dx : ∀ p U, P F p U →
    ∃ t Z, Scan v p U [true,true] t Z ∧ P D t Z
  fx : ∀ p U, P B p U →
    ∃ t Z, Scan v p U [false,false] t Z ∧ P F t Z
  fy : ∀ p U, P D p U →
    ∃ t Z, Scan v p U [false,false,false] t Z ∧ P F t Z
  normalize : ∀ p U, P B p U →
    ∃ n W, run v n (rc p U []) = some (rc B W []) ∧ SectionLanguage W

theorem core_reverse_path (v : Variant) (g : RightCore v)
    {q p : Q} {L R : List Bool} {n : Nat} (h : LeftPath q p L R n)
    (t : Q) (U : List Bool) (hp : g.P p t U) :
    ∃ t' Z, Scan v t U R t' Z ∧ g.P q t' Z := by
  induction h with
  | nil q => exact ⟨t,U,⟨0,fun _ => rfl⟩,hp⟩
  | bx h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.bx s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩
  | byEdge h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.byEdge s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩
  | dx h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.dx s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩
  | fx h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.fx s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩
  | fy h ih =>
    obtain ⟨s,V,h1,hP⟩ := ih hp
    obtain ⟨s',Z,h2,hP'⟩ := g.fy s V hP
    exact ⟨s',Z,Scan.cat v h1 h2,hP'⟩

theorem core_finish (v : Variant) (g : RightCore v) (i : LeftInit) (p : Q) (U : List Bool)
    (hP : g.P i.state p U) :
    ∃ n W, run v n (rc p U i.out) = some (rc B W []) ∧ SectionLanguage W := by
  obtain ⟨L,k,hpath⟩ := init_output_path i
  obtain ⟨t,Z,⟨m,hm⟩,hP'⟩ := core_reverse_path v g hpath p U hP
  obtain ⟨n,W,hn,hW⟩ := g.normalize t Z hP'
  have h := hm []
  rw [List.append_nil] at h
  exact ⟨m+n,W,chain v h hn,hW⟩

def RightCore.toGraph (v : Variant) (g : RightCore v) : RightGraph v where
  P := g.P
  startB := g.startB
  startD := g.startD
  startF := g.startF
  bx := g.bx
  byEdge := g.byEdge
  dx := g.dx
  fx := g.fx
  fy := g.fy
  finish := core_finish v g

/-- The authentic blank starts of all three variants and their mirrors
    are nonhalting given only a RightCore witness for each variant. -/
theorem core_six_seed_defined (v : Variant) (g : RightCore v) (n : Nat) :
    (∃ c, run v n (blank A) = some c) ∧
    (∃ c, iter (stepWith (mirrorTable v)) n (blank A) = some c) :=
  graph_six_seed_defined v (g.toGraph v) n

#print axioms init_output_path
#print axioms core_finish
#print axioms core_six_seed_defined
end BB6.Agent43.PairedGapSweep
